// route FABRIC BEST NETLIST OUT [GROWTH] [REPAIRS]
// route FABRIC BEST NETLIST OUT from ROUTES GOAL SECONDS SEED
// route FABRIC BEST NETLIST OUT mix ROUTES GOAL SECONDS SEED [GROWTH]
// Routes a placed design.  First all nets, each on the best wires for it, even if another net has them; then the nets that share a wire find another way, while shared wires cost more
// and more (negotiated congestion).  A net on a long path looks for the fastest way, another one for wires that are not rare.  At the end, slow connections take wires from nets that
// have time (`repair`).  The second form goes on from finished routes (`polish`), also if some cells were moved since.
// The third form (`mix`) is for a finished chip with a new part: the old wires stay, the new nets get their best ones, and only nets that share a wire look for others.  SHARE (environment):
// the price of a shared wire at the start; too low, and the old nets pile up on busy wires.
// GOAL (environment): the time in ps to aim at, one that can be reached; TOP: how sharply paths near it are preferred.
#include <array>
#include <cstring>
#include "design.hh"
#include <fstream>
#include <map>
#include <queue>
#include <random>

struct Step { int wire, before, by; float delay; int feeds = 0; float urgency = 0; };  // a wire of a net, the step before it, the switch between them
using Tree = vector<Step>;

struct Router {
  struct Edge { int by, to, dx, dy, tx, ty; };                          // where a switch leads, and its tile, seen from the wire before it
  struct Wire { float cost; int back, seen; short by, users; float history, urgency; };  // the search; who uses it, and how urgent they are
  enum { START = -2, WAITING = -3 };                                    // values of back: a wire that the net has

  Design &d;
  const int kinds;                                                      // wires of a tile
  vector<vector<Edge>> edges;
  vector<float> price;                                                  // of a wire for a net that has time: long wires and fast inputs are rare
  vector<Wire> wires;
  vector<int> place;                                                    // of a wire in the tree of the net that is routed now
  vector<Tree> trees;
  vector<int> nets;
  int stamp = 0, failed = 0; double sharing = 0.5;                      // sharing: what it costs to use a wire that another net has
  float theft = 0;                                                      // a price for each wire taken from another net, in `polish`

  explicit Router(Design &d) : d(d), kinds(d.names.size()), edges(kinds), wires((size_t)W * H * kinds, Wire{0, -1, 0, -1, 0, 0, 0}), place(wires.size(), -1), trees(d.outs.size()) {
    for (size_t k = 0; k < d.switches.size(); k++) { auto &s = d.switches[k]; edges[s.from].push_back({(int)k, s.to, s.tx - s.fx, s.ty - s.fy, -s.fx, -s.fy}); }
    for (auto &n : d.names) price.push_back(n[0] == 'H' || n[0] == 'V' ? (n[2] == '6' ? 90 : n[2] == '2' ? 60 : n[2] == '1' ? 45 : 40) : n.size() == 2 && n[0] == 'D' ? 80 : n.size() == 2 && n[0] == 'C' ? 50 : 30);
    for (size_t o = 0; o < d.outs.size(); o++) if (d.outs[o].wire >= 0) nets.push_back(o);
    for (auto &i : d.ins) if (!i.fixed) i.delay = lowest(i);
  }
  int number(int x, int y, int w) const { return (y * W + x) * kinds + w; }
  int start(int o) const { return number(d.outs[o].x, d.outs[o].y, d.outs[o].wire); }
  int end(const Input &i) const { return number(i.x, i.y, i.wire); }
  float lowest(const Input &i) const {
    auto &o = d.outs[i.net]; float l = i.table < 0 ? 1e9 : d.lowest(i.table, o.wire, i.x - o.x, i.y - o.y); return l < 9000 ? l : 300 + 40 * (abs(i.x - o.x) + abs(i.y - o.y));
  }

  // how much a connection wants to be fast: 1 if its path is as long as the goal, and more if it is longer
  void judge(double goal, double power) { for (size_t i = 0; i < d.ins.size(); i++) { double p = d.through(i); d.ins[i].weight = p <= 0 ? 0 : pow(p / goal, power); } }
  float urgency(int o) const { float u = 0; for (int i : d.sinks[o]) u = max(u, d.ins[i].weight); return u; }

  // ---- one connection

  bool connect(int o, int i, Tree &tree) {
    auto &q = d.ins[i]; const float hurry = min(0.98f, q.weight), time = 1 - hurry; const int goal = end(q); stamp++;
    auto left = [&](int v) {  // at least so much is still to pay
      int dx = q.x - v / kinds % W, dy = q.y - v / kinds / W, l = abs(dx) + abs(dy); float t = q.table < 0 ? max(0.f, 40.f * l - 60) : d.lowest(q.table, v % kinds, dx, dy);
      return hurry * (t > 9000 ? 200.f + 40 * l : t) + time * 12 * (min(l, 8) * 2 + l); };
    priority_queue<pair<float, int>, vector<pair<float, int>>, greater<>> open;
    for (size_t j = 0; j < tree.size(); j++) {  // in a big net, begin near the end
      int v = tree[j].wire; auto &w = wires[v]; w.seen = stamp; w.cost = hurry * tree[j].delay; w.back = START;
      if (tree.size() > 60 && j && j % 8 && abs(v / kinds % W - q.x) + abs(v / kinds / W - q.y) > 12) w.back = WAITING; else open.push({w.cost + left(v), v}); }
    auto &a = d.outs[o]; const int x0 = max(0, min(a.x, q.x) - 8), x1 = min(W - 1, max(a.x, q.x) + 8), y0 = max(0, min(a.y, q.y) - 8), y1 = min(H - 1, max(a.y, q.y) + 8);
    while (!open.empty()) {
      auto [c, v] = open.top(); open.pop(); if (v == goal) break; auto &w = wires[v]; if (c > w.cost + left(v) + 0.01f) continue;
      const int x = v / kinds % W, y = v / kinds / W; const Step *had = w.back == START ? &tree[place[v]] : nullptr;
      for (auto &e : edges[v % kinds]) {
        const int X = x + e.dx, Y = y + e.dy, tx = x + e.tx, ty = y + e.ty; if (X < x0 || Y < y0 || X > x1 || Y > y1 || tx < 0 || ty < 0 || tx >= W || ty >= H) continue;
        auto &s = d.switches[e.by]; if (s.type == 3 ? !(q.exchange && d.tile[tx][ty] == 1) : s.type != d.tile[tx][ty]) continue;
        const int u = number(X, Y, e.to); auto &n = wires[u]; if (inner[e.to] && u != goal) continue;
        if (n.seen == stamp && n.back <= START) { if (n.back == WAITING) n.back = START, open.push({n.cost + left(u), u}); continue; }
        float c = w.cost + hurry * (s.delay + s.load) + price[e.to] * (1 + n.history) * (time + (n.users ? sharing * (n.urgency >= q.weight - 0.02f ? 1 : time) : 0)) + (n.users ? theft * (0.3f + n.urgency) * (1 + n.history) : 0);
        if (had) c += s.load * (hurry * had->feeds + min(1.f, had->urgency));  // one more switch makes the others at this wire slower
        if (n.seen != stamp || c < n.cost) n.seen = stamp, n.cost = c, n.back = v, n.by = e.by, open.push({c + left(u), u}); } }
    if (wires[goal].seen != stamp) return false;
    vector<int> way; int v = goal; for (; wires[v].back != START; v = wires[v].back) way.push_back(v);
    int j = place[v]; tree[j].feeds++;
    for (; !way.empty(); way.pop_back()) {
      int u = way.back(); auto &w = wires[u]; auto &s = d.switches[w.by]; tree.push_back({u, j, w.by, tree[j].delay + s.delay + s.load, way.size() > 1}); j = place[u] = tree.size() - 1; w.users++; w.urgency = max(w.urgency, q.weight); }
    for (; j >= 0; j = tree[j].before) tree[j].urgency = max(tree[j].urgency, q.weight);
    return true;
  }
  vector<char> inner = [this] { vector<char> v; for (auto &n : d.names) v.push_back(n.size() > 6 && n.compare(n.size() - 6, 6, "_SLICE") == 0); return v; }();  // the last wires, inside a slice

  // ---- one net

  void measure(int o) {  // the delays of a net, with all switches that each wire feeds
    auto &t = trees[o]; for (auto &s : t) s.feeds = 0; for (auto &s : t) if (s.before >= 0) t[s.before].feeds++;
    for (size_t j = 0; j < t.size(); j++) { auto &s = t[j]; place[s.wire] = j; if (s.before >= 0) s.delay = t[s.before].delay + d.switches[s.by].delay + t[s.before].feeds * d.switches[s.by].load; }
    for (int i : d.sinks[o]) if (!d.ins[i].fixed) { int j = place[end(d.ins[i])]; d.ins[i].delay = j < 0 ? 5000 : t[j].delay; }
    for (auto &s : t) place[s.wire] = -1;
  }
  void route(int o) {
    auto &t = trees[o]; for (auto &s : t) if (!--wires[s.wire].users) wires[s.wire].urgency = 0;
    t.clear(); vector<int> l; for (int i : d.sinks[o]) if (!d.ins[i].fixed) l.push_back(i);
    if (l.empty()) return;
    sort(l.begin(), l.end(), [&](int a, int b) { return d.ins[a].weight > d.ins[b].weight; });
    t.push_back({start(o), -1, -1, 0}); wires[start(o)].users++; place[start(o)] = 0;
    for (int i : l) if (place[end(d.ins[i])] < 0 && !connect(o, i, t)) failed++;
    measure(o);
  }

  void mend(int o, const vector<int> &again) {  // new ways only for the connections `again` and for those that go over a contested wire
    auto &t = trees[o]; for (size_t j = 0; j < t.size(); j++) place[t[j].wire] = j;
    vector<char> keep(t.size(), 0); keep[0] = 1; vector<int> l;
    for (int i : d.sinks[o]) if (!d.ins[i].fixed) {
      int e = place[end(d.ins[i])]; bool ok = e >= 0 && find(again.begin(), again.end(), i) == again.end(); for (int j = e; ok && j > 0; j = t[j].before) ok = wires[t[j].wire].users < 2;
      if (ok) for (int j = e; j >= 0 && !keep[j]; j = t[j].before) keep[j] = 1; else l.push_back(i); }
    for (auto &s : t) place[s.wire] = -1;
    vector<int> to(t.size(), -1); Tree n; for (size_t j = 0; j < t.size(); j++) if (keep[j]) { to[j] = n.size(); auto s = t[j]; s.before = s.before < 0 ? -1 : to[s.before]; n.push_back(s); } else if (!--wires[t[j].wire].users) wires[t[j].wire].urgency = 0;
    t = n; for (auto &s : t) s.feeds = 0; for (size_t j = 0; j < t.size(); j++) { place[t[j].wire] = j; if (t[j].before >= 0) t[t[j].before].feeds++; }
    sort(l.begin(), l.end(), [&](int a, int b) { return d.ins[a].weight > d.ins[b].weight; });
    for (int i : l) if (place[end(d.ins[i])] < 0 && !connect(o, i, t)) failed++;
    measure(o);
  }

  // ---- all nets

  long shared(vector<char> &bad, float add) {  // how many wires have several nets, and which nets
    bad.assign(trees.size(), 0); long n = 0;
    for (int o : nets) for (auto &s : trees[o]) { auto &w = wires[s.wire]; if (w.users > 1) bad[o] = 1, n++, w.history += add * (w.users - 1) / w.users; }
    return n;
  }
  bool slow(int o, float from, float more) const { for (int i : d.sinks[o]) { auto &q = d.ins[i]; if (!q.fixed && q.weight > from && q.delay > lowest(q) + more) return true; } return false; }
  void routeAll(vector<int> &todo) { sort(todo.begin(), todo.end(), [&](int a, int b) { return urgency(a) > urgency(b); }); for (int o : todo) route(o); }
  void load(const vector<Tree> &t) {
    for (auto &l : trees) for (auto &s : l) wires[s.wire].users = 0, wires[s.wire].urgency = 0;
    trees = t; for (int o : nets) { for (auto &s : trees[o]) wires[s.wire].users++; measure(o); }
  }
  const double floor = getenv("GOAL") ? atof(getenv("GOAL")) : 0, top = getenv("TOP") ? atof(getenv("TOP")) : 8;   // the goal is never less than this; how sharply paths near it are preferred
  bool negotiate(double growth, int rounds) {
    float goal = d.longest(); printf("on an empty chip: %.0f ps\n", goal); judge(goal, 3); vector<int> todo = nets; vector<char> bad; long fewest = 1e9; int since = 0;
    for (int k = 0; k < rounds; k++) {
      failed = 0; routeAll(todo); float t = d.longest(); long n = shared(bad, 0.4);
      if (k < 4 || k % 5 == 0 || !n) printf("%2d: %.0f ps, %zu nets routed, %ld conflicts, %d fail, %.0f s\n", k, t, todo.size(), n, failed, seconds()), fflush(stdout);
      if (!n && !failed) return true;
      if (n < fewest) fewest = n, since = k; else if (k - since > 12 && n < 300) { printf("no progress since round %d\n", since); break; }
      goal = max((float)floor, min(goal, t)); judge(goal, min(top, 2 + 0.3 * k * top / 8)); sharing = min(sharing * growth, 200.0); todo.clear(); for (int o : nets) if (k < 2 || bad[o] || slow(o, 0.9, 40)) todo.push_back(o); }
    contested(); return false;
  }
  // `mix`: the wires of a finished routing stay; the new nets go on the best ones for them; then only the nets that share a wire look for others
  bool mix(double growth, int rounds, float want) {
    vector<int> todo; vector<char> bad, fresh(trees.size()); for (int o : nets) { auto &t = trees[o]; bool ok = !t.empty() && t[0].wire == start(o), any = false; for (size_t j = 0; j < t.size(); j++) place[t[j].wire] = j;
      for (int i : d.sinks[o]) if (!d.ins[i].fixed) any = true, ok = ok && place[end(d.ins[i])] >= 0; for (auto &q : t) place[q.wire] = -1; if (!ok && any) todo.push_back(o), fresh[o] = 1; }
    printf("%zu new nets\n", todo.size()); d.longest(); judge(want, 3); sharing = getenv("SHARE") ? atof(getenv("SHARE")) : 3;
    for (int k = 0; k < rounds; k++) { failed = 0; routeAll(todo); float t = d.longest(); long n = shared(bad, 0.4); if (k < 6 || k % 5 == 0 || !n) printf("%2d: %.0f ps, %zu nets routed, %ld conflicts, %d fail, %.0f s\n", k, t, todo.size(), n, failed, seconds()), fflush(stdout);
      if (!n && !failed) return true;
      judge(want, min(top, 2 + 0.3 * k * top / 8)); sharing = min(sharing * growth, 200.0); todo.clear(); for (int o : nets) if (bad[o] || (fresh[o] && k < 30 && slow(o, 0.9, 40))) todo.push_back(o); }
    contested(); return false;
  }
  void contested() const {      // each wire that several nets still want
    map<int, vector<int>> w; for (int o : nets) for (auto &t : trees[o]) if (wires[t.wire].users > 1) w[t.wire].push_back(o);
    for (auto &[k, l] : w) { printf("contested X%d/Y%d/%s:", k / kinds % W, k / kinds / W, d.names[k % kinds].c_str()); for (int o : l) printf(" net %d from (%d,%d)", o, d.cells[d.outs[o].cell].x, d.cells[d.outs[o].cell].y); puts(""); }
  }
  void repair(int tries) {
    vector<Tree> best = trees; float t = d.longest(); double gain = 0.015; vector<char> bad; vector<int> todo;
    for (int k = 0, misses = 0; k < tries && misses < 4; k++) {
      load(best); float was = t = d.longest(), goal = t * (1 - gain); judge(goal, max(6.0, top * 0.75)); sharing = 1; for (auto &w : wires) w.history = 0;
      for (int o : nets) { for (auto &s : trees[o]) s.urgency = 0; for (size_t j = 0; j < trees[o].size(); j++) place[trees[o][j].wire] = j;
        for (int i : d.sinks[o]) if (!d.ins[i].fixed) for (int j = place[end(d.ins[i])]; j >= 0; j = trees[o][j].before) trees[o][j].urgency = max(trees[o][j].urgency, d.ins[i].weight);
        for (auto &s : trees[o]) place[s.wire] = -1, wires[s.wire].urgency = s.urgency; }
      for (int r = 0; r < 45 && t > goal; r++) {
        long n = shared(bad, 0.3); if (!n && r && d.longest() < t - 3) t = d.longest(), best = trees;
        todo.clear(); for (int o : nets) if (bad[o] || (r % 4 == 0 && slow(o, 0.93, 25))) todo.push_back(o);
        if (todo.empty()) { if (r % 4 == 0) break; continue; }
        routeAll(todo); d.longest(); judge(goal, 6); sharing = min(sharing * 1.25, 100.0); }
      printf("repair: %.0f ps, %.0f s\n", t, seconds()); fflush(stdout); if (t >= was) gain *= ++misses == 1 ? 2 : 0.4; }
    load(best);
  }

  // ---- from a finished routing: again and again a few slow paths get better wires, and the nets that lose theirs look for others; kept only if all paths over the goal together get shorter

  bool read(const char *name) {
    map<array<int, 7>, int> by; for (size_t k = 0; k < d.switches.size(); k++) { auto &s = d.switches[k]; by[{s.type, s.from, s.fx, s.fy, s.to, s.tx, s.ty}] = k; }
    map<string, int> id; for (size_t k = 0; k < d.names.size(); k++) id[d.names[k]] = k;
    ifstream f(name); string l; int o = -1; vector<Tree> t(trees.size()); map<int, int> at;
    while (getline(f, l)) {
      if (l[0] == 'N') { o = stoi(l.substr(2)); at.clear(); continue; }
      int x, y, a, b, p, q, u, v; char w[64], from[64], to[64]; int n = sscanf(l.c_str(), "X%d/Y%d/%63s X%d/Y%d/%d_%d_%63[^-]->%d_%d_%63s", &x, &y, w, &a, &b, &p, &q, from, &u, &v, to);
      Step s{number(x, y, id.at(w)), -1, -1, 0};
      if (n == 11) { int k = -1; for (int type : {(int)d.tile[a][b], 3}) { auto i = by.find({type, id.at(from), p, q, id.at(to), u, v}); if (i != by.end()) { k = i->second; break; } }
        auto i = at.find(number(a + p, b + q, id.at(from))); if (k < 0 || i == at.end()) { printf("not understood: %s\n", l.c_str()); return false; } s.by = k; s.before = i->second; }
      at[s.wire] = t[o].size(); t[o].push_back(s); }
    load(t); return true;
  }
  double score(double goal) const { double s = 0; for (auto &i : d.ins) if (i.setup >= 0) s += pow(max(0., d.arrive[i.net] + i.delay + i.setup - goal), 1.5); return s; }
  void polish(double goal, double limit, unsigned seed) {
    { vector<int> todo; vector<char> bad;  // nets of cells that were moved
      for (int o : nets) { auto &t = trees[o]; bool ok = !t.empty() && t[0].wire == start(o); for (size_t j = 0; j < t.size(); j++) place[t[j].wire] = j;
        for (int i : d.sinks[o]) if (!d.ins[i].fixed && place[end(d.ins[i])] < 0) ok = false; for (auto &s : t) place[s.wire] = -1;
        bool any = false; for (int i : d.sinks[o]) any |= !d.ins[i].fixed;
        if (!ok && any) todo.push_back(o); }
      if (todo.size()) { printf("%zu nets of moved cells\n", todo.size()); d.longest(); judge(goal, 10); theft = 20; sharing = 2; long n = 1;
        for (int r = 0; r < 60 && n; r++) { routeAll(todo); d.longest(); judge(goal, 10); n = shared(bad, 0.5); sharing = min(sharing * 1.3, 100.); theft = min(theft * 1.3f, 400.f); todo.clear(); for (int o : nets) if (bad[o]) todo.push_back(o); }
        for (auto &w : wires) w.history = 0; if (n || failed) { printf("%ld conflicts, %d not routed\n", n, failed); exit(2); } } }
    mt19937 rng(seed); vector<Tree> best = trees; float longest = d.longest(); double s = score(goal), said = 0; vector<char> bad; int tries = 0, kept = 0;
    printf("start: %.0f ps, %.0f over the goal\n", longest, s);
    for (; seconds() < limit && s > 0; tries++) {
      load(best); d.longest(); vector<pair<float, int>> ends; for (size_t i = 0; i < d.ins.size(); i++) if (d.ins[i].setup >= 0) { float t = d.arrive[d.ins[i].net] + d.ins[i].delay + d.ins[i].setup; if (t > goal) ends.push_back({t, i}); }
      sort(ends.rbegin(), ends.rend()); vector<int> todo, again; int k = 1 + rng() % 3;
      for (int j = 0; j < k; j++) { double r = rng() / 4294967296.; int i = ends[size_t(ends.size() * r * r)].second;
        for (;;) { int o = d.ins[i].net; if (!d.ins[i].fixed && d.ins[i].delay > lowest(d.ins[i]) + 15 && rng() % 4) { todo.push_back(o); if (rng() % 4) again.push_back(i); else again.insert(again.end(), d.sinks[o].begin(), d.sinks[o].end()); }
          int next = -1; float t = NEVER; for (int a : d.into[o]) { auto &q = d.ins[d.arcs[a].in]; float u = d.arrive[q.net] + q.delay + d.arcs[a].delay; if (u > t) t = u, next = d.arcs[a].in; }
          if (next < 0 || d.outs[o].launch >= t) break;
          i = next; } }
      sort(todo.begin(), todo.end()); todo.erase(unique(todo.begin(), todo.end()), todo.end()); if (todo.empty()) continue;
      const size_t first = todo.size(); double power = 6 + rng() % 10; judge(goal, power); sharing = 1 + (rng() % 100) / 25.; theft = 5 * pow(30., (rng() % 100) / 100.); double growth = 1.2 + (rng() % 100) / 250.; for (auto &w : wires) w.history = 0;
      for (int o : nets) { for (auto &s : trees[o]) s.urgency = 0; for (size_t j = 0; j < trees[o].size(); j++) place[trees[o][j].wire] = j;
        for (int i : d.sinks[o]) if (!d.ins[i].fixed) for (int j = place[end(d.ins[i])]; j >= 0; j = trees[o][j].before) trees[o][j].urgency = max(trees[o][j].urgency, d.ins[i].weight);
        for (auto &s : trees[o]) place[s.wire] = -1, wires[s.wire].urgency = s.urgency; }
      long n = 1; failed = 0;
      for (int r = 0; r < 40 && n; r++) {
        sort(todo.begin(), todo.end(), [&](int a, int b) { return urgency(a) > urgency(b); }); for (int o : todo) mend(o, again); again.clear();
        n = shared(bad, 0.5); if (n > 400) break;
        if (r % 3 == 2) d.longest(), judge(goal, power);
        sharing = min(sharing * growth, 100.); theft = min(theft * growth, 400.); todo.clear(); for (int o : nets) if (bad[o]) todo.push_back(o); }
      if (n || failed) { if (getenv("TELL")) printf("  %d paths, %zu nets: %ld conflicts left\n", k, first, n); continue; }
      float t = d.longest(); double q = score(goal); if (getenv("TELL")) printf("  %d paths, %zu nets: %.0f ps, %+.0f\n", k, first, t, q - s); if (q < s - 0.5 && t < longest + 3) s = q, longest = min(longest, t), best = trees, kept++;
      if (seconds() > said + 15) said = seconds(), printf("%.0f s: %d tries, %d kept, %.0f ps, %zu paths, %.0f over the goal\n", said, tries, kept, longest, ends.size(), s), fflush(stdout); }
    load(best); printf("%d tries, %d kept, %.0f over the goal\n", tries, kept, s);
  }

  // ---- results

  void show() const {
    int o = 0; for (int p : nets) if (d.outs[p].launch >= 0 && d.outs[p].launch + d.rest[p] > (d.outs[o].launch < 0 ? NEVER : d.outs[o].launch + d.rest[o])) o = p;
    while (o >= 0) {
      int i = -1, next = -1; float most = NEVER; for (int j : d.sinks[o]) if (d.after(j) + d.ins[j].delay > most) most = d.after(j) + d.ins[j].delay, i = j;
      if (i < 0) return;
      auto &q = d.ins[i]; auto &a = d.cells[d.outs[o].cell], &b = d.cells[q.cell]; if (!q.fixed) printf("  (%d,%d) to (%d,%d): %.0f ps, at best %.0f, %zu inputs\n", a.x, a.y, b.x, b.y, q.delay, lowest(q), d.sinks[o].size());
      float rest = q.setup >= 0 ? q.setup : NEVER; for (int k : d.from[i]) if (d.arcs[k].delay + d.rest[d.arcs[k].out] > rest) rest = d.arcs[k].delay + d.rest[d.arcs[k].out], next = d.arcs[k].out;
      o = next; }
  }
  void write(const char *name) const {
    FILE *f = fopen(name, "w");
    for (int o : nets) if (!trees[o].empty()) { fprintf(f, "N %d\n", o);
      for (auto &s : trees[o]) { int x = s.wire / kinds % W, y = s.wire / kinds / W; fprintf(f, "X%d/Y%d/%s", x, y, d.names[s.wire % kinds].c_str());
        if (s.by >= 0) { auto &q = d.switches[s.by]; fprintf(f, " X%d/Y%d/%d_%d_%s->%d_%d_%s", x - q.tx, y - q.ty, q.fx, q.fy, d.names[q.from].c_str(), q.tx, q.ty, d.names[q.to].c_str()); }
        fputc('\n', f); } }
    fclose(f);
  }
};

int main(int argc, char **argv) {
  if (argc < 5) { puts("route FABRIC BEST NETLIST OUT [GROWTH] [REPAIRS]\nroute FABRIC BEST NETLIST OUT from ROUTES GOAL SECONDS SEED"); return 1; }
  static Design d(argv[1], argv[2], argv[3]); static Router r(d);
  if (argc > 9 && !strcmp(argv[5], "from")) { if (!r.read(argv[6])) return 2; r.polish(atof(argv[7]), atof(argv[8]), atoi(argv[9])); }
  else if (argc > 9 && !strcmp(argv[5], "mix")) {      // mix ROUTES GOAL SECONDS SEED [GROWTH]
    if (!r.read(argv[6])) return 2; if (!r.mix(argc > 10 ? atof(argv[10]) : 1.25, 120, atof(argv[7]))) { puts("not routed"); return 2; } r.polish(atof(argv[7]), seconds() + atof(argv[8]), atoi(argv[9])); }
  else { if (!r.negotiate(argc > 5 ? atof(argv[5]) : 1.3, 90)) { puts("not routed"); return 2; } r.repair(argc > 6 ? atoi(argv[6]) : 12); }
  float t = d.longest(); printf("routed: %.0f ps, %.1f MHz, %.0f s\n", t, 1e6 / t, seconds()); r.show(); r.write(argv[4]);
}
