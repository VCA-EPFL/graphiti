// eco FABRIC BEST NETLIST ROUTES OUT GOAL SECONDS SEED: a placed and routed design: again and again one cell of a slow path moves (what stands there goes where it came from), only the nets
// it touches are routed again, and all of it is kept only if the routed paths get shorter.  Writes OUT.pos (for apply.py) and OUT.routes.  The netlist never changes.
#define main route_main
#include "route.cc"
#undef main
#include <set>
struct Eco : Router {
  vector<Cell> &cells; mt19937 rng; int at[W][H][3][8]; vector<vector<int>> groups, inOf, outOf; vector<int> step, own; vector<char> still; map<int, Tree> old; double goal, s; float worst; int tableOf[256][8];
  Eco(Design &d, unsigned seed) : Router(d), cells(d.cells), rng(seed), inOf(d.cells.size()), outOf(d.cells.size()), own(wires.size(), -1) {
    map<int, vector<int>> g; for (size_t c = 0; c < cells.size(); c++) g[cells[c].group].push_back(c);
    for (auto &[k, l] : g) { for (int c : l) cells[c].group = groups.size(); groups.push_back(l); }
    for (size_t i = 0; i < d.ins.size(); i++) inOf[d.ins[i].cell].push_back(i);
    for (size_t o = 0; o < d.outs.size(); o++) outOf[d.outs[o].cell].push_back(o);
    for (auto &a : at) for (auto &b : a) for (auto &c : b) for (int &v : c) v = -1;
    step.resize(groups.size()); still.resize(groups.size());
    for (size_t g = 0; g < groups.size(); g++) { const Cell &a = cells[groups[g][0]]; bool free = true; int low = 9, high = -1;
      for (int c : groups[g]) { auto &q = cells[c]; if (q.kind >= BLOCK) { still[g] = 1; continue; } low = min(low, q.z); high = max(high, q.z); free &= !q.mode && q.kind != WRITE_PORT && q.x == a.x && q.y == a.y; at[q.x][q.y][q.kind][q.z] = c; }
      step[g] = !free ? 0 : high == low ? 1 : high - low == 1 ? 2 : low / 4 == high / 4 ? 4 : 0; } }
  const vector<int> none;
  double unit() { return rng() / 4294967296.; }
  int below(int n) { return rng() % n; }
  string rename(string w, int z, bool table) const {  // the same pin at another table of the tile
    size_t e = w.find("_SLICE"); string b = w.substr(0, e), r = e == string::npos ? "" : w.substr(e); char &l = b.back();
    if (isdigit(l)) l = '0' + (b[0] == 'E' || b.rfind("CE", 0) == 0 ? z / 2 : z); else if (l != '-') l = "ABCD"[z / 2];
    return b + r; }
  void put(int g) { for (int c : groups[g]) { auto &q = cells[c]; at[q.x][q.y][q.kind][q.z] = c; } }
  void lift(int g) { for (int c : groups[g]) { auto &q = cells[c]; at[q.x][q.y][q.kind][q.z] = -1; } }
  void shift(int g, int dx, int dy, int dz) { for (int c : groups[g]) { auto &q = cells[c]; q.x += dx; q.y += dy; q.z += dz;
      for (int i : inOf[c]) { auto &p = d.ins[i]; if (p.x < 0) continue; p.x += dx; p.y += dy; if (dz) { d.pin[i] = rename(d.pin[i], q.z, false); p.wire = d.id.at(d.pin[i]); if (p.table >= 0) p.table = d.tableId.at(rename(tableName[p.table], q.z, true)); } }
      for (int o : outOf[c]) { auto &p = d.outs[o]; if (p.x < 0) continue; p.x += dx; p.y += dy; if (dz) p.wire = d.id.at(rename(d.names[p.wire], q.z, false)); } } }
  vector<string> tableName = [this] { vector<string> v(d.tables); for (auto &[k, i] : d.tableId) v[i] = k; return v; }();
  bool free(int g) const { for (int c : groups[g]) { auto &q = cells[c]; if (q.x < 0 || q.y < 0 || q.x >= W || q.y >= H || d.tile[q.x][q.y] != 1 || q.z < 0 || q.z > 7 || at[q.x][q.y][q.kind][q.z] >= 0) return false; } return true; }
  bool legal(int x, int y) const { auto &o = at[x][y];
    for (int s = 0; s < 8; s += 2) if (o[FF][s] >= 0 && o[FF][s + 1] >= 0 && cells[o[FF][s]].enable != cells[o[FF][s + 1]].enable) return false;
    for (int z = 0; z < 8; z++) if (o[FF][z] >= 0 && o[LUT][z] >= 0 && cells[o[FF][z]].usesM && cells[o[LUT][z]].usesM) return false;
    return true; }
  struct Shift { vector<int> gs; int dx, dy, dz; };
  bool tryShift(Shift &m, int g, int dx, int dy, int dz) {
    m = {{g}, dx, dy, dz}; if (still[g] || (!dx && !dy && !dz)) return false;
    for (int c : groups[g]) { auto &q = cells[c]; int x = q.x + dx, y = q.y + dy, z = q.z + dz; if (x < 0 || y < 0 || x >= W || y >= H || d.tile[x][y] != 1 || z < 0 || z > 7) return false;
      int o = at[x][y][q.kind][z]; if (o < 0) continue; int h = cells[o].group; if (find(m.gs.begin(), m.gs.end(), h) != m.gs.end()) continue;
      if (still[h] || m.gs.size() > 6 || (dz && (!step[h] || dz % step[h]))) return false; m.gs.push_back(h); }
    for (int h : m.gs) lift(h); size_t done = 0; bool ok = true;
    for (; done < m.gs.size(); done++) { int s = done ? -1 : 1; if (dz) for (int c : groups[m.gs[done]]) ok &= unsigned(cells[c].z + s * dz) < 8; if (!ok) break; shift(m.gs[done], s * dx, s * dy, s * dz); if (!(ok = free(m.gs[done]))) { shift(m.gs[done], -s * dx, -s * dy, -s * dz); break; } put(m.gs[done]); }
    for (int h : m.gs) if (ok) for (int c : groups[h]) ok = ok && legal(cells[c].x, cells[c].y);
    if (ok) return true;
    back(m, done); return false; }
  void back(Shift &m, size_t done) { for (size_t j = 0; j < done; j++) lift(m.gs[j]); for (size_t j = 0; j < done; j++) { int s = j ? 1 : -1; shift(m.gs[j], s * m.dx, s * m.dy, s * m.dz); } for (int h : m.gs) put(h); }
  void weigh(double goal, int half) { for (auto &i : d.ins) { double p = (d.arrive[i.net] + i.delay + 0.0) / goal; int k = &i - &d.ins[0]; p = d.through(k) / goal; if (p <= 0) { i.weight = 0; continue; } double r = 1; for (int j = 0; j < half; j++) r *= p * p; i.weight = r; } }
  void urgencies() { for (int o : nets) { for (auto &s : trees[o]) s.urgency = 0; for (size_t j = 0; j < trees[o].size(); j++) place[trees[o][j].wire] = j;
      for (int i : d.sinks[o]) if (!d.ins[i].fixed) for (int j = place[end(d.ins[i])]; j >= 0; j = trees[o][j].before) trees[o][j].urgency = max(trees[o][j].urgency, d.ins[i].weight);
      for (auto &s : trees[o]) place[s.wire] = -1, wires[s.wire].urgency = s.urgency, own[s.wire] = o; } }
  void save(int o) { if (!old.count(o)) old[o] = trees[o]; }
  void undo() { for (auto &[o, t] : old) for (auto &s : trees[o]) if (!--wires[s.wire].users) wires[s.wire].urgency = 0;
    for (auto &[o, t] : old) { trees[o] = t; for (auto &s : t) wires[s.wire].users++, wires[s.wire].urgency = s.urgency; measure(o); } old.clear(); }
  double total() { return score(goal); }
  void run(double floor, double limit, const char *out) {
    worst = d.longest(); goal = max(floor, worst - 90.); s = total(); double power = 6; weigh(goal, power); urgencies(); long tries = 0, looked = 0, kept = 0, moved = 0, lost = 0; double said = seconds(), begin = said; printf("start: %.0f ps, %.0f over %.0f\n", worst, s, goal);
    vector<float> keep(d.ins.size());
    while (seconds() - begin < limit && s > 0) {
      looked++; worst = d.longest(); vector<pair<float, int>> ends; for (size_t i = 0; i < d.ins.size(); i++) if (d.ins[i].setup >= 0) { float t = d.arrive[d.ins[i].net] + d.ins[i].delay + d.ins[i].setup; if (t > goal) ends.push_back({t, i}); }
      if (ends.empty()) break;
      sort(ends.rbegin(), ends.rend()); vector<int> way;
      for (int again = 0; again < 25; again++) {  // a few looks for each list of slow ends
        double r = unit(); way.clear(); for (int i = ends[size_t(ends.size() * r * r)].second;;) { way.push_back(i); int o = d.ins[i].net, next = -1; float t = NEVER; for (int a : d.into[o]) { auto &q = d.ins[d.arcs[a].in]; float u = d.arrive[q.net] + q.delay + d.arcs[a].delay; if (u > t) t = u, next = d.arcs[a].in; } if (next < 0 || d.outs[o].launch >= t) break; i = next; }
        Shift m; bool shifted = false; set<int> todo; vector<int> anew, again_; for (size_t i = 0; i < keep.size(); i++) keep[i] = d.ins[i].delay;
        if (unit() < 0.85) {
          int i = way[below(way.size())]; int a = d.outs[d.ins[i].net].cell, b = d.ins[i].cell; if (unit() < 0.5) swap(a, b);
          int g = cells[a].group; double u = unit() * 0.8, w = unit() < 0.5 ? 0 : 1; int near = 1 + below(unit() < 0.7 ? 3 : 8); int dx = lround(w * u * (cells[b].x - cells[a].x)) + below(2 * near + 1) - near, dy = lround(w * u * (cells[b].y - cells[a].y)) + below(2 * near + 1) - near;
          int k = step[g], z = cells[groups[g][0]].z, dz = !k ? 0 : k == 4 ? (z < 4 ? 4 : -4) * below(2) : k * (below(8 / k) - z / k); if (still[g] || !tryShift(m, g, dx, dy, dz)) continue;
          shifted = true; for (int h : m.gs) for (int c : groups[h]) { for (int i : inOf[c]) if (!d.ins[i].fixed) todo.insert(d.ins[i].net); for (int o : outOf[c]) if (d.outs[o].wire >= 0) { bool any = false; for (int i : d.sinks[o]) any |= !d.ins[i].fixed; if (any) todo.insert(o), anew.push_back(o); } }
          for (int h : m.gs) for (int c : groups[h]) { for (int i : inOf[c]) if (!d.ins[i].fixed && d.ins[i].table >= 0) d.ins[i].delay = 1.08 * lowest(d.ins[i]) + 40; for (int o : outOf[c]) for (int i : d.sinks[o]) if (!d.ins[i].fixed && d.ins[i].table >= 0) d.ins[i].delay = 1.08 * lowest(d.ins[i]) + 40; }
          float t = d.longest(); double q = total(); for (size_t i = 0; i < keep.size(); i++) d.ins[i].delay = keep[i];
          if (q > s - 1 || t > worst + 3) { back(m, m.gs.size()); d.longest(); continue; } }
        else { for (int i : way) if (!d.ins[i].fixed && d.ins[i].delay > lowest(d.ins[i]) + 15 && rng() % 4) { todo.insert(d.ins[i].net); again_.push_back(i); if (d.sinks[d.ins[i].net].size() < 13 && rng() % 2) anew.push_back(d.ins[i].net); } if (todo.empty()) continue; }
        // route
        tries++; moved += shifted; d.longest(); sharing = 1 + unit() * 3; theft = 5 * pow(30., unit()); double growth = 1.2 + unit() * 0.4; vector<int> used; long n = 1; failed = 0;
        for (int o : todo) save(o);
        for (int r = 0; r < 40 && n && todo.size() < 150; r++) {
          vector<int> l(todo.begin(), todo.end()); sort(l.begin(), l.end(), [&](int a, int b) { return urgency(a) > urgency(b); });
          for (int o : l) if (!r && find(anew.begin(), anew.end(), o) != anew.end()) route(o); else mend(o, r ? none : again_);
          todo.clear(); n = 0; for (auto &[o, _] : old) for (auto &q : trees[o]) { auto &w = wires[q.wire]; if (w.users > 1) { n++; todo.insert(o); w.history += 0.3; used.push_back(q.wire); if (own[q.wire] >= 0) for (auto &p : trees[own[q.wire]]) if (p.wire == q.wire) { todo.insert(own[q.wire]); break; } } }
          for (int o : todo) save(o);
          if (n > 300) break;
          if (r % 3 == 2) d.longest(), weigh(goal, power);
          sharing = min(sharing * growth, 100.); theft = min(theft * growth, 400.); }
        for (int w : used) wires[w].history = 0;
        float t = d.longest(); double q = total();
        if (n || failed || q > s - 0.5 || t > worst + 3) { lost += n || failed; if (shifted) back(m, m.gs.size()); undo(); for (size_t i = 0; i < keep.size(); i++) d.ins[i].delay = keep[i]; d.longest(); weigh(goal, power); continue; }
        old.clear(); kept++; s = q; worst = t; if (worst - 90 < goal && goal > floor) goal = max(floor, worst - 90.), s = total(); power = 4 + below(5); weigh(goal, power); urgencies(); break; }
      if (seconds() > said + 15) said = seconds(), printf("%.0f s: %ld looked at, %ld routed (%ld moves, %ld no way), %ld kept, %.0f ps, %zu ends, %.0f over %.0f\n", said, looked * 25, tries, moved, lost, kept, worst, ends.size(), s, goal), fflush(stdout); }
    string p = out; write((p + ".routes").c_str()); FILE *f = fopen((p + ".pos").c_str(), "w"); for (auto &c : cells) fprintf(f, "%d %d %d %d\n", c.kind, c.x, c.y, c.z); fclose(f); }
};
int main(int argc, char **argv) { static Design d(argv[1], argv[2], argv[3]); static Eco e(d, atoi(argv[8])); if (!e.read(argv[4])) return 2; e.run(atof(argv[6]), atof(argv[7]), argv[5]); float t = d.longest(); printf("routed: %.0f ps, %.1f MHz\n", t, 1e6 / t); e.show(); }
