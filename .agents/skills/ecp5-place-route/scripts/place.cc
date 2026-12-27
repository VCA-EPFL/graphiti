// place FABRIC BEST NETLIST OUT SECONDS SEED [TEMPERATURE] [WIRE] [CROWD]
// Moves the cells of a placed design, by simulated annealing, to make its longest path shorter.  Cells that belong together (a carry chain, a wide multiplexer, a small memory,
// a table with its register) move together; what is in the way takes the place that they leave.
#include "design.hh"
#include <map>

const double MARGIN = 1.12, EXTRA = 40;  // a routed connection against the best one of an empty chip, on average

struct Placer {
  Design &d;
  vector<Cell> &cells;
  mt19937_64 rng;
  double wireCost, crowdCost = 2, crowd = 0;
  int crowdFrom;                                    // inputs that a tile takes for free
  int at[W][H][3][8], siteOf[W][H], load[W][H] = {};
  vector<vector<int>> groups, inputsOf, outputsOf;  // of a group: its cells; of a cell: its inputs and outputs
  vector<int> pins, step;                           // step: how a group may move between the slices of a tile: by 1, 2 or 4 tables, or not at all (0)
  vector<int> movable, blocks, hot;                 // hot: connections that matter
  vector<float> table;                              // table of best.cc, kind of output and position, dy, dx
  vector<int> source, target;
  vector<int> seenIn, seenNet; int stamp = 0;

  Placer(Design &d, unsigned seed, double wire, int from) : d(d), cells(d.cells), rng(seed * 7919 + 13), wireCost(wire), crowdFrom(from) {
    map<int, vector<int>> g; for (size_t c = 0; c < cells.size(); c++) g[cells[c].group].push_back(c);
    for (auto &[k, l] : g) { for (int c : l) cells[c].group = groups.size(); groups.push_back(l); }
    inputsOf.resize(cells.size()); outputsOf.resize(cells.size()); pins.resize(cells.size()); seenIn.resize(d.ins.size()); seenNet.resize(d.outs.size());
    for (size_t i = 0; i < d.ins.size(); i++) {
      auto &p = d.ins[i]; inputsOf[p.cell].push_back(i);
      if (d.pin[i].rfind("DI", 0) == 0 || d.pin[i][0] == 'F') p.fixed = 1;  // inside the slice
      pins[p.cell] += !p.fixed; }
    for (size_t o = 0; o < d.outs.size(); o++) outputsOf[d.outs[o].cell].push_back(o);
    tabulate();
    for (auto &a : at) for (auto &b : a) for (auto &c : b) for (int &v : c) v = -1;
    for (auto &a : siteOf) for (int &v : a) v = -1;
    step.resize(groups.size());
    for (size_t g = 0; g < groups.size(); g++) {
      const Cell &a = cells[groups[g][0]]; if (a.kind == PAD) continue;
      if (a.kind == BLOCK) { blocks.push_back(g); siteOf[a.x][a.y] = g; continue; }
      int low = 9, high = -1; bool free = true;
      for (int c : groups[g]) { auto &q = cells[c]; low = min(low, q.z); high = max(high, q.z); free &= !q.mode && q.kind != WRITE_PORT && q.x == a.x && q.y == a.y;
        if (at[q.x][q.y][q.kind][q.z] >= 0) { puts("two cells are in one place"); exit(1); } }
      step[g] = !free ? 0 : high == low ? 1 : high - low == 1 ? 2 : low / 4 == high / 4 ? 4 : 0; set(g); movable.push_back(g); }
    for (int x = 0; x < W; x++) for (int y = 0; y < H; y++) if (!legal(x, y)) { printf("the start is not legal in tile %d %d\n", x, y); exit(1); }
  }

  double unit() { return (rng() >> 11) * 0x1p-53; }
  int below(int n) { return rng() % n; }
  int around(double r) { return lround((unit() - unit()) * r); }

  // ---- delays

  void tabulate() {
    table.resize((size_t)d.tables * 24 * N * N);
    for (int z = 0; z < 8; z++) {
      string k = to_string(z), s(1, "ABCD"[z / 2]); int from[3] = {d.id.at("F" + k + "_SLICE"), d.id.at((z % 2 ? "FX" : "F5") + s + "_SLICE"), d.id.at("Q" + k + "_SLICE")};
      for (int t = 0; t < d.tables; t++) for (int o = 0; o < 3; o++) for (int k = 0; k < N * N; k++)
        table[((size_t)t * 24 + o * 8 + z) * N * N + k] = min(1500.f, d.best[((size_t)t * d.names.size() + from[o]) * N * N + k]) * MARGIN + EXTRA; }
    for (auto &o : d.outs) { string w = o.wire < 0 ? "F0" : d.names[o.wire]; int k = cells[o.cell].kind; source.push_back(k == FF ? 2 : k != LUT ? -1 : w[1] == 'X' || (w[1] == '5' && w[2] != '_') ? 1 : 0); }
    // the table of an input depends on its place: remember its letter
    for (size_t k = 0; k < d.ins.size(); k++) { auto &i = d.ins[k]; target.push_back(i.table < 0 ? -1 : cells[i.cell].kind == WRITE_PORT ? 1000 + i.table : i.exchange ? 'L' : d.pin[k][0]); }
    for (int z = 0; z < 8; z++) for (char l : {'L', 'M', 'A', 'B', 'C', 'D'}) tableOf[(int)l][z] = d.tableId.at(l + to_string(z));
    for (int z = 0; z < 8; z++) tableOf['C' + 128][z] = d.tableId.at("E" + to_string(z / 2));
  }
  int tableOf[256][8];
  float delay(int k) const {
    auto &i = d.ins[k]; if (i.fixed) return 0;
    const Cell &a = cells[d.outs[i.net].cell], &b = cells[i.cell]; int dx = a.x - b.x, dy = a.y - b.y, s = source[i.net], t = target[k];
    if (s < 0 || t < 0) return 330 + 42 * (abs(dx) + abs(dy));  // block memories: about right
    t = t >= 1000 ? t - 1000 : tableOf[b.kind == FF && t == 'C' ? 'C' + 128 : t][b.z];
    int x = max(-R, min(R, dx)), y = max(-R, min(R, dy)); return table[(((size_t)t * 24 + s * 8 + a.z) * N + y + R) * N + x + R] + 45 * (abs(dx - x) + abs(dy - y));
  }
  float span(int o) const {  // half the border of the rectangle around a net
    auto &l = d.sinks[o]; const Cell &a = cells[d.outs[o].cell]; if (l.empty() || l.size() > 60 || a.kind == PAD) return 0;
    int x0 = a.x, x1 = a.x, y0 = a.y, y1 = a.y;
    for (int i : l) { const Cell &b = cells[d.ins[i].cell]; if (b.kind == PAD) continue; x0 = min(x0, b.x); x1 = max(x1, b.x); y0 = min(y0, b.y); y1 = max(y1, b.y); }
    return x1 - x0 + y1 - y0;
  }
  double wires() const { double s = 0; for (size_t o = 0; o < d.outs.size(); o++) s += span(o); return s; }
  // The cost of all that some groups touch: `touch` collects it and gives the cost now, `again` computes it after a move, `commit` keeps that.
  struct Box { int x0, x1, y0, y1; };
  vector<float> now, next; vector<Box> box, boxNext; vector<char> small; vector<int> ins_, nets_;
  Box border(int o) const {
    auto &l = d.sinks[o]; const Cell &a = cells[d.outs[o].cell]; Box b{a.x, a.x, a.y, a.y};
    for (int i : l) { const Cell &c = cells[d.ins[i].cell]; if (c.kind == PAD) continue; b.x0 = min(b.x0, c.x); b.x1 = max(b.x1, c.x); b.y0 = min(b.y0, c.y); b.y1 = max(b.y1, c.y); }
    return b;
  }
  void refresh() {
    now.resize(d.ins.size()); next.resize(d.ins.size()); box.resize(d.outs.size()); boxNext.resize(d.outs.size()); small.resize(d.outs.size());
    for (size_t i = 0; i < d.ins.size(); i++) now[i] = d.ins[i].weight * d.ins[i].delay;
    for (size_t o = 0; o < d.outs.size(); o++) { small[o] = !d.sinks[o].empty() && d.sinks[o].size() <= 60 && cells[d.outs[o].cell].kind != PAD; if (small[o]) box[o] = border(o); }
  }
  double touch(const vector<int> &gs) {
    stamp++; double s = 0; ins_.clear(); nets_.clear();
    auto in = [&](int i) { if (seenIn[i] != stamp) { seenIn[i] = stamp; if (d.ins[i].weight > 1e-3f) ins_.push_back(i), s += now[i]; } };
    auto net = [&](int o) { if (seenNet[o] != stamp) { seenNet[o] = stamp; if (small[o]) nets_.push_back(o), s += wireCost * (box[o].x1 - box[o].x0 + box[o].y1 - box[o].y0); } };
    for (int g : gs) for (int c : groups[g]) { for (int i : inputsOf[c]) in(i), net(d.ins[i].net); for (int o : outputsOf[c]) { for (int i : d.sinks[o]) in(i); net(o); } }
    return s;
  }
  double again() {
    double s = 0; for (int i : ins_) next[i] = d.ins[i].weight * delay(i), s += next[i];
    for (int o : nets_) { auto b = boxNext[o] = border(o); s += wireCost * (b.x1 - b.x0 + b.y1 - b.y0); }
    return s;
  }
  void commit() { for (int i : ins_) now[i] = next[i]; for (int o : nets_) box[o] = boxNext[o]; }
  float timing(double scale) {  // the longest path; what is much shorter counts less
    for (size_t i = 0; i < d.ins.size(); i++) d.ins[i].delay = delay(i);
    float t = d.longest(); hot.clear();
    for (size_t i = 0; i < d.ins.size(); i++) { auto &p = d.ins[i]; float w = d.through(i); p.weight = 0.6 * p.weight + 0.4 * (w < 0 ? 0 : exp((w - t) / scale));
      if (!p.fixed && p.weight > 0.02 && cells[p.cell].kind != PAD && cells[d.outs[p.net].cell].kind != PAD) hot.push_back(i); }
    refresh(); return t;
  }

  // ---- places

  void count(int c, int sign) { int &p = load[cells[c].x][cells[c].y]; auto f = [&](int v) { return v > crowdFrom ? crowdCost * (v - crowdFrom) * (v - crowdFrom) : 0.0; }; crowd -= f(p); p += sign * pins[c]; crowd += f(p); }
  void set(int g) { for (int c : groups[g]) { auto &q = cells[c]; at[q.x][q.y][q.kind][q.z] = c; count(c, 1); } }
  void lift(int g) { for (int c : groups[g]) { auto &q = cells[c]; at[q.x][q.y][q.kind][q.z] = -1; count(c, -1); } }
  void shift(int g, int dx, int dy, int dz) { for (int c : groups[g]) { auto &q = cells[c]; q.x += dx; q.y += dy; q.z += dz; } }
  bool inside(int x, int y, int z) const { return x >= 0 && y >= 0 && x < W && y < H && d.tile[x][y] == 1 && z >= 0 && z < 8; }
  bool free(int g) const { for (int c : groups[g]) { auto &q = cells[c]; if (!inside(q.x, q.y, q.z) || at[q.x][q.y][q.kind][q.z] >= 0) return false; } return true; }
  bool legal(int x, int y) const {  // one enable for each slice; one user for each input M
    auto &o = at[x][y];
    for (int s = 0; s < 8; s += 2) if (o[FF][s] >= 0 && o[FF][s + 1] >= 0 && cells[o[FF][s]].enable != cells[o[FF][s + 1]].enable) return false;
    for (int z = 0; z < 8; z++) if (o[FF][z] >= 0 && o[LUT][z] >= 0 && cells[o[FF][z]].usesM && cells[o[LUT][z]].usesM) return false;
    return true;
  }

  bool accept(double change, double temperature) { return change <= 0 || unit() < exp(-change / temperature); }
  bool moveBlock(int g, double temperature) {
    Cell &c = cells[groups[g][0]]; auto &s = d.sites[below(d.sites.size())]; if (abs(s[0] - c.x) + abs(s[1] - c.y) > 60 || (s[0] == c.x && s[1] == c.y)) return false;
    int h = siteOf[s[0]][s[1]]; vector<int> gs = {g}; if (h >= 0) gs.push_back(h);
    double before = touch(gs); Cell old = c, dummy; Cell &e = h >= 0 ? cells[groups[h][0]] : dummy, oldE = e;
    auto to = [](Cell &c, int x, int y, int z) { c.x = x; c.y = y; c.z = z; }; to(c, s[0], s[1], s[2]); to(e, old.x, old.y, old.z);
    if (accept(again() - before, temperature)) { commit(); siteOf[s[0]][s[1]] = g; siteOf[old.x][old.y] = h; return true; }
    c = old; e = oldE; return false;
  }
  bool move(double temperature, double range) {
    int g, dx = around(range), dy = around(range);
    if (!hot.empty() && unit() < 0.7) {  // one end of a connection that matters, towards the other
      auto &i = d.ins[hot[below(hot.size())]]; int a = d.outs[i.net].cell, b = i.cell; if (unit() < 0.5) swap(a, b);
      g = cells[a].group; dx = around(min(range, 6.0)); dy = around(min(range, 6.0)); if (unit() < 0.7) { double u = unit(); dx += lround(u * (cells[b].x - cells[a].x)); dy += lround(u * (cells[b].y - cells[a].y)); }
      if (cells[a].kind == BLOCK && unit() < 0.9) return false;
    } else g = unit() < 0.003 && !blocks.empty() ? blocks[below(blocks.size())] : movable[below(movable.size())];
    if (cells[groups[g][0]].kind == BLOCK) return moveBlock(g, temperature);
    int z = cells[groups[g][0]].z, k = step[g], dz = !k ? 0 : k == 4 ? (z < 4 ? 4 : -4) * below(2) : k * (below(8 / k) - z / k); if (!dx && !dy && !dz) return false;
    vector<int> gs = {g};
    for (int c : groups[g]) {
      auto &q = cells[c]; int x = q.x + dx, y = q.y + dy, z = q.z + dz; if (!inside(x, y, z)) return false;
      int o = at[x][y][q.kind][z]; if (o < 0) continue; int h = cells[o].group; if (find(gs.begin(), gs.end(), h) != gs.end()) continue;
      if (gs.size() > 8 || (dz && (!step[h] || dz % step[h]))) return false;
      gs.push_back(h); }
    double before = touch(gs) + crowd; for (int h : gs) lift(h);
    size_t done = 0; bool ok = true;
    for (; done < gs.size() && ok; done++) { int s = done ? -1 : 1; shift(gs[done], s * dx, s * dy, s * dz); ok = free(gs[done]); if (ok) set(gs[done]); else shift(gs[done--], -s * dx, -s * dy, -s * dz); }
    for (int h : gs) if (ok) for (int c : groups[h]) ok = ok && legal(cells[c].x, cells[c].y);
    if (ok && accept(again() + crowd - before, temperature)) { commit(); return true; }
    for (size_t j = 0; j < done; j++) lift(gs[j]);
    for (size_t j = 0; j < done; j++) { int s = j ? 1 : -1; shift(gs[j], s * dx, s * dy, s * dz); }
    for (int h : gs) set(h);
    return false;
  }

  void run(double limit, double start) {
    float t = timing(300), best = 1e9; auto keep = cells; long moves = 0, taken = 0; double begin = seconds(), part = 0; int shown = 0;
    printf("start: %.0f ps, wires %.0f\n", t, wires());
    while (part < 1) {
      for (int k = 0; k < 4000; k++) moves++, taken += move(start * pow(0.003, part), 2 + 25 * (1 - part) * (1 - part));
      part = (seconds() - begin) / limit; t = timing(350 * pow(0.3, part)); if (part > 0.5 && t < best) best = t, keep = cells;
      if (part * 8 > shown) printf("%3.0f%%: %.0f ps, wires %.0f, %ld million moves, %.0f%% taken\n", 100 * part, t, wires(), moves / 1000000, 100.0 * taken / moves), fflush(stdout), shown++; }
    cells = keep; printf("end: %.0f ps, wires %.0f\n", timing(1), wires());
  }
};

int main(int argc, char **argv) {
  if (argc < 7) { puts("place FABRIC BEST NETLIST OUT SECONDS SEED [TEMPERATURE] [WIRE] [CROWD]"); return 1; }
  static Design d(argv[1], argv[2], argv[3]); auto opt = [&](int i, double v) { return argc > i ? atof(argv[i]) : v; };
  static Placer p(d, atoi(argv[6]), opt(8, 6), opt(9, 20)); p.run(atof(argv[5]), opt(7, 80));
  FILE *f = fopen(argv[4], "w"); for (auto &c : d.cells) fprintf(f, "%d %d %d %d\n", c.kind, c.x, c.y, c.z); fclose(f);
}
