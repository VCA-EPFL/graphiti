// The chip, a placed netlist and its timing, for place.cc and route.cc.  The files come from fabric.py, best.cc and netlist.py.
#pragma once
#include <algorithm>
#include <array>
#include <chrono>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <random>
#include <string>
#include <unordered_map>
#include <vector>
using namespace std;

const int W = 130, H = 98;            // tiles of the chip
const int R = 20, N = 2 * R + 1;      // how far the tables of best.cc go
const float NEVER = -1e9f;

enum Kind { LUT, FF, WRITE_PORT, BLOCK, PAD };
struct Switch { int type, from, fx, fy, to, tx, ty, delay, load; };  // type 1: logic tile, 2: interconnect tile, 3: exchanged inputs of a table
struct Cell { int kind, x, y, z, enable, usesM, mode, group; };
struct Output { int cell, launch; int x, y, wire; };                   // launch: clock to output, or -1; wire: where the net starts, or -1
struct Input {
  int cell, net, setup, fixed, x, y, wire, table, exchange;           // fixed: no choice of wires, no delay; table: which one of best.cc, or -1
  float delay = 0, weight = 0;                                        // weight: how important a short delay is
};
struct Arc { int in, out, delay; };                                   // through a cell

struct Reader {
  FILE *f;
  explicit Reader(const char *name) : f(fopen(name, "rb")) { if (!f) { perror(name); exit(1); } }
  ~Reader() { fclose(f); }
  int num() { int v; if (fscanf(f, "%d", &v) != 1) { puts("a number is missing"); exit(1); } return v; }
  string word() { char s[64]; if (fscanf(f, "%63s", s) != 1) { puts("a word is missing"); exit(1); } return s; }
  template <class T> void raw(T *p, size_t n) { if (fread(p, sizeof(T), n, f) != n) { puts("the file is too short"); exit(1); } }
};

struct Design {
  vector<string> names;                       // of the wires of a tile
  unordered_map<string, int> id, tableId;
  vector<Switch> switches;
  char tile[W][H] = {};                       // 1: logic, 2: interconnect
  int tables = 0;
  vector<float> best;                         // best.cc: table, wire, dy, dx
  vector<array<int, 3>> sites;                // for block memories
  vector<Cell> cells;
  vector<Output> outs;
  vector<Input> ins;
  vector<string> pin;                         // the wire of an input, as it is called in its tile
  vector<Arc> arcs;
  vector<vector<int>> sinks, into, from;      // inputs of a net; arcs into an output; arcs from an input
  vector<int> order;                          // outputs, each after what it depends on
  vector<float> arrive, rest;                 // latest arrival at an output; longest way from there to the end of a path

  Design(const char *fabric, const char *bestFile, const char *netlist) {
    { Reader r(fabric);
      for (int n = r.num(); n--;) { names.push_back(r.word()); id[names.back()] = names.size() - 1; }
      for (int n = r.num(); n--;) { Switch s; for (int *p : {&s.type, &s.from, &s.fx, &s.fy, &s.to, &s.tx, &s.ty, &s.delay, &s.load}) *p = r.num(); switches.push_back(s); }
      for (int n = r.num(); n--;) { int x = r.num(), y = r.num(); tile[x][y] = r.num(); } }
    { Reader r(bestFile); int h[2]; r.raw(h, 2); tables = h[0];
      for (int t = 0; t < tables; t++) { char b[9] = {}; r.raw(b, 8); tableId[b] = t; }
      best.resize((size_t)tables * names.size() * N * N); r.raw(best.data(), best.size()); }
    Reader r(netlist);
    r.word(); for (int n = r.num(); n--;) { int x = r.num(), y = r.num(); sites.push_back({x, y, r.num()}); }
    r.word(); for (int n = r.num(); n--;) { Cell c; for (int *p : {&c.kind, &c.x, &c.y, &c.z, &c.enable, &c.usesM, &c.mode}) *p = r.num(); cells.push_back(c); }
    r.word(); for (int n = r.num(); n--;) { Output o; for (int *p : {&o.cell, &o.launch, &o.x, &o.y}) *p = r.num(); string w = r.word(); o.wire = o.x < 0 ? -1 : id.at(w); outs.push_back(o); }
    r.word(); for (int n = r.num(); n--;) {
      Input i; for (int *p : {&i.cell, &i.net, &i.setup, &i.fixed, &i.x, &i.y}) *p = r.num();
      pin.push_back(r.word()); string t = r.word(); i.exchange = r.num();
      i.wire = i.x < 0 ? -1 : id.at(pin.back()); i.table = tableId.count(t) ? tableId[t] : -1; if (i.wire < 0 || outs[i.net].wire < 0) i.fixed = 1; ins.push_back(i); }
    r.word(); for (int n = r.num(); n--;) { Arc a; a.in = r.num(); a.out = r.num(); a.delay = r.num(); arcs.push_back(a); }
    r.word(); for (auto &c : cells) c.group = r.num();
    int n = outs.size(); sinks.resize(n); into.resize(n); from.resize(ins.size()); arrive.resize(n); rest.resize(n);
    for (size_t i = 0; i < ins.size(); i++) sinks[ins[i].net].push_back(i);
    for (size_t a = 0; a < arcs.size(); a++) into[arcs[a].out].push_back(a), from[arcs[a].in].push_back(a);
    vector<int> open(n); for (int o = 0; o < n; o++) if (!(open[o] = into[o].size())) order.push_back(o);
    for (size_t k = 0; k < order.size(); k++) for (int i : sinks[order[k]]) for (int a : from[i]) if (!--open[arcs[a].out]) order.push_back(arcs[a].out);
    if ((int)order.size() != n) { puts("the netlist has a loop"); exit(1); }
  }
  // the smallest delay from a wire to an input that is (dx, dy) tiles away; the tables say where the wire is, seen from the input
  float lowest(int table, int wire, int dx, int dy) const {
    int x = max(-R, min(R, -dx)), y = max(-R, min(R, -dy));
    return best[((size_t)(table * names.size() + wire) * N + y + R) * N + x + R];
  }
  // the longest way from an input to the end of a path
  float after(int i) const { float t = ins[i].setup >= 0 ? ins[i].setup : NEVER; for (int a : from[i]) t = max(t, arcs[a].delay + rest[arcs[a].out]); return t; }
  // the longest path through an input
  float through(int i) const { return arrive[ins[i].net] + ins[i].delay + after(i); }
  // the longest path of the design, from the delays of the inputs
  float longest() {
    for (int o : order) { arrive[o] = outs[o].launch >= 0 ? outs[o].launch : NEVER; for (int a : into[o]) { auto &i = ins[arcs[a].in]; arrive[o] = max(arrive[o], arrive[i.net] + i.delay + arcs[a].delay); } }
    float t = 0;
    for (int k = order.size(); k--;) { int o = order[k]; rest[o] = NEVER; for (int i : sinks[o]) rest[o] = max(rest[o], after(i) + ins[i].delay); t = max(t, arrive[o] + rest[o]); }
    return t;
  }
};

inline double seconds() { static auto start = chrono::steady_clock::now(); return chrono::duration<double>(chrono::steady_clock::now() - start).count(); }
