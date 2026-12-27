// best FABRIC OUT: the smallest delay from every wire to every input of a slice, by distance, on an empty chip (tables of floats, 41 x 41 for each
// wire and input)
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <queue>
#include <string>
#include <thread>
#include <unordered_map>
#include <vector>
using namespace std;
struct E {
  int o, dx, dy, d;
};
int main(int argc, char** argv) {
  FILE* f = fopen(argv[1], "r");
  int n;
  char s[64];
  if (fscanf(f, "%d", &n) != 1) return 1;
  vector<string> nm(n);
  unordered_map<string, int> id;
  for (int i = 0; i < n; i++) {
    if (fscanf(f, "%60s", s) != 1) return 1;
    nm[i] = s;
    id[s] = i;
  }
  int m;
  if (fscanf(f, "%d", &m) != 1) return 1;
  vector<vector<E>> in(n);
  while (m--) {
    int t, a, ax, ay, b, bx, by, d, fo;
    if (fscanf(f, "%d%d%d%d%d%d%d%d%d", &t, &a, &ax, &ay, &b, &bx, &by, &d, &fo) != 9) return 1;
    if (t != 2) in[b].push_back({a, ax - bx, ay - by, d + fo});
  }
  // the inputs: any input of a table (with swaps), the same without swaps for A4..D5 (write ports), M, CE
  vector<pair<string, vector<string>>> T;
  for (int z = 0; z < 8; z++) T.push_back({"L" + to_string(z), {"A" + to_string(z) + "_SLICE"}});
  for (int z = 0; z < 8; z++) T.push_back({"M" + to_string(z), {"M" + to_string(z)}});
  for (int z = 0; z < 4; z++) T.push_back({"E" + to_string(z), {"CE" + to_string(z)}});
  for (const char* p : {"A4", "B4", "C4", "D4", "A5", "B5", "C5", "D5"}) T.push_back({p, {p}});
  for (int z = 0; z < 8; z++)
    for (char c : {'A', 'B', 'C', 'D'})
      if (z != 4 && z != 5) {
        string p = string(1, c) + to_string(z);
        T.push_back({p, {p}});
      }  // carry chains
  const int R = 20, P = 27, Q = 2 * P + 1, N = 2 * R + 1;
  vector<float> out((size_t)T.size() * n * N * N, 9999);
  auto work = [&](int w) {
    for (size_t t = w; t < T.size(); t += 12) {
      vector<float> D((size_t)n * Q * Q, 1e9f);
      priority_queue<pair<float, int>, vector<pair<float, int>>, greater<>> q;
      auto at = [&](int o, int x, int y) { return ((y + P) * Q + x + P) * n + o; };
      for (auto& p : T[t].second) {
        int o = id.at(p);
        D[at(o, 0, 0)] = isdigit(p[1]) ? 34 : 0;
        q.push({D[at(o, 0, 0)], at(o, 0, 0)});
      }
      while (!q.empty()) {
        auto [d, v] = q.top();
        q.pop();
        if (d > D[v]) continue;
        int o = v % n, x = v / n % Q - P, y = v / n / Q - P;
        for (auto& e : in[o]) {
          int X = x + e.dx, Y = y + e.dy;
          if (abs(X) > P || abs(Y) > P) continue;
          int u = at(e.o, X, Y);
          float c = d + e.d;
          if (c < D[u]) {
            D[u] = c;
            q.push({c, u});
          }
        }
      }
      for (int o = 0; o < n; o++)
        for (int y = -R; y <= R; y++)
          for (int x = -R; x <= R; x++) out[((t * n + o) * N + y + R) * N + x + R] = min(9999.f, D[at(o, x, y)]);
    }
  };
  vector<thread> th;
  for (int i = 0; i < 12; i++) th.emplace_back(work, i);
  for (auto& t : th) t.join();
  f = fopen(argv[2], "wb");
  int h[2] = {(int)T.size(), n};
  fwrite(h, 4, 2, f);
  for (auto& t : T) {
    char b[8] = {};
    strncpy(b, t.first.c_str(), 7);
    fwrite(b, 1, 8, f);
  }
  fwrite(out.data(), 4, out.size(), f);
  fclose(f);
  for (const char* a : {"F0_SLICE", "Q0_SLICE", "F5A_SLICE"}) {
    printf("%s to L0, the wire is dx to the left (rows dy -4..4):\n", a);
    for (int y = -4; y <= 4; y++) {
      for (int x = -8; x <= 8; x++) printf("%5.0f", out[((0 * n + id.at(a)) * N + y + R) * N + x + R]);
      puts("");
    }
  }
}
