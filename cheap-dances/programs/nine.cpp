// Copyright 2026 Sinity. SPDX-License-Identifier: Apache-2.0
// Is there a dance of n dancers in which every two meet and whose exchanges have distances with sum <= K (cost <= 2K)?
// usage: g++ -O2 -std=c++17 -o nine nine.cpp && ./nine 9 22      (about a minute, 3 GB; ./nine 8 16 takes a second)
//
// The dance is cut at the exchange with which the sum of the distances first exceeds H = K/2. (A shorter dance can be
// prolonged.) Before it there is a walk of sum <= H, read backwards from the row A just before the cut, and after it a walk
// of sum <= K-H-1 from the row A' just after the cut. With the dancers numbered by their places in A, both are walks from
// the row 0..n-1, where A' exchanges the names i and i+d. Walks are listed as pairs (row, set of met pairs).
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <utility>
#include <vector>
using namespace std;
typedef uint64_t u64;
struct State {
  u64 row, met;
  bool operator<(const State& o) const { return row != o.row ? row < o.row : met < o.met; }
  bool operator==(const State& o) const { return row == o.row && met == o.met; }
};
template <class T> void unique_sorted(vector<T>& v) {
  sort(v.begin(), v.end());
  v.erase(unique(v.begin(), v.end()), v.end());
}
int main(int argc, char** argv) {
  if (argc < 3) return 1;
  const int n = atoi(argv[1]), K = atoi(argv[2]), H = K / 2;
  int id[12][12], pairs = 0;
  for (int a = 0; a < n; a++)
    for (int b = a + 1; b < n; b++) id[a][b] = id[b][a] = pairs++;
  vector<vector<State>> level(H + 1);
  vector<vector<u64>> sets(H + 1);
  u64 row0 = 0, met0 = 0;
  for (int p = 0; p < n; p++) row0 |= (u64)p << (4 * p);
  for (int p = 0; p + 1 < n; p++) met0 |= 1ull << id[p][p + 1];
  level[0].push_back({row0, met0});
  sets[0] = {met0};
  for (int k = 1; k <= H; k++) {
    vector<State>& next = level[k];
    for (int d = 1; d <= k && d < n; d++)
      for (const State& s : level[k - d]) {
        int A[12];
        for (int p = 0; p < n; p++) A[p] = (s.row >> (4 * p)) & 15;
        for (int p = 0; p + d < n; p++) {
          swap(A[p], A[p + d]);
          u64 met = s.met;
          for (int e : {p - 1, p, p + d - 1, p + d})
            if (e >= 0 && e + 1 < n) met |= 1ull << id[A[e]][A[e + 1]];
          swap(A[p], A[p + d]);
          u64 x = ((s.row >> (4 * p)) ^ (s.row >> (4 * (p + d)))) & 15;
          next.push_back({s.row ^ (x << (4 * p)) ^ (x << (4 * (p + d))), met});
        }
        if (next.size() > 90000000) unique_sorted(next);
      }
    unique_sorted(next);
    for (const State& s : next) sets[k].push_back(s.met);
    unique_sorted(sets[k]);
    printf("sum %d: %zu walks up to the same row and pairs, %zu sets of pairs\n", k, next.size(), sets[k].size());
    fflush(stdout);
  }
  const int none = 1000;
  int best = none;
  for (int d = 1; d < n; d++)
    for (int i = 0; i + d < n; i++) {
      if (i > n - 1 - i - d) continue;  // mirror image
      auto tau = [&](int x) { return x == i ? i + d : x == i + d ? i : x; };
      bool near[12][12] = {};
      for (int p = 0; p + 1 < n; p++) {
        int a = tau(p), b = tau(p + 1);
        near[p][p + 1] = near[p + 1][p] = near[a][b] = near[b][a] = true;
      }
      vector<int> left, right;  // the pairs that do not meet at the cut, as numbered on the two sides
      for (int a = 0; a < n; a++)
        for (int b = a + 1; b < n; b++)
          if (!near[a][b]) left.push_back(id[a][b]), right.push_back(id[tau(a)][tau(b)]);
      const int m = left.size();
      auto pack = [&](u64 s, const vector<int>& from) {
        u64 x = 0;
        for (int e = 0; e < m; e++) x |= ((s >> from[e]) & 1) << e;
        return x;
      };
      const size_t words = ((size_t)1 << m) / 64 + 1;
      vector<vector<u64>> below(K - H);  // below[k] marks the subsets of the sets of walks of sum k on the right side
      for (int k = 0; k < K - H; k++) {
        vector<u64>& f = below[k];
        f.assign(words, 0);
        for (u64 s : sets[k]) {
          u64 x = pack(s, right);
          f[x >> 6] |= 1ull << (x & 63);
        }
        static const u64 low[6] = {0x5555555555555555ull, 0x3333333333333333ull, 0x0f0f0f0f0f0f0f0full,
                                   0x00ff00ff00ff00ffull, 0x0000ffff0000ffffull, 0x00000000ffffffffull};
        for (int e = 0; e < m; e++) {
          if (e < 6) {
            for (u64& w : f) w |= (w >> (1 << e)) & low[e];
          } else {
            const size_t step = (size_t)1 << (e - 6);
            for (size_t x = 0; x + 1 < words; x++)
              if (!(x & step)) f[x] |= f[x | step];
          }
        }
      }
      int here = none;
      for (int k1 = 0; k1 <= H; k1++) {
        vector<u64> need;
        for (u64 s : sets[k1]) need.push_back(((1ull << m) - 1) & ~pack(s, left));
        unique_sorted(need);
        for (int k2 = 0; k2 < K - H; k2++) {
          if (k1 + d + k2 > K || k1 + d + k2 >= here) continue;
          for (u64 x : need)
            if (below[k2][x >> 6] >> (x & 63) & 1) {
              here = k1 + d + k2;
              break;
            }
        }
      }
      printf("cut at an exchange of the places %d and %d: ", i + 1, i + d + 1);
      if (here < none) printf("sum %d\n", here); else puts("none");
      fflush(stdout);
      best = min(best, here);
    }
  if (best < none) printf("%d dancers: least cost %d\n", n, 2 * best);
  else printf("%d dancers: no dance of cost at most %d\n", n, 2 * K);
}
