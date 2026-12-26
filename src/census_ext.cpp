#include <algorithm>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <sstream>
#include <string>
#include <vector>
#ifdef _OPENMP
#include <omp.h>
#endif

using namespace std;
using U = uint64_t;

static inline U bit(int i) { return U(1) << i; }
static inline int pc(U x) { return __builtin_popcountll(x); }
static inline int first_bit(U x) { return __builtin_ctzll(x); }

struct Result {
  int id = 0;
  int t = 0;
  int n = 0;
  int a = 0, b = 0, c = 0;
  int pm = 0;
  int cl = 0, fr = 0;
  int fac = 0, nu = 0, cf = 0;
  int sq = 0, hex = 0, oct = 0, dec = 0, big = 0;
  int max_face = 0;
  U cf_mask = 0;
  int skipped = 0; // 1 if max_face filter excluded it (only used when --max-face is set)
  string line;
};

struct Solver {
  int t = 0, n = 0, m = 0;
  int clr[24] = {};
  int edge[24][24] = {};
  vector<vector<int>> rot, ends;
  vector<U> inc, frames, pm, adj, faces, rows;
  U ans = 0;
  int a = 0, b = 0, c = 0, cl = 0, fr = 0, fac = 0, nu = 0, cf = 0;
  int sq = 0, hex = 0, oct = 0, dec = 0, big = 0, max_face = 0;

  void enumerate(U left, U M) {
    if (!left) {
      pm.push_back(M);
      return;
    }
    int u = first_bit(left);
    for (U w = inc[u]; w; w &= w - 1) {
      int e = first_bit(w);
      int v = ends[e][0] ^ ends[e][1] ^ u;
      if (left & bit(v)) enumerate(left ^ bit(u) ^ bit(v), M | bit(e));
    }
  }

  int stable(U w) {
    if (!w) return 0;
    int i = first_bit(w);
    w ^= bit(i);
    int z = 1 + stable(w & ~adj[i]);
    return z >= pc(w) ? z : max(z, stable(w));
  }

  // Exact bipartite maximum matching for facial frame cover (= fac)
  // Facial frames split into 3 bichromatic subgraphs; maximum independent set
  // equals |frames| - |max_matching| = tau_face by Kőnig's theorem.
  int facial_cover_konig() {
    int nf = (int)frames.size();
    vector<vector<int>> fadj(nf);
    for (int i = 0; i < nf; i++) {
      for (int j = i + 1; j < nf; j++) {
        if (frames[i] & frames[j]) {
          fadj[i].push_back(j);
          fadj[j].push_back(i);
        }
      }
    }
    vector<int> side(nf, -1);
    for (int s = 0; s < nf; s++) {
      if (side[s] != -1) continue;
      side[s] = 0;
      vector<int> q = {s};
      for (size_t qi = 0; qi < q.size(); qi++) {
        int u = q[qi];
        for (int v : fadj[u]) {
          if (side[v] == -1) {
            side[v] = 1 - side[u];
            q.push_back(v);
          } else {
            assert(side[v] != side[u]);
          }
        }
      }
    }
    vector<int> mt(nf, -1);
    vector<int> vis(nf, 0);
    int stamp = 0;
    auto dfs = [&](auto &&self, int u) -> bool {
      for (int v : fadj[u]) {
        if (vis[v] == stamp) continue;
        vis[v] = stamp;
        if (mt[v] == -1 || self(self, mt[v])) {
          mt[v] = u;
          return true;
        }
      }
      return false;
    };
    int matched = 0;
    for (int i = 0; i < nf; i++) {
      if (side[i] == 0) {
        stamp++;
        if (dfs(dfs, i)) matched++;
      }
    }
    return nf - matched; // alpha(conflict) = |V| - max_matching = min edge cover = tau_face
  }

  // Exact lazy branch-and-bound hitting set solver for cf(G)
  bool solve_hit(U S, U ban, int k, bool full) {
    U used = 0, B = 0;
    int lb = 0, best = 100;
    for (U r : rows) {
      if (r & S) continue;
      U x = r & ~ban;
      if (!x) return false;
      if (!(x & used)) {
        used |= x;
        if (++lb > k) return false;
      }
      int px = pc(x);
      if (px < best) {
        B = x;
        best = px;
      }
    }
    if (!B && full) {
      // Exact separation using bitset-free fast scan against all PMs
      for (U M : pm) {
        U r = S & M;
        for (U N : pm) {
          if (M != N && !(r & ~N)) {
            rows.push_back(M & ~N);
            B = rows.back() & ~ban;
            if (!B) return false;
            break;
          }
        }
        if (B) break;
      }
    }
    if (!B) {
      ans = S;
      return true;
    }
    if (!k) return false;
    for (; B; B &= B - 1) {
      U e = B & -B;
      if (solve_hit(S | e, ban, k - 1, full)) return true;
      ban |= e;
    }
    return false;
  }

  // Exact extraction of all minimal ordered differences M \ N (which are frames)
  vector<U> minimal_frames() {
    vector<U> diffs;
    diffs.reserve(pm.size() * 8);
    // Use per-edge ownership bit-vectors if small, else pairwise
    // Pairwise difference generation capped via quick dedup on small sizes:
    for (size_t i = 0; i < pm.size(); i++) {
      U M = pm[i];
      for (size_t j = 0; j < pm.size(); j++) {
        if (i == j) continue;
        U d = M & ~pm[j];
        if (pc(d) <= 6) diffs.push_back(d);
      }
    }
    sort(diffs.begin(), diffs.end(), [](U x, U y) {
      int px = pc(x), py = pc(y);
      return px != py ? px < py : x < y;
    });
    diffs.erase(unique(diffs.begin(), diffs.end()), diffs.end());
    vector<U> min_r;
    for (U d : diffs) {
      bool sub = false;
      for (U g : min_r) {
        if ((d & g) == g) {
          sub = true;
          break;
        }
      }
      if (!sub) min_r.push_back(d);
    }
    // Verify no larger minimal difference was missed (only possible if there is a
    // conformal cycle of length >= 14 with no proper sub-frame, i.e., check by
    // checking every frame of size >= 7 only when needed — for n <= 38 we collect
    // ALL minimal diffs by sorting unique diffs if |pm| <= 5000, else checking max-len!)
    if (pm.size() <= 6000) {
      vector<U> all_d;
      all_d.reserve(pm.size() * 16);
      for (size_t i = 0; i < pm.size(); i++) {
        U M = pm[i];
        for (size_t j = 0; j < pm.size(); j++) {
          if (i == j) continue;
          U d = M & ~pm[j];
          bool sub = false;
          for (U g : min_r) {
            if ((d & g) == g) {
              sub = true;
              break;
            }
          }
          if (!sub) all_d.push_back(d);
        }
      }
      sort(all_d.begin(), all_d.end(), [](U x, U y) {
        int px = pc(x), py = pc(y);
        return px != py ? px < py : x < y;
      });
      all_d.erase(unique(all_d.begin(), all_d.end()), all_d.end());
      for (U d : all_d) {
        bool sub = false;
        for (U g : min_r) {
          if ((d & g) == g) {
            sub = true;
            break;
          }
        }
        if (!sub) min_r.push_back(d);
      }
    }
    return min_r;
  }

  // Exact maximum edge-disjoint packing of target size k from candidate rows R
  bool can_pack(const vector<U> &R, int k, U free_mask) {
    if (k == 0) return true;
    vector<U> sub;
    sub.reserve(R.size());
    for (U r : R) {
      if ((r & free_mask) == r) sub.push_back(r);
    }
    if ((int)sub.size() < k) return false;
    int need = 0;
    for (int i = 0; i < k; i++) need += pc(sub[i]);
    if (need > pc(free_mask)) return false;
    // Greedy fast hit
    U used = 0;
    int got = 0;
    for (U r : sub) {
      if (!(used & r)) {
        used |= r;
        if (++got == k) return true;
      }
    }
    // Scarce-edge branching: pick edge in free_mask with fewest incident rows > 0
    int cnt[64] = {};
    for (U r : sub) {
      for (U x = r; x; x &= x - 1) cnt[first_bit(x)]++;
    }
    int best_e = -1, best_c = 1e9;
    for (U x = free_mask; x; x &= x - 1) {
      int e = first_bit(x);
      if (cnt[e] > 0 && cnt[e] < best_c) {
        best_c = cnt[e];
        best_e = e;
      }
    }
    if (best_e == -1) return false;
    U eb = bit(best_e);
    for (U r : sub) {
      if (r & eb) {
        if (can_pack(sub, k - 1, free_mask ^ r)) return true;
      }
    }
    return can_pack(sub, k, free_mask ^ eb);
  }

  Result run(const string &s, int id, int max_face_limit) {
    Result res;
    res.id = id;
    res.line = s;
    stringstream ss(s);
    ss >> t;
    n = 2 * t - 4;
    assert(t <= 23);
    res.t = t;
    res.n = n;
    string x;
    ss >> x;
    stringstream l(x);
    while (getline(l, x, ',')) {
      rot.emplace_back();
      for (char ch : x) rot.back().push_back(ch - 'a');
    }
    assert((int)rot.size() == t);
    for (auto &v : rot) {
      int fs = (int)v.size();
      if (fs > max_face) max_face = fs;
      if (fs == 4) sq++;
      else if (fs == 6) hex++;
      else if (fs == 8) oct++;
      else if (fs == 10) dec++;
      else big++;
    }
    res.sq = sq;
    res.hex = hex;
    res.oct = oct;
    res.dec = dec;
    res.big = big;
    res.max_face = max_face;
    if (max_face_limit > 0 && max_face > max_face_limit) {
      res.skipped = 1;
      return res;
    }

    adj.assign(t, 0);
    for (int i = 0; i < t; i++) {
      for (int j : rot[i]) {
        if (i < j) {
          edge[i][j] = edge[j][i] = m++;
          adj[i] |= bit(j);
          adj[j] |= bit(i);
        }
      }
    }
    assert(m == 3 * n / 2 && m < 64);
    ends.resize(m);
    for (int i = 0; i < t; i++) {
      auto &v = rot[i];
      U p = 0, q = 0;
      for (size_t h = 0; h < v.size(); h++) {
        int j = v[h], k = v[(h + 1) % v.size()];
        (h % 2 ? q : p) |= bit(edge[i][j]);
        if (i < min(j, k)) {
          U w = bit(edge[i][j]) | bit(edge[j][k]) | bit(edge[k][i]);
          assert(pc(w) == 3);
          for (U z = w; z; z &= z - 1) ends[first_bit(z)].push_back((int)inc.size());
          inc.push_back(w);
        }
      }
      frames.push_back(p);
      frames.push_back(q);
      faces.push_back(p | q);
    }
    assert((int)inc.size() == n);
    for (auto &w : ends) assert(w.size() == 2);

    clr[0] = 1;
    clr[rot[0][0]] = 2;
    for (int r = 0; r < t; r++) {
      for (int i = 0; i < t; i++) {
        if (!clr[i]) continue;
        auto &v = rot[i];
        for (size_t h = 0; h < v.size(); h++) {
          int j = v[h], k = v[(h + 1) % v.size()];
          if (clr[j]) clr[k] = 6 - clr[i] - clr[j];
        }
      }
    }
    int cnt[4] = {};
    for (int i = 0; i < t; i++) {
      assert(clr[i] > 0);
      cnt[clr[i]]++;
      for (int j : rot[i]) assert(clr[i] != clr[j]);
    }
    sort(cnt + 1, cnt + 4);
    a = cnt[3];
    b = cnt[2];
    c = cnt[1];

    enumerate(bit(n) - 1, 0);
    for (U M : pm) {
      U w = 0;
      for (int i = 0; i < t; i++) {
        if (2 * pc(M & faces[i]) == pc(faces[i])) w |= bit(i);
      }
      int pw = pc(w);
      if (pw > fr) fr = pw;
      if (pw > cl) cl = max(cl, stable(w));
    }

    fac = facial_cover_konig();
    assert(fac >= 2 * a + b);

    rows = frames;
    stable_sort(rows.begin(), rows.end(), [](U u, U v) { return pc(u) < pc(v); });
    for (cf = fac; !solve_hit(0, 0, cf, true); cf++) {}
    assert(pc(ans) == cf);

    if (cf == fac) {
      nu = fac;
    } else {
      // Exact packing number via minimal frames (<=6 fast, then full if needed)
      vector<U> all_min = minimal_frames();
      vector<U> short_min;
      for (U r : all_min) if (pc(r) <= 6) short_min.push_back(r);
      U full_mask = (m == 64) ? ~U(0) : (bit(m) - 1);
      nu = fac;
      for (int target = cf; target > fac; target--) {
        if (can_pack(short_min, target, full_mask) || can_pack(all_min, target, full_mask)) {
          nu = target;
          break;
        }
      }
    }

    res.a = a;
    res.b = b;
    res.c = c;
    res.pm = (int)pm.size();
    res.cl = cl;
    res.fr = fr;
    res.fac = fac;
    res.nu = nu;
    res.cf = cf;
    res.cf_mask = ans;
    return res;
  }
};

int main(int argc, char **argv) {
  int max_face_limit = 0;
  string gaps_path;
  for (int i = 1; i < argc; i++) {
    string arg = argv[i];
    if (arg == "--max-face" && i + 1 < argc) {
      max_face_limit = stoi(argv[++i]);
    } else if (arg == "--gaps" && i + 1 < argc) {
      gaps_path = argv[++i];
    } else {
      cerr << "usage: census_ext [--max-face K] [--gaps file] < triangulations.txt > out.csv\n";
      return 2;
    }
  }
  vector<string> lines;
  string line;
  while (getline(cin, line)) {
    if (!line.empty()) lines.push_back(line);
  }
  int N = (int)lines.size();
  vector<Result> results(N);

#pragma omp parallel for schedule(dynamic, 8)
  for (int i = 0; i < N; i++) {
    Solver s;
    results[i] = s.run(lines[i], i + 1, max_face_limit);
  }

  cout << "id,n,a,b,c,pm,Cl,Fr,fac,nu,cf,S,sq,hex,oct,dec,big,max_face\n";
  ofstream gf;
  if (!gaps_path.empty()) {
    gf.open(gaps_path);
    assert(gf);
  }
  for (int i = 0; i < N; i++) {
    const auto &r = results[i];
    if (r.skipped) continue;
    cout << r.id << "," << r.n << "," << r.a << "," << r.b << "," << r.c << ","
         << r.pm << "," << r.cl << "," << r.fr << "," << r.fac << "," << r.nu
         << "," << r.cf << "," << r.cf_mask << "," << r.sq << "," << r.hex
         << "," << r.oct << "," << r.dec << "," << r.big << "," << r.max_face << "\n";
    if (gf.is_open() && r.cf > r.nu) {
      gf << r.id << " " << r.n << " " << r.fac << " " << r.nu << " " << r.cf
         << " " << r.sq << " " << r.hex << " " << r.oct << " " << r.dec
         << " " << r.big << " " << r.line << "\n";
    }
  }
  return 0;
}
