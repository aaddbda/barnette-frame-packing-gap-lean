# Track 8 — Unbounded Frame-Packing & LP Integrality Gaps in Barnette Graphs

Self-contained code, census data, pure-Std Lean 4.36.0 formalization, dual-engine exact verification scripts, and manuscript for:

> **Unbounded frame-packing and linear-programming integrality gaps in cubic bipartite polyhedra**  
> Wangchaohong Ke (School of Chemistry and Molecular Engineering, East China University of Science and Technology, Shanghai 200237, China)

## Headline Results

1. **Exact parametric $`(4,8,10)`$-polyhedron family $`C_k(\mathbf{p}^{(1)}, \dots, \mathbf{p}^{(k)})`$ (Lean 4.36.0 formalized):**
   Inserting hexagonal cube-collars $`C_6 \cong Q_3 \setminus \{(000), (111)\}`$ between $`k \ge 1`$ three-ladder theta blocks $`T(p_0^{(r)}, p_1^{(r)}, p_2^{(r)})`$ ($`p_i^{(r)} \ge 2`$, $`P = \sum_{r,i} p_i^{(r)}`$) yields cubic bipartite polyhedra of order $`4P + 12k - 4`$ with exact invariants:

$$
\tau_{\mathrm{face}} = 3P, \qquad \nu_{\mathrm{fr}} = 3P + k, \qquad \nu^* = \tau^* = 3P + \tfrac{3}{2}k, \qquad \mathrm{cf} = 3P + 2k.
$$

   At $`\mathbf{p}^{(r)} = (2,2,2)`$, $`|V| = 36k - 4`$, face vector $`4^{12k}, 8^6, 10^{6k-6}`$, and all four gaps grow linearly in $`k`$.
2. **Pure $`(4,6,8)`$-polyhedron unbounded gap families $`H_k`$ and $`\widehat{\mathcal{B}}^{(m)}_t`$ (from exhaustive census $`8 \le n \le 36`$):**
   An exhaustive `plantri -ba` census across all $`22{,}263`$ Barnette graphs with $`8 \le n \le 36`$ ($`33{,}018{,}586`$ perfect matchings) locates exactly $`8`$ strict packing gaps ($`\mathrm{cf} > \nu_{\mathrm{fr}}`$), including the unique $`n = 34`$ $`(4,6,8)`$-polyhedron gap graph $`G_{3760}`$ ($`4^8, 6^9, 8^2`$, $`(\tau_{\mathrm{face}}, \nu_{\mathrm{fr}}, \tau^*, \mathrm{cf}) = (20, 20, 20\frac{1}{3}, 21)`$). Chaining $`G_{3760}`$ through cube-collars at opposite-color $`(6,6,6)`$ ports $`(v_0 = 28, v_1 = 9)`$ preserves all face lengths in $`\{4,6,8\}`$ and yields both linear packing and LP integrality gaps ($`\mathrm{cf}(\widehat{\mathcal{B}}^{(6)}_t) - \nu_{\mathrm{fr}}(\widehat{\mathcal{B}}^{(6)}_t) \ge 3t - 3`$ and $`\mathrm{cf}(\widehat{\mathcal{B}}^{(6)}_t) - \tau^*(\widehat{\mathcal{B}}^{(6)}_t) \ge t - 3`$ for all $`t \ge 1`$).
3. **3-edge-cut face-length barrier on $`T(2,2,2)`$ & gap-collapse analysis:**
   Every facet of the dual of $`T(2,2,2)`$ contains a degree-$`8`$ vertex, so every 3-edge-cut splice involving $`T(2,2,2)`$ creates a face of length $`\ge 10`$. All $`4`$ distinct max-face-$`\le 8`$ one-step $`C_4`$-expansions and all $`4`$ distinct pure $`(4,8)`$ 4-edge-cut splices of $`2 \times T(2,2,2)`$ collapse the fractional gap to $`0`$.

## Verification Modes

```bash
bash verify.sh --quick   # Checksums, Lean 4.36.0 + axiom audit, chain/report checks
bash verify.sh --check   # Full verification incl. plantri + C++17 OpenMP census + HiGHS/PySAT
bash verify.sh --paper   # Full check + tectonic LaTeX compile (zero warnings) & text match
```
