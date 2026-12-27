# Open-Status and Prior-Art Audit — Track 8 (2026-12-26)

## Decision

The primary question of unbounded frame-packing gap $`\mathrm{cf}(G) - \nu_{\mathrm{fr}}(G)`$ and unbounded fractional LP integrality gap $`\mathrm{cf}(G) - \tau^*(G)`$ in cubic bipartite polyhedra (Barnette graphs), both unconditionally and under uniform upper bounds on face length (specifically $`(4,8,10)`$-polyhedra and $`(4,6,8)`$-polyhedra), remains open in the public literature reviewed through 2026-12-26. The minimal order $`n`$ achieving $`\mathrm{cf}(G) - \nu_{\mathrm{fr}}(G) \ge 2`$ is also unrecorded in the reviewed sources.

This track therefore proceeds to construct, verify, and analyze two complementary bounded-face-length Barnette families:
1. The **cube-collared theta-chain family** $`G_k = C_k(\mathbf{p}^{(1)}, \dots, \mathbf{p}^{(k)})`$ (uniformly $`(4,8,10)`$-polyhedra of order $`|V(G_k)| = 36k - 4`$ with face vector $`4^{12k}, 8^6, 10^{6k-6}`$ for $`\mathbf{p}^{(r)} = (2,2,2)`$), with **exact** closed forms $`\tau_{\mathrm{face}} = 3P`$, $`\nu_{\mathrm{fr}} = 3P + k`$, $`\nu^* = \tau^* = 3P + \frac{3}{2}k`$, and $`\mathrm{cf} = 3P + 2k`$ (hence $`\mathrm{cf} - \nu_{\mathrm{fr}} = k`$, $`\mathrm{cf} - \tau^* = k/2`$, $`\nu^* - \nu_{\mathrm{fr}} = k/2`$, and $`\mathrm{cf} - \tau_{\mathrm{face}} = 2k`$), fully formalized in pure-Std Lean 4.36.0.
2. The **pure $`(4,6,8)`$-polyhedron cube-collared families** $`H_k`$ and $`\widehat{\mathcal{B}}^{(m)}_t`$ built from the unique $`n = 34`$ $`(4,6,8)`$-polyhedron packing-gap graph $`G_{3760}`$ ($`4^8, 6^9, 8^2`$, $`(\tau_{\mathrm{face}}, \nu_{\mathrm{fr}}, \tau^*, \mathrm{cf}) = (20, 20, 20\frac{1}{3}, 21)`$) discovered in our extended exhaustive `plantri -ba` census through $`n = 36`$ ($`22{,}263`$ graphs), yielding linear growth in both $`\mathrm{cf} - \nu_{\mathrm{fr}}`$ and $`\mathrm{cf} - \tau^*`$ while keeping every face length in $`\{4, 6, 8\}`$.

We also document the 3-edge-cut face-length barrier on $`T(2,2,2)`$ alongside 4-edge-cut and $`C_4`$-expansion gap-collapse checks.

## Definitions and Scope

For a finite simple $`3`$-connected cubic bipartite graph embedded on the sphere (a **Barnette graph** / cubic bipartite polyhedron):
- A cycle $`C`$ is *conformal* if $`G - V(C)`$ admits a perfect matching. Its two alternating edge halves are its *frames*.
- $`\mathrm{cf}(G)`$ (*complete forcing number*): minimum $`|S|`$ ($`S \subseteq E(G)`$) such that $`S \cap M \subseteq N \implies M = N`$ for all perfect matchings $`M, N`$ (equivalently, hitting every frame).
- $`\tau_{\mathrm{face}}(G)`$ (*facial frame cover*): minimum $`|S|`$ hitting every facial frame (including the outer face).
- $`\nu_{\mathrm{fr}}(G)`$ (*frame packing number*): maximum number of pairwise edge-disjoint frames.
- $`\nu^*(G) = \tau^*(G)`$: LP optimum of the fractional frame packing / cover pair over all frames and edges.
- Always $`\mathrm{cf}(G) \ge \tau^*(G) = \nu^*(G) \ge \nu_{\mathrm{fr}}(G) \ge \tau_{\mathrm{face}}(G)`$.

## Verified Prior Art (Through 2026-12-26)

1. **Lingjuan Shi, Hongwei Wang, and Heping Zhang**, *"On the maximum forcing and anti-forcing numbers of $`(4,6)`$-fullerenes"*, *Discrete Applied Mathematics* 233 (2017), 187–194, `doi:10.1016/j.dam.2017.07.009`. Establishes $`F = \mathrm{Cl}`$ and $`\mathrm{Af} = \mathrm{Fr}`$ on $`(4,6)`$-fullerenes.
2. **Xin He and Heping Zhang**, *"Complete forcing numbers of $`(4,6)`$-fullerenes"*, *Discrete Applied Mathematics* 357 (2024), 385–398, `doi:10.1016/j.dam.2024.07.001`. Characterizes complete forcing via frames of conformal (nice) cycles, proves $`\mathrm{cf} \ge \mathrm{Cl} + \mathrm{Fr}`$ on $`(4,6)`$-fullerenes, and conjectures equality.
3. **Javad B. Ebrahimi, Aref Namayandeh, and Elahe Tohidi**, *"Bounds on the Complete Forcing Numbers of Graphs"*, *Discrete Applied Mathematics* 379 (2026), 895–906, `doi:10.1016/j.dam.2025.10.030` (`arXiv:2409.17306`, revised October 2026). Studies general upper/lower bounds via degeneracy, spectral radius, and edge-transitive classes (hypercubes and Cartesian powers of even cycles); does not address frame-packing gaps in Barnette graphs.
4. **Michael A. Bekos, Michael Kaufmann, and Maximilian Pfister**, *"Approximating Barnette's Conjecture"*, *33rd International Symposium on Graph Drawing and Network Visualization (GD 2025)*, LIPIcs 357 (2025), 6:1–6:7, `doi:10.4230/LIPIcs.GD.2025.6`. Uses $`C_4`$-expansions of Barnette graphs for subhamiltonian cycles; does not study complete forcing or frame packing.
5. **Tianyi Xu and Hechun Yan**, *"A Proof of the He–Zhang Conjecture on Complete Forcing in $`(4,6)`$-Fullerenes"*, Zenodo preprint, version 2.0 (10 December 2026), `doi:10.5281/zenodo.25041472`. Claims $`\mathrm{cf} = \mathrm{Cl} + \mathrm{Fr}`$ for all $`(4,6)`$-fullerenes via dual potentials and a facial packing (with Lean 4 build receipt noted in P12's audit). Our results are logically independent of this claim.
6. **Huazhong Lü, Kai Deng, and Tingzeng Wu**, *"On the Complexity of Forcing and Anti-Forcing Parameters of Graphs"*, `arXiv:2612.13418v1 [cs.CC]` (8 December 2026). Studies complexity ($`\Sigma_2^{\mathsf{P}}`$-completeness) and asks on page 26 which subclasses satisfy $`\mathrm{cf} = \nu_{\mathrm{fr}}`$.
7. **Gunnar Brinkmann and Brendan D. McKay**, *"Fast generation of planar graphs"*, *MATCH Communications in Mathematical and in Computer Chemistry* 58(2) (2007), 323–357. Source of `plantri` (copied locally in `src/plantri/`).
8. **Baseline P12** (*"Frame packing and complete forcing in cubic bipartite plane graphs"*, read-only reference, submitted to *Journal of Graph Theory*). Establishes:
   - $`D(p,q)`$ ($`p,q \ge 3`$, $`4(p+q)`$ vertices): $`\tau_{\mathrm{face}} = 3(p+q)-2`$, $`\nu_{\mathrm{fr}} = \mathrm{cf} = 3(p+q)-1`$ (first $`\mathrm{cf} > \tau_{\mathrm{face}}`$ at $`n=24`$).
   - $`T(p_0,p_1,p_2)`$ ($`p_i \ge 2`$, $`P=p_0+p_1+p_2`$, $`4P+8`$ vertices): $`\tau_{\mathrm{face}} = 3P`$, $`\nu_{\mathrm{fr}} = 3P+1`$, $`\nu^* = \tau^* = 3P + 3/2`$, $`\mathrm{cf} = 3P+2`$ (constant gap $`1`$, fractional gap $`1/2`$; unique member with max face $`\le 8`$ is $`T(2,2,2)`$ at $`n=32`$).
   - Finite census $`8 \le n \le 32`$ (`plantri 5.5 -ba`, $`2{,}306`$ graphs, $`1{,}611{,}416`$ matchings): exactly two strict packing gaps at $`n=32`$, namely $`T(2,2,2)`$ ($`4^{12}, 8^6`$) and row 1566 ($`4^{12}, 6^2, 8^2, 10^2`$), both with $`(\tau_{\mathrm{face}}, \nu_{\mathrm{fr}}, \mathrm{cf}) = (18, 19, 20)`$.

## Search Coverage and Caveats

- Queries covered Crossref, arXiv (`math.CO`, `cs.CC`), Zenodo, LIPIcs, and general web search through December 2026 for combinations of `"complete forcing"`, `"frame packing"`, `"conformal cycle"`, `"integrality gap"`, `"cubic bipartite"`, `"Barnette"`, `"2612.13418"`, `"25041472"`, `"2409.17306"`, and `"LIPIcs.GD.2025.6"`.
- Verified author spelling verbatim for Ebrahimi, Namayandeh, and Tohidi (`arXiv:2409.17306`, *Discrete Applied Mathematics* 379 (2026), 895–906, `doi:10.1016/j.dam.2025.10.030`).
- No claim of exhaustive global priority screening is warranted beyond the searched public indices. A fresh literature check is advised prior to journal submission.
