# Lean 4.36.0 Formalization Map — Track 8

This directory contains a **zero-Mathlib, pure-standard-library Lean `4.36.0`** formalization (`lean/`), verified with strict zero-warning, zero-`sorry`, zero-`native_decide`, zero-custom-axiom auditing via `src/lean.sh` and `lean/Audit.lean` (`219` audited `theorem` declarations; frozen output in `logs/axioms.txt`).

## Audit Discipline

Running `bash src/lean.sh <tmp_dir>` copies `lean/*.lean` and `lean/lean-toolchain` into `<tmp_dir>`, checks `lean --version` matches `4.36.0`, compiles each imported module in topological order with `lean -o`, **fails on any non-empty compiler log (zero warnings allowed)**, executes `lean Audit.lean > axioms.txt`, and verifies in Python that:

1. No `.lean` file contains `sorry`, `admit`, `native_decide`, `unsafe`, `implemented_by`, or `axiom`.
2. Every non-`Audit` `.lean` file contains exactly one top-level `namespace` declaration and a 1-to-1 match between `^theorem <name>` declarations and `#print axioms <Namespace>.<name>` lines in `Audit.lean`.
3. Every printed axiom list is a subset of `{propext, Classical.choice, Quot.sound}`.

## Module and Theorem Map (17 Modules + `Audit.lean`)

### Inherited Single-Block Baseline (from P12, 13 Modules)

| Module | Namespace | Role |
| :--- | :--- | :--- |
| `Theta.lean` | `Theta` | Abstract strip tiling model, `even_transfer`, `odd_transfer`, `boundary_unique`, `force_configuration`, `sandwich` |
| `Incidence.lean` | `Incidence` | Incidence-count lemmas and finite sum helpers |
| `Components.lean` | `Components` | Alternating-component reduction lemmas |
| `Ladder.lean` | `Ladder` | Physical ladder rung/rail representation (`B`, `Fit`, `Same`, `Keep`, `flip`, `basic`) |
| `Core.lean` | `Ladder` | Ladder transfer and uniqueness (`keepT`, `slots`, `mark`, `sizeT`) |
| `Three.lean` | `Ladder` | Three-ladder block `PM3`, `Complete3`, `pick3`, `upper3`, `lower3`, `theta_cf` |
| `Two.lean` | `Ladder` | Two-ladder block `D(p,q)` forcing and bounds |
| `Loss.lean` | `Ladder` | Internal edge-loss lower bounds (`twoInside`, `loss`) |
| `Bags.lean` | `Ladder` | Generic multiset packing abstraction (`Bag`, `Bag.weight`, `Bag.lift`, `Cap`, `valAdd`) |
| `Squares.lean` | `Ladder` | Disjoint square-flip bands (`bands`, `fromSquare`, `pmrot`) |
| `Packing.lean` | `Ladder` | Single-block `half`, `halfCover`, `halfSize`, `packThree`, `doubleLocal`, `packHalf`, `theta_main` |
| `Facial.lean` | `Ladder` | Facial cover predicates (`Face3`, `sqAll`, `seeLong`, `sqT`) |
| `Sphere.lean` | `Surface` | Eulerian triangulation dual model (`theta`, `val`, `thetaLong`, `chain`) |

### New Track 8 Modules (4 Modules)

| Module | Namespace | Key Theorems | Mathematical Content |
| :--- | :--- | :--- | :--- |
| `Collar.lean` | `Collar` | `collar_balance`, `collar_fit`, `collar_unique`, `collar_cost_split`, `collar_val_add`, `collar_cap_bound`, `collar_left_step_01/12/20`, `collar_right_step_01/12/20` | Hexagonal cube-collar $`C_6 \cong Q_3 \setminus \{(000),(111)\}`$: unique filling polynomial $`\Phi(q,p)`$ and disjoint edge partition $`E^+(C_6) = \{h_{01},h_{12},h_{20}\}`$ vs. $`E^-(C_6) = \{h_{02},h_{10},h_{21}\}`$ under cyclic pole switches |
| `DualChain.lean` | `DualChain` | `glue_length`, `glue_deg_boundary`, `glue_deg_other`, `theta_facet_has_long`, `theta_3cut_face_barrier`, `collaredThetaOrder_formula`, `collaredTheta_face_sum`, `pure468_collar_degree`, `pure468Order_formula`, `pure468_face_sum`, `chunked468Order_formula`, `chunked468_euler_faces`, `chunked468_linear_gaps` | Facet-triangle gluing degree identity $`d_{\mathrm{new}} = d_1 + d_2 - 2`$; Proposition 2's $`3`$-edge-cut face-length barrier on `theta 4 4 4` ($`\ge 10`$); exact order, face-count, and Euler identities for $`C_k(2,2,2)`$, $`H_k`$, and $`\widehat{\mathcal{B}}^{(m)}_t`$; linear-gap arithmetic for $`\widehat{\mathcal{B}}^{(6)}_t`$ |
| `Chain.lean` | `Chain` | `vertexEquations`, `thetaVertices`, `blockVert_pole_balance`, `chain_pm_iff`, `chainPick_cost`, `chain_upper`, `block_budget_lower`, `block_sq_and_path_head`, `chain_lower_ind`, `chain_lower`, `chain_cf` | Inductive $`k`$-block cube-collared theta-chain specification (`Spec`), vertex-level matching decoupling $`\mathcal{M}(G_k) \cong \prod_r \mathcal{M}(B^{(r)})`$, and exact complete forcing number $`\mathrm{cf}(G_k) = 3P + 2k`$ |
| `ChainPacking.lean` | `ChainPacking` | `chainVal_join`, `chainCap_bound`, `chain_weak_duality`, `chainHalf_cost`, `chain_two_inside`, `chain_half_cover`, `extra_row_spec`, `mk_head_rowL`, `lift_head_bands`, `lift_tail_bag`, `chain_pack_integral`, `chain_pack_half`, `split_bag_head`, `chain_pack_integral_upper`, `chain_face`, `unbounded_barnette_gaps` | Integer-scaled rational LP duality ($`d = 2`$ for $`\nu^* = \tau^* = 3P + \frac{3}{2}k`$), exact integral frame packing $`\nu_{\mathrm{fr}} = 3P + k`$, exact facial cover $`\tau_{\mathrm{face}} = 3P`$, and the master theorem `unbounded_barnette_gaps` proving simultaneous linear gaps on $`C_k(2,2,2)`$ for all $`k \ge 1`$ |

## Trust Boundary (Outside the Lean Kernel)

The following standard steps are intentionally kept outside the Lean `4.36.0` kernel and are documented transparently in the manuscript:

1. **Planar/polyhedral realization:** Identifying simple Eulerian spherical triangulations with $`3`$-connected cubic bipartite plane graphs (Steinitz's theorem / planar duality) and identifying facet-triangle gluing with primal $`3`$-edge-cut connected sum.
2. **Continuous LP optimum equivalence:** Passing from integer-scaled packing multisets (capacity $`d`$) and integer-scaled cover masks (demand $`d`$) to real-valued LP optima $`\nu^*(G) = \tau^*(G)`$ via standard LP weak duality.
3. **Finite computational certificates:** The exhaustive `plantri 5.5 -ba` census ($`8 \le n \le 36`$, $`22{,}263`$ graphs), the splice-collapse table (Table 1 of the paper), the $`H_1`$--$`H_4`$ invariants, the $`G_{3760}`$ zero-port witnesses $`(w_0, S_0)`$, and the fixed-bridge unit bounds $`c_{\mathrm{fix}}(m)`$ ($`1 \le m \le 6`$) are verified outside Lean by two independent exact solvers (C++17 OpenMP, HiGHS LP/MILP, and PySAT `RC2` MaxSAT).
