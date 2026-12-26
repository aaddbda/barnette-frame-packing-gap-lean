import Sphere
/- Dual triangulation gluing certificates for cube-collared Barnette chains.
   Gluing two simple Eulerian triangulations along a common facet triangle
   replaces two facets by a separating 3-cycle and adds vertex degrees as
   d_new = d_1 + d_2 - 2 on the three boundary vertices, leaving all other
   vertex degrees unchanged. -/
namespace DualChain
open Surface
set_option linter.unusedSimpArgs false

/-- Sum of incidences of vertex `w` in a list of facets (generic over vertex type). -/
def deg {α : Type} [DecidableEq α] (w : α) : List (α × α × α) → Nat
  | [] => 0
  | (a, b, c) :: l =>
      (if w = a then 1 else 0) + (if w = b then 1 else 0) + (if w = c then 1 else 0) + deg w l

theorem deg_append {α : Type} [DecidableEq α] (w : α) (l r : List (α × α × α)) :
    deg w (l ++ r) = deg w l + deg w r := by
  induction l with
  | nil => simp [deg]
  | cons f l ih => rcases f with ⟨_, _, _⟩; simp [deg, ih, Nat.add_assoc]

/-- Facet-triangle gluing: remove one triangle `f` from each triangulation's remaining list. -/
def glueList {α : Type} (l1 l2 : List (α × α × α)) : List (α × α × α) := l1 ++ l2

theorem glue_length {α : Type} (f : α × α × α) (l1 l2 : List (α × α × α)) :
    (glueList l1 l2).length + 2 = (f :: l1).length + (f :: l2).length := by
  simp [glueList, List.length_append]
  omega

theorem glue_deg_boundary {α : Type} [DecidableEq α] {a b c : α}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (l1 l2 : List (α × α × α)) :
    deg a (glueList l1 l2) + 2 = deg a ((a, b, c) :: l1) + deg a ((a, b, c) :: l2) ∧
    deg b (glueList l1 l2) + 2 = deg b ((a, b, c) :: l1) + deg b ((a, b, c) :: l2) ∧
    deg c (glueList l1 l2) + 2 = deg c ((a, b, c) :: l1) + deg c ((a, b, c) :: l2) := by
  simp only [glueList, deg_append, deg, ite_true, hab, hac, hbc, hab.symm, hac.symm, hbc.symm,
    ite_false]
  omega

theorem glue_deg_other {α : Type} [DecidableEq α] {w a b c : α}
    (hwa : w ≠ a) (hwb : w ≠ b) (hwc : w ≠ c)
    (l1 l2 : List (α × α × α)) :
    deg w (glueList l1 l2) = deg w ((a, b, c) :: l1) + deg w ((a, b, c) :: l2) := by
  simp only [glueList, deg_append, deg, hwa, hwb, hwc, ite_false]
  omega

/-- Pure (4,6,8)-polyhedron collar degree identity:
    gluing two (6,6,6) boundary triangles via an octahedron's opposite (4,4,4)
    triangles produces degree 6 + 4 - 2 = 8 on all six boundary vertices. -/
theorem pure468_collar_degree (d_block d_collar : Nat)
    (hb : d_block = 6) (hc : d_collar = 4) :
    d_block + d_collar - 2 = 8 := by omega

/-- Order identity for k copies of T(2,2,2) (32 vertices) joined by k-1 octahedra Q_3 (8 vertices):
    each triangle-sum removes 2 vertices (1 from each side). -/
def collaredThetaOrder : Nat → Nat
  | 0 => 0
  | 1 => 32
  | k + 1 => collaredThetaOrder k + (8 - 2) + (32 - 2)

theorem collaredThetaOrder_formula (k : Nat) (hk : 1 ≤ k) :
    collaredThetaOrder k = 36 * k - 4 := by
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => rfl
    | succ k' =>
      have := ih (by omega)
      simp only [collaredThetaOrder] at *
      omega

/-- Face-vector counts for uniform C_k(2,2,2): 4^(12k), 8^6, 10^(6k-6). -/
theorem collaredTheta_face_sum (k : Nat) (hk : 1 ≤ k) :
    12 * k + 6 + (6 * k - 6) = 18 * k ∧
    4 * (12 * k) + 8 * 6 + 10 * (6 * k - 6) = 2 * (6 * (6 * k) + 18 * k - 6) := by
  omega

/-- Order identity for the pure (4,6,8)-polyhedron chain H_k (k copies of G_3760, 34 vertices,
    joined by k-1 octahedra Q_3, 8 vertices). -/
def pure468Order : Nat → Nat
  | 0 => 0
  | 1 => 34
  | k + 1 => pure468Order k + (8 - 2) + (34 - 2)

theorem pure468Order_formula (k : Nat) (hk : 1 ≤ k) :
    pure468Order k = 38 * k - 4 := by
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => rfl
    | succ k' =>
      have := ih (by omega)
      simp only [pure468Order] at *
      omega

/-- Face-vector counts for H_k: 4^(8k), 6^(3k+6), 8^(8k-6). -/
theorem pure468_face_sum (k : Nat) (hk : 1 ≤ k) :
    8 * k + (3 * k + 6) + (8 * k - 6) = 19 * k ∧
    4 * (8 * k) + 6 * (3 * k + 6) + 8 * (8 * k - 6) = 2 * (57 * k - 6) := by
  omega

/-- Every facet of T(2,2,2) (dual: theta 4 4 4) contains at least one long-face
    vertex (top i or bot i), each of which has degree 8. -/
def isLong : V → Prop
  | .top _ => True
  | .bot _ => True
  | .sq _ _ => False

theorem theta_facet_has_long (f : Facet) (hf : f ∈ theta 4 4 4) :
    isLong f.1 ∨ isLong f.2.1 ∨ isLong f.2.2 := by
  have hhead : ∀ i a b n g, g ∈ chain i a n b → isLong g.1 := by
    intro i a b n g hg
    induction n generalizing b with
    | zero =>
      simp only [chain, pair, List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl <;> trivial
    | succ n ih =>
      simp only [chain, pair, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with h1 | rfl | rfl
      · exact ih _ h1
      · trivial
      · trivial
  simp only [theta, poles, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with h0 | h1 | h2 | rfl | rfl
  · exact Or.inl (hhead _ _ _ _ _ h0)
  · exact Or.inl (hhead _ _ _ _ _ h1)
  · exact Or.inl (hhead _ _ _ _ _ h2)
  · exact Or.inl trivial
  · exact Or.inl trivial

/-- 3-edge-cut face-length barrier on T(2,2,2): every facet of `theta 4 4 4`
    contains a dual vertex of degree 8. Therefore gluing `theta 4 4 4` along any
    facet to any triangulation whose boundary vertex has degree >= 4 yields a
    dual vertex (primal face) of degree >= 8 + 4 - 2 = 10. -/
theorem theta_3cut_face_barrier (f : Facet) (hf : f ∈ theta 4 4 4) (d_other : Nat) (hd : 4 ≤ d_other) :
    (val f.1 (theta 4 4 4) = 8 ∧ 10 ≤ val f.1 (theta 4 4 4) + d_other - 2) ∨
    (val f.2.1 (theta 4 4 4) = 8 ∧ 10 ≤ val f.2.1 (theta 4 4 4) + d_other - 2) ∨
    (val f.2.2 (theta 4 4 4) = 8 ∧ 10 ≤ val f.2.2 (theta 4 4 4) + d_other - 2) := by
  have hhead : ∀ i a b n g, g ∈ chain i a n b →
      g.1 = V.top i ∨ g.1 = V.bot i := by
    intro i a b n g hg
    induction n generalizing b with
    | zero =>
      simp only [chain, pair, List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    | succ n ih =>
      simp only [chain, pair, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with h1 | rfl | rfl
      · exact ih _ h1
      · exact Or.inl rfl
      · exact Or.inr rfl
  have hlong := thetaLong 4 4 4
  have hval_top : ∀ j, j ≤ 2 → val (V.top j) (theta 4 4 4) = 8 := by
    intro j hj
    match j with
    | 0 => exact hlong.1
    | 1 => exact hlong.2.2.1
    | 2 => exact hlong.2.2.2.2.1
  have hval_bot : ∀ j, j ≤ 2 → val (V.bot j) (theta 4 4 4) = 8 := by
    intro j hj
    match j with
    | 0 => exact hlong.2.1
    | 1 => exact hlong.2.2.2.1
    | 2 => exact hlong.2.2.2.2.2
  simp only [theta, poles, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hf
  have hfirst : (∃ j, j ≤ 2 ∧ f.1 = V.top j) ∨ (∃ j, j ≤ 2 ∧ f.1 = V.bot j) := by
    rcases hf with h0 | h1 | h2 | rfl | rfl
    · rcases hhead 0 _ _ 4 f h0 with e | e
      · exact Or.inl ⟨0, by omega, e⟩
      · exact Or.inr ⟨0, by omega, e⟩
    · rcases hhead 1 _ _ 4 f h1 with e | e
      · exact Or.inl ⟨1, by omega, e⟩
      · exact Or.inr ⟨1, by omega, e⟩
    · rcases hhead 2 _ _ 4 f h2 with e | e
      · exact Or.inl ⟨2, by omega, e⟩
      · exact Or.inr ⟨2, by omega, e⟩
    · exact Or.inl ⟨0, by omega, rfl⟩
    · exact Or.inr ⟨0, by omega, rfl⟩
  left
  rcases hfirst with ⟨j, hj, ej⟩ | ⟨j, hj, ej⟩
  · rw [ej, hval_top j hj]; exact ⟨rfl, by omega⟩
  · rw [ej, hval_bot j hj]; exact ⟨rfl, by omega⟩

/-- Order recurrence for the double-cube-collared pure (4,6,8)-polyhedron B_hat^(m)_t:
    t copies of H_m (38*m - 4 vertices) alternating with 2*t octahedra Q_3 (8 vertices)
    joined along 3*t - 1 separating triangles (each splice removes 2 vertices). -/
def chunked468Order (m : Nat) : Nat → Nat
  | 0 => 0
  | 1 => (38 * m - 4) + 8 + 8 - 4
  | t + 1 => chunked468Order m t + 8 + 8 + (38 * m - 4) - 6

theorem chunked468Order_formula (m t : Nat) (hm : 1 ≤ m) (ht : 1 ≤ t) :
    chunked468Order m t = (38 * m + 6) * t + 2 := by
  induction t with
  | zero => omega
  | succ t ih =>
    cases t with
    | zero =>
      simp [chunked468Order]
      omega
    | succ t' =>
      have h := ih (by omega)
      simp only [chunked468Order, h, Nat.mul_add]
      omega

/-- Face counts, edge-incidence sum, and Euler formula for B_hat^(m)_t:
    face vector 4^(8mt+6), 6^((3m+3)t-3), 8^(8mt). -/
theorem chunked468_euler_faces (m t : Nat) (hm : 1 ≤ m) (ht : 1 ≤ t) :
    (8 * m * t + 6) + ((3 * m + 3) * t - 3) + 8 * m * t = (19 * m + 3) * t + 3 ∧
    4 * (8 * m * t + 6) + 6 * ((3 * m + 3) * t - 3) + 8 * (8 * m * t) =
      2 * ((57 * m + 9) * t + 3) ∧
    ((38 * m + 6) * t + 2) + ((19 * m + 3) * t + 3) = ((57 * m + 9) * t + 3) + 2 := by
  have hmt : 1 ≤ m * t := Nat.mul_le_mul hm ht
  have h1 : 8 * m * t = 8 * (m * t) := Nat.mul_assoc 8 m t
  have h2 : (3 * m + 3) * t = 3 * (m * t) + 3 * t := by
    rw [Nat.add_mul, Nat.mul_assoc]
  have h3 : (19 * m + 3) * t = 19 * (m * t) + 3 * t := by
    rw [Nat.add_mul, Nat.mul_assoc]
  have h4 : (57 * m + 9) * t = 57 * (m * t) + 9 * t := by
    rw [Nat.add_mul, Nat.mul_assoc]
  have h5 : (38 * m + 6) * t = 38 * (m * t) + 6 * t := by
    rw [Nat.add_mul, Nat.mul_assoc]
  rw [h1, h2, h3, h4, h5]
  omega

/-- Linear packing and fractional integrality gap arithmetic for B_hat^(6)_t. -/
theorem chunked468_linear_gaps (t nu cf three_tau : Nat) (_ht : 1 ≤ t)
    (hcf : 126 * t ≤ cf) (hnu : nu ≤ 123 * t + 3) (htau : three_tau ≤ 375 * t + 9) :
    3 * t - 3 ≤ cf - nu ∧ 3 * t - 9 ≤ 3 * cf - three_tau := by
  omega

end DualChain
