import Facial
import Collar
namespace Chain
open Theta Ladder Collar
set_option maxHeartbeats 1500000
set_option linter.unusedSimpArgs false

/- Physical top and bottom vertex matching equations for a ladder of n gaps. -/
def row (m : B) (top : Bool) (z : Nat) :=
  if (z % 2 = 0) = (top = true) then m.y z else m.x z
def leftIn (m : B) (top : Bool) (z : Nat) :=
  if z = 0 then (if top then m.a.p else m.a.c) else row m top (z - 1)
def rightIn (n : Nat) (m : B) (top : Bool) (z : Nat) :=
  if z = n then (if (n % 2 = 0) = (top = true) then m.a.d else m.a.q) else row m top z
def Vertices (n : Nat) (m : B) :=
  ∀ z, z ≤ n → ∀ t, leftIn m t z + rightIn n m t z + m.v z = 1

theorem vertexEquations {n : Nat} (hn : 0 < n) (m : B) :
    Vertices n m ↔ Fit n m := by
  constructor
  · intro f
    refine ⟨?_, ?_, ?_⟩
    · have a := f 0 (by omega) true
      have b := f 0 (by omega) false
      simp [leftIn, rightIn, row, show 0 ≠ n by omega] at a b
      exact ⟨a, b⟩
    · intro i hi
      have a := f (i + 1) (by omega) true
      have b := f (i + 1) (by omega) false
      simp [leftIn, rightIn, row, show i + 1 ≠ n by omega] at a b
      grind
    have a := f n (by omega) true
    have b := f n (by omega) false
    simp [leftIn, rightIn, row, show n ≠ 0 by omega] at a b
    grind
  intro f z hz t
  by_cases b : z = 0
  · subst z
    cases t <;> simp [leftIn, rightIn, row, show 0 ≠ n by omega]
    · exact f.1.2
    exact f.1.1
  by_cases c : z = n
  · subst z
    have := f.2.2
    cases t <;> simp [leftIn, rightIn, row, b] <;> grind
  have := f.2.1 (z - 1) (by omega)
  rw [show z - 1 + 1 = z by omega] at this
  cases t <;> simp [leftIn, rightIn, row, b, c] <;> grind

theorem thetaVertices {i j k : Nat} (hi : 0 < i) (hj : 0 < j) (hk : 0 < k) (a : Tri) :
    PM3 i j k a ↔ Vertices i a.u ∧ Vertices j a.v ∧ Vertices k a.w ∧
    a.u.a.c = a.v.a.d ∧ a.v.a.c = a.w.a.d ∧ a.w.a.c = a.u.a.d ∧
    a.u.a.p + a.v.a.p + a.w.a.p = 1 ∧ a.u.a.q + a.v.a.q + a.w.a.q = 1 := by
  rw [vertexEquations hi, vertexEquations hj, vertexEquations hk]
  rfl

abbrev Param := Nat × Nat × Nat
def ValidParam (t : Param) : Prop := 2 ≤ t.1 ∧ 2 ≤ t.2.1 ∧ 2 ≤ t.2.2
def paramSum (t : Param) : Nat := t.1 + t.2.1 + t.2.2

theorem valid_pos1 {t : Param} (h : ValidParam t) : 0 < 2 * t.1 := by rcases h with ⟨a, _, _⟩; omega
theorem valid_pos2 {t : Param} (h : ValidParam t) : 0 < 2 * t.2.1 := by rcases h with ⟨_, b, _⟩; omega
theorem valid_pos3 {t : Param} (h : ValidParam t) : 0 < 2 * t.2.2 := by rcases h with ⟨_, _, c⟩; omega
theorem valid_ge4_1 {t : Param} (h : ValidParam t) : 4 ≤ 2 * t.1 := by rcases h with ⟨a, _, _⟩; omega
theorem valid_ge4_2 {t : Param} (h : ValidParam t) : 4 ≤ 2 * t.2.1 := by rcases h with ⟨_, b, _⟩; omega
theorem valid_ge4_3 {t : Param} (h : ValidParam t) : 4 ≤ 2 * t.2.2 := by rcases h with ⟨_, _, c⟩; omega

/-- Non-empty chain specification of k >= 1 theta blocks separated by k-1 C_6 collars. -/
inductive Spec where
  | single (t : Param)
  | cons (t : Param) (rest : Spec)

def Spec.headParam : Spec → Param
  | .single t => t
  | .cons t _ => t

def Spec.blocks : Spec → Nat
  | .single _ => 1
  | .cons _ r => r.blocks + 1

def Spec.sumP : Spec → Nat
  | .single t => paramSum t
  | .cons t r => paramSum t + r.sumP

def Spec.valid : Spec → Prop
  | .single t => ValidParam t
  | .cons t r => ValidParam t ∧ r.valid

def uniformSpec : Nat → Spec
  | 0 => .single (2, 2, 2)
  | k + 1 => .cons (2, 2, 2) (uniformSpec k)

theorem uniformSpec_blocks (k : Nat) : (uniformSpec k).blocks = k + 1 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [uniformSpec, Spec.blocks, ih]

theorem uniformSpec_sumP (k : Nat) : (uniformSpec k).sumP = 6 * (k + 1) := by
  induction k with
  | zero => rfl
  | succ k ih => simp [uniformSpec, Spec.sumP, paramSum, ih]; omega

theorem uniformSpec_valid (k : Nat) : (uniformSpec k).valid := by
  induction k with
  | zero => exact ⟨by decide, by decide, by decide⟩
  | succ k ih => exact ⟨⟨by decide, by decide, by decide⟩, ih⟩

/-- Edge-variable assignment on a chain of theta blocks and C_6 collars. -/
def ChainVal : Spec → Type
  | .single _ => Tri
  | .cons _ r => Tri × Collar.Edges × ChainVal r

def headTri {L : Spec} : ChainVal L → Tri :=
  match L with
  | .single _ => id
  | .cons _ _ => fun x => x.1

def poleP (m : Tri) : PoleVec := ⟨m.u.a.p, m.v.a.p, m.w.a.p⟩
def poleQ (m : Tri) : PoleVec := ⟨m.u.a.q, m.v.a.q, m.w.a.q⟩

def blockPM (t : Param) (m : Tri) : Prop := PM3 (2 * t.1) (2 * t.2.1) (2 * t.2.2) m
def blockSame (t : Param) (m l : Tri) : Prop := Same3 (2 * t.1) (2 * t.2.1) (2 * t.2.2) m l
def blockKeep (t : Param) (s m l : Tri) : Prop := Keep3 (2 * t.1) (2 * t.2.1) (2 * t.2.2) s m l
def blockCost (t : Param) (s : Tri) : Nat := cost3 (2 * t.1) (2 * t.2.1) (2 * t.2.2) s

def blockVert (t : Param) (m : Tri) : Prop :=
  Vertices (2 * t.1) m.u ∧ Vertices (2 * t.2.1) m.v ∧ Vertices (2 * t.2.2) m.w ∧
  m.u.a.c = m.v.a.d ∧ m.v.a.c = m.w.a.d ∧ m.w.a.c = m.u.a.d

theorem blockVert_pole_balance {t : Param} {m : Tri} (hv : ValidParam t) (hb : blockVert t m) :
    (poleP m).sum = (poleQ m).sum := by
  have fu := (vertexEquations (valid_pos1 hv) m.u).mp hb.1
  have fv := (vertexEquations (valid_pos2 hv) m.v).mp hb.2.1
  have fw := (vertexEquations (valid_pos3 hv) m.w).mp hb.2.2.1
  have bu := balFit (valid_pos1 hv) fu
  have bv := balFit (valid_pos2 hv) fv
  have bw := balFit (valid_pos3 hv) fw
  have h1 := hb.2.2.2.1
  have h2 := hb.2.2.2.2.1
  have h3 := hb.2.2.2.2.2
  simp only [PoleVec.sum, poleP, poleQ]
  omega

/-- Physical vertex-level matching equations across all blocks and C_6 collars. -/
def ChainVerticesAux : (L : Spec) → ChainVal L → Prop
  | .single t, m => blockVert t m ∧ (poleQ m).sum = 1
  | .cons t r, (m, h, rest) =>
      blockVert t m ∧ CollarFit (poleQ m) (poleP (headTri rest)) h ∧ ChainVerticesAux r rest

def ChainVertices (L : Spec) (x : ChainVal L) : Prop :=
  (poleP (headTri x)).sum = 1 ∧ ChainVerticesAux L x

/-- Decoupled product characterization: every block is a PM3 and every collar is fill. -/
def ChainPM : (L : Spec) → ChainVal L → Prop
  | .single t, m => blockPM t m
  | .cons t r, (m, h, rest) =>
      blockPM t m ∧ h = fill (poleQ m) (poleP (headTri rest)) ∧ ChainPM r rest

theorem chainPM_poleP {L : Spec} {x : ChainVal L} (hp : ChainPM L x) :
    (poleP (headTri x)).sum = 1 := by
  cases L with
  | single t => exact hp.2.2.2.2.2.2.1
  | cons t r => exact hp.1.2.2.2.2.2.2.1

theorem chainVerticesAux_poleQ_one {L : Spec} {x : ChainVal L}
    (hv : L.valid) (ha : ChainVerticesAux L x) :
    (poleQ (headTri x)).sum = 1 := by
  induction L with
  | single t => exact ha.2
  | cons t r ih =>
    rcases x with ⟨m, h, rest⟩
    have hb := Collar.collar_balance ha.2.1
    have hrest_q := ih hv.2 ha.2.2
    have hrest_p : (poleP (headTri rest)).sum = (poleQ (headTri rest)).sum := by
      cases r with
      | single _ => exact blockVert_pole_balance hv.2 ha.2.2.1
      | cons _ _ => exact blockVert_pole_balance hv.2.1 ha.2.2.1
    exact hb.trans (hrest_p.trans hrest_q)

theorem chain_pm_iff (L : Spec) (x : ChainVal L) (hv : L.valid) :
    ChainVertices L x ↔ ChainPM L x := by
  constructor
  · intro ⟨hp1, haux⟩
    induction L with
    | single t =>
      rcases haux with ⟨bv, hq1⟩
      have fu := (vertexEquations (valid_pos1 hv) x.u).mp bv.1
      have fv := (vertexEquations (valid_pos2 hv) x.v).mp bv.2.1
      have fw := (vertexEquations (valid_pos3 hv) x.w).mp bv.2.2.1
      exact ⟨fu, fv, fw, bv.2.2.2.1, bv.2.2.2.2.1, bv.2.2.2.2.2, hp1, hq1⟩
    | cons t r ih =>
      rcases x with ⟨m, h, rest⟩
      rcases haux with ⟨bv, cf, hrest⟩
      have hq1 : (poleQ m).sum = 1 := by
        have := blockVert_pole_balance hv.1 bv
        simpa [headTri] using (this.symm.trans hp1)
      have hp2 : (poleP (headTri rest)).sum = 1 := by
        have := Collar.collar_balance cf
        omega
      have hpm_r := ih rest hv.2 hp2 hrest
      have fu := (vertexEquations (valid_pos1 hv.1) m.u).mp bv.1
      have fv := (vertexEquations (valid_pos2 hv.1) m.v).mp bv.2.1
      have fw := (vertexEquations (valid_pos3 hv.1) m.w).mp bv.2.2.1
      have hfill := Collar.collar_unique hq1 cf (Collar.collar_fit hq1 hp2)
      exact ⟨⟨fu, fv, fw, bv.2.2.2.1, bv.2.2.2.2.1, bv.2.2.2.2.2, hp1, hq1⟩, hfill, hpm_r⟩
  · intro hpm
    refine ⟨chainPM_poleP hpm, ?_⟩
    induction L with
    | single t =>
      have bv := (thetaVertices (valid_pos1 hv) (valid_pos2 hv) (valid_pos3 hv) x).mp hpm
      exact ⟨⟨bv.1, bv.2.1, bv.2.2.1, bv.2.2.2.1, bv.2.2.2.2.1, bv.2.2.2.2.2.1⟩,
        bv.2.2.2.2.2.2.2⟩
    | cons t r ih =>
      rcases x with ⟨m, h, rest⟩
      rcases hpm with ⟨hpm_m, rfl, hpm_r⟩
      have bv := (thetaVertices (valid_pos1 hv.1) (valid_pos2 hv.1) (valid_pos3 hv.1) m).mp hpm_m
      have hq1 : (poleQ m).sum = 1 := bv.2.2.2.2.2.2.2
      have hp2 : (poleP (headTri rest)).sum = 1 := chainPM_poleP hpm_r
      exact ⟨⟨bv.1, bv.2.1, bv.2.2.1, bv.2.2.2.1, bv.2.2.2.2.1, bv.2.2.2.2.2.1⟩,
        Collar.collar_fit hq1 hp2, ih rest hv.2 hpm_r⟩

def chainCost : (L : Spec) → ChainVal L → Nat
  | .single t, s => blockCost t s
  | .cons t r, (s, h, rest) => blockCost t s + h.cost + chainCost r rest

def ChainKeep : (L : Spec) → ChainVal L → ChainVal L → ChainVal L → Prop
  | .single t, s, m, l => blockKeep t s m l
  | .cons t r, (s, hs, sr), (m, hm, mr), (l, hl, lr) =>
      blockKeep t s m l ∧ Collar.Edges.keep hs hm hl ∧ ChainKeep r sr mr lr

def ChainSame : (L : Spec) → ChainVal L → ChainVal L → Prop
  | .single t, m, l => blockSame t m l
  | .cons t r, (m, hm, mr), (l, hl, lr) =>
      blockSame t m l ∧ hm = hl ∧ ChainSame r mr lr

def ChainComplete (L : Spec) (s : ChainVal L) : Prop :=
  ∀ m l, ChainPM L m → ChainPM L l → ChainKeep L s m l → ChainSame L m l

theorem chainKeep_refl (L : Spec) (s m : ChainVal L) : ChainKeep L s m m := by
  induction L with
  | single t => exact ⟨unchanged _ _ _, unchanged _ _ _, unchanged _ _ _, unchangedE _ _, unchangedE _ _, unchangedE _ _⟩
  | cons t r ih =>
    rcases s with ⟨s1, hs, sr⟩
    rcases m with ⟨m1, hm, mr⟩
    exact ⟨⟨unchanged _ _ _, unchanged _ _ _, unchanged _ _ _, unchangedE _ _, unchangedE _ _, unchangedE _ _⟩,
      by simp [Collar.Edges.keep], ih sr mr⟩

theorem chainSame_refl (L : Spec) (m : ChainVal L) : ChainSame L m m := by
  induction L with
  | single t =>
    exact ⟨⟨rfl, fun _ _ => ⟨rfl, rfl⟩, fun _ _ => rfl⟩,
           ⟨rfl, fun _ _ => ⟨rfl, rfl⟩, fun _ _ => rfl⟩,
           ⟨rfl, fun _ _ => ⟨rfl, rfl⟩, fun _ _ => rfl⟩⟩
  | cons t r ih =>
    rcases m with ⟨m1, hm, mr⟩
    exact ⟨⟨⟨rfl, fun _ _ => ⟨rfl, rfl⟩, fun _ _ => rfl⟩,
            ⟨rfl, fun _ _ => ⟨rfl, rfl⟩, fun _ _ => rfl⟩,
            ⟨rfl, fun _ _ => ⟨rfl, rfl⟩, fun _ _ => rfl⟩⟩, rfl, ih mr⟩

def chainPick : (L : Spec) → ChainVal L
  | .single t => pick3 (2 * t.1) (2 * t.2.1) (2 * t.2.2)
  | .cons t r => (pick3 (2 * t.1) (2 * t.2.1) (2 * t.2.2), Collar.Edges.zero, chainPick r)

theorem chainPick_cost (L : Spec) :
    chainCost L (chainPick L) = 3 * L.sumP + 2 * L.blocks := by
  induction L with
  | single t =>
    simp only [chainCost, chainPick, blockCost, Spec.sumP, Spec.blocks, paramSum,
      cost3, pick3, sizeT]
    simp [outside, mark, ZeroP]
    omega
  | cons t r ih =>
    simp only [chainCost, chainPick, blockCost, Spec.sumP, Spec.blocks, paramSum,
      cost3, pick3, sizeT, Collar.Edges.cost, Collar.Edges.posCost,
      Collar.Edges.negCost, Collar.Edges.zero, ih]
    simp [outside, mark, ZeroP]
    omega

theorem chain_upper (L : Spec) (hv : L.valid) :
    ChainComplete L (chainPick L) := by
  induction L with
  | single t =>
    exact upper3 (valid_ge4_1 hv) (valid_ge4_2 hv) (valid_ge4_3 hv)
      (by omega) (by omega) (by omega)
  | cons t r ih =>
    intro m l fm fl hk
    rcases m with ⟨m1, hm, mr⟩
    rcases l with ⟨l1, hl, lr⟩
    have s1 := upper3 (valid_ge4_1 hv.1) (valid_ge4_2 hv.1) (valid_ge4_3 hv.1)
      (by omega) (by omega) (by omega) m1 l1 fm.1 fl.1 hk.1
    have sr := ih hv.2 mr lr fm.2.2 fl.2.2 hk.2.2
    have hq : poleQ m1 = poleQ l1 := by simp [poleQ, s1.1.1, s1.2.1.1, s1.2.2.1]
    have hp : poleP (headTri mr) = poleP (headTri lr) := by
      cases r with
      | single _ => simp [headTri, poleP, sr.1.1, sr.2.1.1, sr.2.2.1]
      | cons _ _ => simp [headTri, poleP, sr.1.1.1, sr.1.2.1.1, sr.1.2.2.1]
    refine ⟨s1, ?_, sr⟩
    rw [fm.2.1, fl.2.1, hq, hp]

/-- Helper: construct a canonical base matching on block `t` with left pole `idx` (0, 1, or 2)
    and right pole `(idx + 1) mod 3`. -/
def baseTri (t : Param) (idx : Nat) : Tri :=
  match idx with
  | 0 => path (2 * t.1) (2 * t.2.1) (2 * t.2.2)
  | 1 => rot (rot (path (2 * t.2.1) (2 * t.2.2) (2 * t.1)))
  | _ => rot (path (2 * t.2.2) (2 * t.1) (2 * t.2.1))

theorem baseTri_PM {t : Param} (hv : ValidParam t) (idx : Nat) :
    blockPM t (baseTri t idx) := by
  have h1 := valid_pos1 hv
  have h2 := valid_pos2 hv
  have h3 := valid_pos3 hv
  match idx with
  | 0 => exact pathPM h1 h2 h3
  | 1 => exact pmrot (pmrot (pathPM h2 h3 h1))
  | _ + 2 => exact pmrot (pathPM h3 h1 h2)

/-- Canonical matching on a chain placing `head` at the front and `baseTri r.headParam nIdx` next. -/
def fillChainWith : (L : Spec) → (head : Tri) → (nextIdx : Nat) → ChainVal L
  | .single _, head, _ => head
  | .cons _ r, head, nIdx =>
      let tail := fillChainWith r (baseTri r.headParam nIdx) 0
      (head, fill (poleQ head) (poleP (headTri tail)), tail)

theorem headTri_fillChainWith (L : Spec) (h : Tri) (nIdx : Nat) :
    headTri (fillChainWith L h nIdx) = h := by
  cases L <;> rfl

theorem fillChainWith_PM {L : Spec} {h : Tri} (hv : L.valid) (nIdx : Nat)
    (hh : blockPM L.headParam h) :
    ChainPM L (fillChainWith L h nIdx) := by
  induction L generalizing h nIdx with
  | single t0 => exact hh
  | cons t0 r ih =>
    have hnext : blockPM r.headParam (baseTri r.headParam nIdx) := by
      cases r with
      | single _ => exact baseTri_PM hv.2 nIdx
      | cons _ _ => exact baseTri_PM hv.2.1 nIdx
    exact ⟨hh, rfl, ih hv.2 0 hnext⟩

theorem baseTri_poleP (t : Param) :
    poleP (baseTri t 0) = ⟨1, 0, 0⟩ ∧
    poleP (baseTri t 1) = ⟨0, 1, 0⟩ ∧
    poleP (baseTri t 2) = ⟨0, 0, 1⟩ := by
  simp [baseTri, rot, path, basic, poleP]

theorem baseTri_poleQ (t : Param) :
    poleQ (baseTri t 0) = ⟨0, 1, 0⟩ ∧
    poleQ (baseTri t 1) = ⟨0, 0, 1⟩ ∧
    poleQ (baseTri t 2) = ⟨1, 0, 0⟩ := by
  simp [baseTri, rot, path, basic, poleQ]

/-- Single-block hitting bound: if a triple `(s, leftNeg, rightPos)` hits all square flips
    and all 3 cyclic path switches of block `t`, its budget is at least `3 * paramSum t + 2`. -/
theorem block_budget_lower {t : Param} (_hv : ValidParam t)
    (s : Tri) (leftNeg rightPos : Collar.Edges)
    (hsq_u : Sq (2 * t.1) s.u) (hsq_v : Sq (2 * t.2.1) s.v) (hsq_w : Sq (2 * t.2.2) s.w)
    (h01 : 0 < s.u.a.p + s.u.a.c + s.v.a.q + s.v.v 0 + s.w.v (2 * t.2.2) + leftNeg.h21 + rightPos.h20)
    (h12 : 0 < s.v.a.p + s.v.a.c + s.w.a.q + s.w.v 0 + s.u.v (2 * t.1) + leftNeg.h02 + rightPos.h01)
    (h20 : 0 < s.w.a.p + s.w.a.c + s.u.a.q + s.u.v 0 + s.v.v (2 * t.2.1) + leftNeg.h10 + rightPos.h12) :
    3 * paramSum t + 2 ≤ blockCost t s + leftNeg.negCost + rightPos.posCost := by
  have su := sqT t.1 s.u hsq_u
  have sv := sqT t.2.1 s.v hsq_v
  have sw := sqT t.2.2 s.w hsq_w
  simp only [blockCost, cost3, outside, paramSum, Collar.Edges.posCost, Collar.Edges.negCost]
  omega

/-- Direct inductive lower bound by threading an arbitrary `leftNeg` collar predicate. -/
def LeftHit (leftNeg : Collar.Edges) (L : Spec) (s : ChainVal L) : Prop :=
  ∀ (q_prev : PoleVec) (m l : ChainVal L),
    q_prev.sum = 1 → ChainPM L m → ChainPM L l →
    ChainKeep L s m l →
    Edges.keep leftNeg (fill q_prev (poleP (headTri m))) (fill q_prev (poleP (headTri l))) →
    ChainSame L m l

theorem leftHit_of_complete {L : Spec} {s : ChainVal L} (hc : ChainComplete L s) :
    LeftHit Collar.Edges.zero L s := by
  intro _ m l _ fm fl hk _
  exact hc m l fm fl hk

/-- Shift helper for cyclic rotation of `Collar.Edges` under `rot` on `Tri`. -/
def rotEdges (h : Collar.Edges) : Collar.Edges :=
  ⟨h.h12, h.h10, h.h21, h.h20, h.h01, h.h02⟩

theorem rotEdges_posCost (h : Collar.Edges) : (rotEdges h).posCost = h.posCost := by
  simp [rotEdges, Collar.Edges.posCost]; omega

theorem rotEdges_negCost (h : Collar.Edges) : (rotEdges h).negCost = h.negCost := by
  simp [rotEdges, Collar.Edges.negCost]; omega

theorem block_sq_and_path_head {t : Param} (hv : ValidParam t) {s : Tri}
    {leftNeg rightPos : Collar.Edges}
    (hh : ∀ (q_prev p_next : PoleVec) (m l : Tri),
      q_prev.sum = 1 → p_next.sum = 1 → blockPM t m → blockPM t l →
      blockKeep t s m l →
      Edges.keep leftNeg (fill q_prev (poleP m)) (fill q_prev (poleP l)) →
      Edges.keep rightPos (fill (poleQ m) p_next) (fill (poleQ l) p_next) →
      blockSame t m l) :
    3 * paramSum t + 2 ≤ blockCost t s + leftNeg.negCost + rightPos.posCost := by
  have sq_one : ∀ (u : Tri) (t' : Param) (ln rp : Collar.Edges), ValidParam t' →
      (∀ (q_prev p_next : PoleVec) (m l : Tri),
        q_prev.sum = 1 → p_next.sum = 1 → blockPM t' m → blockPM t' l →
        blockKeep t' u m l →
        Edges.keep ln (fill q_prev (poleP m)) (fill q_prev (poleP l)) →
        Edges.keep rp (fill (poleQ m) p_next) (fill (poleQ l) p_next) →
        blockSame t' m l) → Sq (2 * t'.1) u.u := by
    intro u t' ln rp hv' hloc
    apply sqForce
    intro a ha
    have hv1 := valid_pos1 hv'
    have hv2 := valid_pos2 hv'
    have hv3 := valid_pos3 hv'
    let v := basic (2 * t'.2.1) 1 0
    let w := basic (2 * t'.2.2) 0 1
    have f : blockPM t' ⟨Ladder.flip a, v, w⟩ :=
      ⟨flipFit ha, baseFit hv2 (by decide) (by decide), baseFit hv3 (by decide) (by decide), rfl, rfl, rfl, rfl, rfl⟩
    have g : blockPM t' ⟨basic (2 * t'.1) 0 0, v, w⟩ :=
      ⟨baseFit hv1 (by decide) (by decide), baseFit hv2 (by decide) (by decide),
       baseFit hv3 (by decide) (by decide), rfl, rfl, rfl, rfl, rfl⟩
    constructor
    · intro b
      exact (diffFlip a ha).1 (hloc ⟨1, 0, 0⟩ ⟨1, 0, 0⟩ _ _ rfl rfl f g
        ⟨b, unchanged _ _ _, unchanged _ _ _, unchangedE _ _, unchangedE _ _, unchangedE _ _⟩
        (by simp [Edges.keep, poleP, Ladder.flip, basic, ZeroP])
        (by simp [Edges.keep, poleQ, Ladder.flip, basic, ZeroP])).1
    · intro b
      exact (diffFlip a ha).2 (hloc ⟨1, 0, 0⟩ ⟨1, 0, 0⟩ _ _ rfl rfl g f
        ⟨b, unchanged _ _ _, unchanged _ _ _, unchangedE _ _, unchangedE _ _, unchangedE _ _⟩
        (by simp [Edges.keep, poleP, Ladder.flip, basic, ZeroP])
        (by simp [Edges.keep, poleQ, Ladder.flip, basic, ZeroP])).1
  -- Direct path hits for 0->1, 1->2, 2->0 using collar_right_step_* (neg) and collar_left_step_* (pos)
  have p_hit : ∀ (i0 j0 k0 : Nat) (_hi0 : 2 ≤ i0) (_hj0 : 2 ≤ j0) (_hk0 : 2 ≤ k0)
      (u : Tri) (ln rp : Collar.Edges)
      (_hloc : ∀ (q_prev p_next : PoleVec) (m l : Tri),
        q_prev.sum = 1 → p_next.sum = 1 →
        PM3 (2 * i0) (2 * j0) (2 * k0) m → PM3 (2 * i0) (2 * j0) (2 * k0) l →
        Keep3 (2 * i0) (2 * j0) (2 * k0) u m l →
        Edges.keep ln (fill q_prev (poleP m)) (fill q_prev (poleP l)) →
        Edges.keep rp (fill (poleQ m) p_next) (fill (poleQ l) p_next) →
        Same3 (2 * i0) (2 * j0) (2 * k0) m l),
      0 < u.u.a.p + u.u.a.c + u.v.a.q + u.v.v 0 + u.w.v (2 * k0) + ln.h21 + rp.h20 := by
    intro i0 j0 k0 hi0 hj0 hk0 u ln rp hloc
    apply Classical.byContradiction
    intro no
    let m := path (2 * i0) (2 * j0) (2 * k0)
    let l : Tri := ⟨basic (2 * i0) 0 0, basic (2 * j0) 1 0, basic (2 * k0) 0 1⟩
    have hm : PM3 (2 * i0) (2 * j0) (2 * k0) m := pathPM (by omega) (by omega) (by omega)
    have hl : PM3 (2 * i0) (2 * j0) (2 * k0) l :=
      ⟨baseFit (by omega) (by decide) (by decide),
       baseFit (by omega) (by decide) (by decide),
       baseFit (by omega) (by decide) (by decide), rfl, rfl, rfl, rfl, rfl⟩
    have hk : Keep3 (2 * i0) (2 * j0) (2 * k0) u m l := by
      simp [Keep3, Keep, Ext, K, basic, path, m, l]; grind
    have hcL : Edges.keep ln (fill ⟨0, 1, 0⟩ (poleP m)) (fill ⟨0, 1, 0⟩ (poleP l)) := by
      have : poleP m = ⟨1, 0, 0⟩ := by simp [poleP, m, path, basic]
      have : poleP l = ⟨0, 1, 0⟩ := by simp [poleP, l, basic]
      simp_all [Edges.keep, fill]
    have hcR : Edges.keep rp (fill (poleQ m) ⟨0, 1, 0⟩) (fill (poleQ l) ⟨0, 1, 0⟩) := by
      have : poleQ m = ⟨0, 1, 0⟩ := by simp [poleQ, m, path, basic]
      have : poleQ l = ⟨0, 0, 1⟩ := by simp [poleQ, l, basic]
      simp_all [Edges.keep, fill]
    have bad := (hloc ⟨0, 1, 0⟩ ⟨0, 1, 0⟩ m l rfl rfl hm hl hk hcL hcR).1.1
    simp [m, path, basic, l] at bad
  -- Rotate `hh` once: (s, ln, rp) on (t.1, t.2.1, t.2.2) -> (rot s, rotEdges ln, rotEdges rp) on (t.2.1, t.2.2, t.1)
  have hh_rot : ∀ {t' : Param} {u : Tri} {ln rp : Collar.Edges},
      (∀ (q_prev p_next : PoleVec) (m l : Tri),
        q_prev.sum = 1 → p_next.sum = 1 → blockPM t' m → blockPM t' l →
        blockKeep t' u m l →
        Edges.keep ln (fill q_prev (poleP m)) (fill q_prev (poleP l)) →
        Edges.keep rp (fill (poleQ m) p_next) (fill (poleQ l) p_next) →
        blockSame t' m l) →
      (∀ (q_prev p_next : PoleVec) (m l : Tri),
        q_prev.sum = 1 → p_next.sum = 1 →
        blockPM (t'.2.1, t'.2.2, t'.1) m → blockPM (t'.2.1, t'.2.2, t'.1) l →
        blockKeep (t'.2.1, t'.2.2, t'.1) (rot u) m l →
        Edges.keep (rotEdges ln) (fill q_prev (poleP m)) (fill q_prev (poleP l)) →
        Edges.keep (rotEdges rp) (fill (poleQ m) p_next) (fill (poleQ l) p_next) →
        blockSame (t'.2.1, t'.2.2, t'.1) m l) := by
    intro t' u ln rp hloc q_prev p_next m l hq hp hm hl hk hcL hcR
    let q' : PoleVec := ⟨q_prev.e2, q_prev.e0, q_prev.e1⟩
    let p' : PoleVec := ⟨p_next.e2, p_next.e0, p_next.e1⟩
    have hq' : q'.sum = 1 := by simp [q', PoleVec.sum] at hq ⊢; omega
    have hp' : p'.sum = 1 := by simp [p', PoleVec.sum] at hp ⊢; omega
    have res := hloc q' p' (rot (rot m)) (rot (rot l)) hq' hp' (pmrot (pmrot hm)) (pmrot (pmrot hl))
      ⟨hk.2.2.1, hk.1, hk.2.1, hk.2.2.2.2.2, hk.2.2.2.1, hk.2.2.2.2.1⟩
      (by
        rcases q_prev with ⟨q0, q1, q2⟩
        simp only [Edges.keep, fill, poleP, rot, rotEdges, q'] at hcL ⊢
        exact ⟨hcL.2.2.2.2.1, hcL.2.2.2.2.2, hcL.2.1, hcL.1, hcL.2.2.2.1, hcL.2.2.1⟩)
      (by
        rcases p_next with ⟨p0, p1, p2⟩
        simp only [Edges.keep, fill, poleQ, rot, rotEdges, p'] at hcR ⊢
        exact ⟨hcR.2.2.2.2.1, hcR.2.2.2.2.2, hcR.2.1, hcR.1, hcR.2.2.2.1, hcR.2.2.1⟩)
    exact ⟨res.2.1, res.2.2, res.1⟩
  have h1 := hh_rot hh
  have h2 := hh_rot h1
  have su := sq_one s t leftNeg rightPos hv hh
  have sv := sq_one (rot s) (t.2.1, t.2.2, t.1) (rotEdges leftNeg) (rotEdges rightPos) ⟨hv.2.1, hv.2.2, hv.1⟩ h1
  have sw := sq_one (rot (rot s)) (t.2.2, t.1, t.2.1) (rotEdges (rotEdges leftNeg)) (rotEdges (rotEdges rightPos)) ⟨hv.2.2, hv.1, hv.2.1⟩ h2
  have p0 := p_hit t.1 t.2.1 t.2.2 hv.1 hv.2.1 hv.2.2 s leftNeg rightPos hh
  have p1 := p_hit t.2.1 t.2.2 t.1 hv.2.1 hv.2.2 hv.1 (rot s) (rotEdges leftNeg) (rotEdges rightPos) h1
  have p2 := p_hit t.2.2 t.1 t.2.1 hv.2.2 hv.1 hv.2.1 (rot (rot s)) (rotEdges (rotEdges leftNeg)) (rotEdges (rotEdges rightPos)) h2
  dsimp [rot, rotEdges] at sv sw p1 p2
  exact block_budget_lower hv s leftNeg rightPos su sv sw p0 (by omega) (by omega)

theorem chain_lower_ind (L : Spec) (hv : L.valid) (s : ChainVal L) (leftNeg : Collar.Edges)
    (hh : LeftHit leftNeg L s) :
    3 * L.sumP + 2 * L.blocks ≤ leftNeg.negCost + chainCost L s := by
  induction L generalizing leftNeg with
  | single t =>
    have hhead : ∀ (q_prev p_next : PoleVec) (m l : Tri),
        q_prev.sum = 1 → p_next.sum = 1 → blockPM t m → blockPM t l →
        blockKeep t s m l →
        Edges.keep leftNeg (fill q_prev (poleP m)) (fill q_prev (poleP l)) →
        Edges.keep Collar.Edges.zero (fill (poleQ m) p_next) (fill (poleQ l) p_next) →
        blockSame t m l := by
      intro q_prev _ m l hq _ fm fl hk hcL _
      exact hh q_prev m l hq fm fl hk hcL
    have hb := block_sq_and_path_head hv hhead
    simp only [Collar.Edges.posCost, Collar.Edges.zero] at hb
    simp only [Spec.sumP, Spec.blocks, chainCost]
    omega
  | cons t r ih =>
    rcases s with ⟨s1, hs, sr⟩
    -- 1. Head budget bound using `hs` as rightPos
    have hhead : ∀ (q_prev p_next : PoleVec) (m l : Tri),
        q_prev.sum = 1 → p_next.sum = 1 → blockPM t m → blockPM t l →
        blockKeep t s1 m l →
        Edges.keep leftNeg (fill q_prev (poleP m)) (fill q_prev (poleP l)) →
        Edges.keep hs (fill (poleQ m) p_next) (fill (poleQ l) p_next) →
        blockSame t m l := by
      intro q_prev p_next m l hq hp fm fl hk hcL hcR
      have hex_idx : ∃ idx : Nat, poleP (baseTri r.headParam idx) = p_next := by
        rcases p_next with ⟨e0, e1, e2⟩
        simp only [PoleVec.sum] at hp
        have he0 : e0 = 0 ∨ e0 = 1 := by omega
        have he1 : e1 = 0 ∨ e1 = 1 := by omega
        have he2 : e2 = 0 ∨ e2 = 1 := by omega
        rcases he0 with rfl | rfl <;> rcases he1 with rfl | rfl <;> rcases he2 with rfl | rfl <;> try omega
        · exact ⟨2, (baseTri_poleP r.headParam).2.2⟩
        · exact ⟨1, (baseTri_poleP r.headParam).2.1⟩
        · exact ⟨0, (baseTri_poleP r.headParam).1⟩
      obtain ⟨idx, hidx⟩ := hex_idx
      let tailHead := baseTri r.headParam idx
      let tail := fillChainWith r tailHead 0
      have hhead_pm : blockPM r.headParam tailHead := by
        cases r with
        | single _ => exact baseTri_PM hv.2 idx
        | cons _ _ => exact baseTri_PM hv.2.1 idx
      have htail_pm : ChainPM r tail := fillChainWith_PM hv.2 0 hhead_pm
      have htail_p : poleP (headTri tail) = p_next := by
        rw [headTri_fillChainWith]; exact hidx
      have cm : ChainPM (.cons t r) (m, fill (poleQ m) (poleP (headTri tail)), tail) := ⟨fm, rfl, htail_pm⟩
      have cl : ChainPM (.cons t r) (l, fill (poleQ l) (poleP (headTri tail)), tail) := ⟨fl, rfl, htail_pm⟩
      have ck : ChainKeep (.cons t r) (s1, hs, sr)
          (m, fill (poleQ m) (poleP (headTri tail)), tail)
          (l, fill (poleQ l) (poleP (headTri tail)), tail) :=
        ⟨hk, by rwa [htail_p], chainKeep_refl r sr tail⟩
      exact (hh q_prev _ _ hq cm cl ck hcL).1
    have hb_head := block_sq_and_path_head hv.1 hhead
    -- 2. Tail budget bound using `hs` as leftNeg
    have htail : LeftHit hs r sr := by
      intro q_prev m l hq fm fl hk hcL
      have hex_q : ∃ idx : Nat, poleQ (baseTri t idx) = q_prev := by
        rcases q_prev with ⟨e0, e1, e2⟩
        simp only [PoleVec.sum] at hq
        have he0 : e0 = 0 ∨ e0 = 1 := by omega
        have he1 : e1 = 0 ∨ e1 = 1 := by omega
        have he2 : e2 = 0 ∨ e2 = 1 := by omega
        rcases he0 with rfl | rfl <;> rcases he1 with rfl | rfl <;> rcases he2 with rfl | rfl <;> try omega
        · exact ⟨1, (baseTri_poleQ t).2.1⟩
        · exact ⟨0, (baseTri_poleQ t).1⟩
        · exact ⟨2, (baseTri_poleQ t).2.2⟩
      obtain ⟨idx, hidx⟩ := hex_q
      let hm1 := baseTri t idx
      have hfm1 : blockPM t hm1 := baseTri_PM hv.1 idx
      have cm : ChainPM (.cons t r) (hm1, fill (poleQ hm1) (poleP (headTri m)), m) := ⟨hfm1, rfl, fm⟩
      have cl : ChainPM (.cons t r) (hm1, fill (poleQ hm1) (poleP (headTri l)), l) := ⟨hfm1, rfl, fl⟩
      have ck : ChainKeep (.cons t r) (s1, hs, sr)
          (hm1, fill (poleQ hm1) (poleP (headTri m)), m)
          (hm1, fill (poleQ hm1) (poleP (headTri l)), l) :=
        ⟨⟨unchanged _ _ _, unchanged _ _ _, unchanged _ _ _, unchangedE _ _, unchangedE _ _, unchangedE _ _⟩,
         by rwa [hidx], hk⟩
      have hc0 : Edges.keep leftNeg (fill ⟨1, 0, 0⟩ (poleP hm1)) (fill ⟨1, 0, 0⟩ (poleP hm1)) := by
        simp [Edges.keep]
      exact (hh ⟨1, 0, 0⟩ _ _ rfl cm cl ck hc0).2.2
    have hb_tail := ih hv.2 sr hs htail
    have hsplit := Collar.collar_cost_split hs
    simp only [Spec.sumP, Spec.blocks, chainCost]
    omega

theorem chain_lower (L : Spec) (hv : L.valid) (s : ChainVal L) (hc : ChainComplete L s) :
    3 * L.sumP + 2 * L.blocks ≤ chainCost L s := by
  have h := chain_lower_ind L hv s Collar.Edges.zero (leftHit_of_complete hc)
  simp only [Collar.Edges.negCost, Collar.Edges.zero] at h
  omega

/-- Exact complete forcing number of every cube-collared theta-chain C_k(p^(1),...,p^(k)). -/
theorem chain_cf (L : Spec) (hv : L.valid) :
    (∃ s, ChainComplete L s ∧ chainCost L s = 3 * L.sumP + 2 * L.blocks) ∧
    ∀ s, ChainComplete L s → 3 * L.sumP + 2 * L.blocks ≤ chainCost L s :=
  ⟨⟨chainPick L, chain_upper L hv, chainPick_cost L⟩, chain_lower L hv⟩

end Chain
