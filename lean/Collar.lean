import Std
/- Hexagonal cube-collar C_6 = Q_3 \ {(000), (111)}.
   Vertices on the left shore are beta_0, beta_1, beta_2 (receiving q0, q1, q2
   from the preceding block). Vertices on the right shore are alpha_0, alpha_1,
   alpha_2 (sending p0, p1, p2 to the next block). The 6 collar edges are
   h_{i,j} = beta_i alpha_j for i != j, partitioned into two cyclic triples:
     pos: (0,1), (1,2), (2,0)   [i.e. j = (i+1) mod 3]
     neg: (0,2), (1,0), (2,1)   [i.e. j = (i+2) mod 3] -/
namespace Collar

structure PoleVec where
  e0 : Nat
  e1 : Nat
  e2 : Nat

def PoleVec.sum (v : PoleVec) : Nat := v.e0 + v.e1 + v.e2
def PoleVec.bin (v : PoleVec) : Prop := v.e0 ≤ 1 ∧ v.e1 ≤ 1 ∧ v.e2 ≤ 1

structure Edges where
  h01 : Nat
  h02 : Nat
  h10 : Nat
  h12 : Nat
  h20 : Nat
  h21 : Nat
  deriving DecidableEq

def Edges.zero : Edges := ⟨0, 0, 0, 0, 0, 0⟩
def Edges.add (a b : Edges) : Edges :=
  ⟨a.h01 + b.h01, a.h02 + b.h02, a.h10 + b.h10,
   a.h12 + b.h12, a.h20 + b.h20, a.h21 + b.h21⟩
def Edges.sub (a b : Edges) : Edges :=
  ⟨a.h01 - b.h01, a.h02 - b.h02, a.h10 - b.h10,
   a.h12 - b.h12, a.h20 - b.h20, a.h21 - b.h21⟩

def Edges.posCost (h : Edges) : Nat := h.h01 + h.h12 + h.h20
def Edges.negCost (h : Edges) : Nat := h.h02 + h.h10 + h.h21
def Edges.cost (h : Edges) : Nat := h.posCost + h.negCost

def Edges.val (s h : Edges) : Nat :=
  s.h01 * h.h01 + s.h02 * h.h02 + s.h10 * h.h10 +
  s.h12 * h.h12 + s.h20 * h.h20 + s.h21 * h.h21

def Edges.cap (c : Nat) (h : Edges) : Prop :=
  h.h01 ≤ c ∧ h.h02 ≤ c ∧ h.h10 ≤ c ∧ h.h12 ≤ c ∧ h.h20 ≤ c ∧ h.h21 ≤ c

def Edges.keep (s m l : Edges) : Prop :=
  (0 < s.h01 → m.h01 = 1 → l.h01 = 1) ∧
  (0 < s.h02 → m.h02 = 1 → l.h02 = 1) ∧
  (0 < s.h10 → m.h10 = 1 → l.h10 = 1) ∧
  (0 < s.h12 → m.h12 = 1 → l.h12 = 1) ∧
  (0 < s.h20 → m.h20 = 1 → l.h20 = 1) ∧
  (0 < s.h21 → m.h21 = 1 → l.h21 = 1)

def Edges.keepZero (s m l : Edges) : Prop :=
  Edges.keep s m l

/-- The six degree-1 vertex matching equations of C_6. -/
def CollarFit (q p : PoleVec) (h : Edges) : Prop :=
  q.e0 + h.h01 + h.h02 = 1 ∧
  q.e1 + h.h10 + h.h12 = 1 ∧
  q.e2 + h.h20 + h.h21 = 1 ∧
  p.e0 + h.h10 + h.h20 = 1 ∧
  p.e1 + h.h01 + h.h21 = 1 ∧
  p.e2 + h.h02 + h.h12 = 1

/-- Explicit unique matching on C_6 determined by boundary poles (q, p). -/
def fill (q p : PoleVec) : Edges :=
  ⟨(1 - q.e0) * (1 - p.e1) * (q.e2 + p.e2 - q.e2 * p.e2),
   (1 - q.e0) * (1 - p.e2) * (q.e1 + p.e1 - q.e1 * p.e1),
   (1 - q.e1) * (1 - p.e0) * (q.e2 + p.e2 - q.e2 * p.e2),
   (1 - q.e1) * (1 - p.e2) * (q.e0 + p.e0 - q.e0 * p.e0),
   (1 - q.e2) * (1 - p.e0) * (q.e1 + p.e1 - q.e1 * p.e1),
   (1 - q.e2) * (1 - p.e1) * (q.e0 + p.e0 - q.e0 * p.e0)⟩

theorem collar_balance {q p : PoleVec} {h : Edges} (f : CollarFit q p h) :
    q.sum = p.sum := by
  unfold CollarFit PoleVec.sum at *
  omega

theorem collar_fit {q p : PoleVec} (hq : q.sum = 1) (hp : p.sum = 1) :
    CollarFit q p (fill q p) := by
  rcases q with ⟨q0, q1, q2⟩
  rcases p with ⟨p0, p1, p2⟩
  simp only [PoleVec.sum] at hq hp
  have hq0 : q0 = 0 ∨ q0 = 1 := by omega
  have hq1 : q1 = 0 ∨ q1 = 1 := by omega
  have hq2 : q2 = 0 ∨ q2 = 1 := by omega
  have hp0 : p0 = 0 ∨ p0 = 1 := by omega
  have hp1 : p1 = 0 ∨ p1 = 1 := by omega
  have hp2 : p2 = 0 ∨ p2 = 1 := by omega
  rcases hq0 with rfl | rfl <;> rcases hq1 with rfl | rfl <;> rcases hq2 with rfl | rfl <;>
  rcases hp0 with rfl | rfl <;> rcases hp1 with rfl | rfl <;> rcases hp2 with rfl | rfl <;>
    simp_all [CollarFit, fill]

theorem collar_unique {q p : PoleVec} {h1 h2 : Edges} (hq : q.sum = 1)
    (f1 : CollarFit q p h1) (f2 : CollarFit q p h2) : h1 = h2 := by
  rcases h1 with ⟨a01, a02, a10, a12, a20, a21⟩
  rcases h2 with ⟨b01, b02, b10, b12, b20, b21⟩
  simp only [CollarFit, PoleVec.sum] at hq f1 f2
  have e01 : a01 = b01 := by omega
  have e02 : a02 = b02 := by omega
  have e10 : a10 = b10 := by omega
  have e12 : a12 = b12 := by omega
  have e20 : a20 = b20 := by omega
  have e21 : a21 = b21 := by omega
  simp [e01, e02, e10, e12, e20, e21]

theorem collar_cost_split (h : Edges) : h.cost = h.posCost + h.negCost := rfl

theorem collar_keep_zero (m l : Edges) : Edges.keep Edges.zero m l := by
  simp [Edges.keep, Edges.zero]

theorem collar_val_zero (h : Edges) : Edges.val Edges.zero h = 0 := by
  simp [Edges.val, Edges.zero]

theorem collar_val_add (s a b : Edges) :
    Edges.val s (Edges.add a b) = Edges.val s a + Edges.val s b := by
  simp only [Edges.val, Edges.add, Nat.mul_add]
  omega

theorem collar_cap_bound (c : Nat) (s h : Edges) (hc : Edges.cap c h) :
    Edges.val s h ≤ s.cost * c := by
  rcases hc with ⟨c01, c02, c10, c12, c20, c21⟩
  simp only [Edges.val, Edges.cost, Edges.posCost, Edges.negCost, Nat.add_mul]
  have m01 := Nat.mul_le_mul_left s.h01 c01
  have m02 := Nat.mul_le_mul_left s.h02 c02
  have m10 := Nat.mul_le_mul_left s.h10 c10
  have m12 := Nat.mul_le_mul_left s.h12 c12
  have m20 := Nat.mul_le_mul_left s.h20 c20
  have m21 := Nat.mul_le_mul_left s.h21 c21
  omega

/-- Cyclic pole switches on C_6 with the adjacent block held fixed.
    The three left switches (q: 1->2, 2->0, 0->1) lose only edges in posCost
    ({h20, h01, h12}), and the three right switches (p: 0->1, 1->2, 2->0) lose
    only edges in negCost ({h21, h02, h10}). These two triples partition E(C_6). -/
theorem collar_left_step_01 :
    Edges.sub (fill ⟨0, 1, 0⟩ ⟨0, 1, 0⟩) (fill ⟨0, 0, 1⟩ ⟨0, 1, 0⟩) =
    ⟨0, 0, 0, 0, 1, 0⟩ := by decide

theorem collar_left_step_12 :
    Edges.sub (fill ⟨0, 0, 1⟩ ⟨0, 0, 1⟩) (fill ⟨1, 0, 0⟩ ⟨0, 0, 1⟩) =
    ⟨1, 0, 0, 0, 0, 0⟩ := by decide

theorem collar_left_step_20 :
    Edges.sub (fill ⟨1, 0, 0⟩ ⟨1, 0, 0⟩) (fill ⟨0, 1, 0⟩ ⟨1, 0, 0⟩) =
    ⟨0, 0, 0, 1, 0, 0⟩ := by decide

theorem collar_right_step_01 :
    Edges.sub (fill ⟨0, 1, 0⟩ ⟨1, 0, 0⟩) (fill ⟨0, 1, 0⟩ ⟨0, 1, 0⟩) =
    ⟨0, 0, 0, 0, 0, 1⟩ := by decide

theorem collar_right_step_12 :
    Edges.sub (fill ⟨0, 0, 1⟩ ⟨0, 1, 0⟩) (fill ⟨0, 0, 1⟩ ⟨0, 0, 1⟩) =
    ⟨0, 1, 0, 0, 0, 0⟩ := by decide

theorem collar_right_step_20 :
    Edges.sub (fill ⟨1, 0, 0⟩ ⟨0, 0, 1⟩) (fill ⟨1, 0, 0⟩ ⟨1, 0, 0⟩) =
    ⟨0, 0, 1, 0, 0, 0⟩ := by decide

end Collar
