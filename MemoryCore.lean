module
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Operator.Mul
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Charpoly
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NoncommRing
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/- RotationSteps -/
section
/- Finite numerical core of the all-word rotation law. The arrays are
   square roots of the miss and hit probabilities paired by a toggle. -/
namespace RotationMemory

theorem matchedSign (p q v : ℝ) (hp : |p - 1| ≤ 1 - v)
    (hq : |q - (-1)| ≤ 1 - v) : v ≤ (p - q) / 2 := by
  linarith [(abs_le.mp hp).1, (abs_le.mp hq).2]

theorem toggleInequality {ι : Type*} [Fintype ι] (x y : ι → ℝ) (v b : ℝ)
    (hv : 0 ≤ v) (h : v ≤ 2 * ∑ i, x i * y i)
    (hx : ∑ i, x i ^ 2 = 1 - b) (hy : ∑ i, y i ^ 2 = b) :
    v ^ 2 ≤ 4 * b * (1 - b) := by
  have hs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x y
  rw [hx, hy] at hs
  have ht := mul_self_le_mul_self hv h
  nlinarith only [hs, ht]

theorem hitInterval (v b r : ℝ) (h : v ^ 2 ≤ 4 * b * (1 - b))
    (hr : r ^ 2 = 1 - v ^ 2) (hr0 : 0 ≤ r) :
    (1 - r) / 2 ≤ b ∧ b ≤ (1 + r) / 2 := by
  constructor
  · by_contra! hl
    have hp : 0 < (1 - 2 * b - r) * (1 - 2 * b + r) :=
      mul_pos (by linarith) (by linarith)
    nlinarith only [h, hr, hp]
  · by_contra! hu
    have hp : 0 < (2 * b - 1 - r) * (2 * b - 1 + r) :=
      mul_pos (by linarith) (by linarith)
    nlinarith only [h, hr, hp]

theorem perfectList {ι : Type*} [Fintype ι] (x y : ι → ℝ) (b : ℝ)
    (h : 1 ≤ 2 * ∑ i, x i * y i)
    (hx : ∑ i, x i ^ 2 = 1 - b) (hy : ∑ i, y i ^ 2 = b) :
    b = 1 / 2 := by
  have hs := toggleInequality x y 1 b (by norm_num) h hx hy
  have hb := hitInterval 1 b 0 hs (by norm_num) (le_refl _)
  linarith

theorem noisyList {ι : Type*} [Fintype ι] (x y : ι → ℝ) (b : ℝ)
    (h : 4 / 5 ≤ 2 * ∑ i, x i * y i)
    (hx : ∑ i, x i ^ 2 = 1 - b) (hy : ∑ i, y i ^ 2 = b) :
    1 / 5 ≤ b := by
  have hs := toggleInequality x y (4 / 5) b (by norm_num) h hx hy
  have hb := hitInterval (4 / 5) b (3 / 5) hs (by norm_num) (by norm_num)
  linarith

theorem edgeDeterminant (a b t : ℝ) (ht : t ^ 2 ≤ 1) :
    0 ≤ a ^ 2 * b ^ 2 - (t * a * b) ^ 2 := by
  have h := mul_nonneg (sub_nonneg.mpr ht) (sq_nonneg (a * b))
  nlinarith only [h]

theorem attainVisibility {ι : Type*} [Fintype ι] (x y : ι → ℝ) (v A : ℝ)
    (h : 0 < v) (ha : v ≤ A) (he : A = 2 * ∑ i, x i * y i) :
    2 * (∑ i, (v / A) * (x i * y i)) = v := by
  have hA : 0 < A := h.trans_le ha
  rw [← Finset.mul_sum]
  field_simp
  rw [he]

theorem perfectEdgeBalance {ι : Type*} [Fintype ι] (x y : ι → ℝ)
    (h : 1 ≤ 2 * ∑ i, x i * y i)
    (hn : (∑ i, x i ^ 2) + (∑ i, y i ^ 2) = 1) :
    ∀ i, x i = y i := by
  let f : ι → ℝ := fun i => (x i - y i) ^ 2
  have hs : ∑ i, f i ≤ 0 := by
    simp only [f, sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      mul_assoc, ← Finset.mul_sum]
    linarith
  intro i
  have hi : f i ≤ ∑ j, f j :=
    Finset.single_le_sum (f := f) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  have hh : (x i - y i) ^ 2 = 0 := le_antisymm (hi.trans hs) (sq_nonneg _)
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hh)

theorem layerBudget (n k D : ℕ)
    (h : n.choose k + n.choose (k + 1) ≤ D) :
    (n + 1).choose (k + 1) ≤ D := by
  rw [Nat.choose_succ_succ']
  exact h

theorem layerNoWrap (n j k : ℕ) (hn : 3 ≤ n) (hj : 4 * j < n)
    (hk : 4 * k < n) : j + k < n - 1 := by
  omega

theorem privateAverage {ι : Type*} [Fintype ι] (a : ι → ℝ) (v r : ℝ)
    (hv : ∀ i, v ≤ a i) (hr : ∑ i, a i ≤ r) :
    Fintype.card ι * v ≤ r := by
  have h : ∑ _i : ι, v ≤ ∑ i, a i := Finset.sum_le_sum fun i _ => hv i
  simpa using h.trans hr

theorem shellBias (v r : ℝ) (h : r ^ 2 = 1 - v ^ 2) :
    4 * ((1 - r) / 2) * (1 - (1 - r) / 2) = v ^ 2 := by
  nlinarith

theorem listBiasFromBlocks {ι : Type*} [Fintype ι]
    (x y z : ι → ℝ) (v b r : ℝ)
    (hv : 0 ≤ v) (h : v ≤ 2 * ∑ i, z i)
    (hz : ∀ i, z i ≤ x i * y i)
    (hx : ∑ i, x i ^ 2 = 1 - b) (hy : ∑ i, y i ^ 2 = b)
    (hr : r ^ 2 = 1 - v ^ 2) (hr0 : 0 ≤ r) :
    (1 - r) / 2 ≤ b ∧ b ≤ (1 + r) / 2 := by
  have hu : ∑ i, z i ≤ ∑ i, x i * y i := Finset.sum_le_sum fun i _ => hz i
  exact hitInterval v b r (toggleInequality x y v b hv (by linarith) hx hy) hr hr0

theorem nineAxes :
    Nat.choose 9 0 + Nat.choose 9 1 ≤ 15 ∧
    15 < Nat.choose 10 2 ∧ 15 + 1 = 2 ^ (9 / 2 : ℕ) := by
  decide

theorem gapFromPrivateList (a b v : ℝ)
    (hb : b ≤ a) (hl : a ≤ 1 / 4)
    (hv : v ^ 2 ≤ 4 * b * (1 - b)) : v ^ 2 ≤ 3 / 4 := by
  have hp : 0 ≤ (1 / 4 - b) * (3 / 4 - b) :=
    mul_nonneg (by linarith) (by linarith)
  nlinarith only [hp, hv]

end RotationMemory
end

/- ListLaw -/
section
namespace RotationMemory

theorem blockChoice (n k s : ℕ) :
    s * n.choose k + n.choose (k+1) ≤ (n+s).choose (k+1) := by
  induction s with
  | zero => simp
  | succ s ih =>
    have aux : n.choose k ≤ (n+s).choose k := by
      clear ih
      induction s with
      | zero => simp
      | succ a ha =>
        cases k with
        | zero => simp
        | succ b =>
          rw [← Nat.add_assoc, Nat.choose_succ_succ']
          omega
    rw [← Nat.add_assoc, Nat.choose_succ_succ', Nat.succ_mul]
    omega

theorem orbitCost (k n : ℕ) (lo : 2*k ≤ n) (hi : n ≤ 4*k) :
    2^(n/2) ≤ n.choose k := by
  induction k generalizing n with
  | zero =>
    have : n = 0 := by omega
    simp [this]
  | succ k ih =>
    by_cases h : n ≤ 4*k+2
    · have a := ih (n-2) (by omega) (by omega)
      have b := blockChoice (n-2) k 2
      rw [show n-2+2=n by omega] at b
      rw [show n/2=(n-2)/2+1 by omega, pow_succ]
      omega
    · by_cases hk : k=0
      · subst k
        rcases (show n = 3 ∨ n = 4 by omega) with rfl|rfl <;> decide
      have a := ih (n-4) (by omega) (by omega)
      have b := blockChoice (n-4) k 4
      rw [show n-4+4=n by omega] at b
      rw [show n/2=(n-4)/2+2 by omega, pow_add]
      omega

theorem middleCost (m : ℕ) (hm : 3 ≤ m) :
    2^m ≤ (2*m).choose m / 2 := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ m _ ih =>
    have a := blockChoice (2*m) m 2
    rw [show 2*(m+1)=2*m+2 by omega, pow_succ]
    omega

theorem strictList (n k D : ℕ) (h : D < 2^(n/2)) (small : 2*k ≤ n)
    (cost : n.choose k ≤ D) : 4*k < n := by
  by_contra! bad
  exact (Nat.not_le_of_gt h) ((orbitCost k n small bad).trans cost)

variable {ι : Type} [Fintype ι]

-- For each output i use the full square-root vector, including zero extensions.
-- The involution swaps hits and misses, so no enumeration of pairs is needed.
theorem toggleBound (t : ι ≃ ι) (rev : ∀ i, t (t i) = i)
    (s : ι → Bool) (flip : ∀ i, s (t i) = !(s i))
    (x : ι → ℝ) (unit : ∑ i, x i ^ 2 = 1)
    (v b : ℝ) (hv : 0 ≤ v) (gain : v ≤ ∑ i, x i * x (t i))
    (hit : ∑ i, (if s i then x i ^ 2 else 0) = b) :
    v^2 ≤ 4*b*(1-b) := by
  let a := fun i => if s i then x i else (0:ℝ)
  let c := fun i => if s i then x (t i) else (0:ℝ)
  have ha : ∑ i, a i ^ 2 = b := by
    rw [← hit]
    apply Finset.sum_congr rfl
    intro i _
    cases h : s i <;> simp [a,h]
  have hc : ∑ i, c i ^ 2 = 1-b := by
    rw [← Equiv.sum_comp t (fun i => c i ^ 2), ← unit, ← ha, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    cases h : s i <;> simp [c, a, flip, rev, h]
  apply toggleInequality c a v b hv _ hc ha
  apply gain.trans
  rw [two_mul]
  conv_rhs => rhs; rw [← Equiv.sum_comp t (fun i => c i * a i)]
  rw [← Finset.sum_add_distrib]
  apply le_of_eq
  apply Finset.sum_congr rfl
  intro i _
  cases h : s i <;> simp [a, c, flip, rev, h, mul_comm]

structure Table (n D : ℕ) (v : ℝ) (ι : Type) [Fintype ι] where
  size : ι → ℕ
  mem : Fin n → ι → Bool
  count : ∀ j, (∑ i, if mem i j then (1:ℝ) else 0) = size j
  toggle : Fin n → ι ≃ ι
  inv : ∀ i j, toggle i (toggle i j) = j
  flip : ∀ i j, mem i (toggle i j) = !(mem i j)
  weight : Fin n → ι → ℝ
  unit : ∀ i, ∑ j, weight i j ^ 2 = 1
  budget : ∀ i j, weight i j ≠ 0 → 2 * size j ≤ n ∧ n.choose (size j) ≤ D
  gain : ∀ i, v ≤ ∑ j, weight i j * weight i (toggle i j)

variable {n D : ℕ} {v : ℝ}
def Table.hit (p : Table n D v ι) (i : Fin n) :=
  ∑ j, if p.mem i j then p.weight i j ^ 2 else 0

theorem shortLists (p : Table n D v ι) (h : D < 2^(n/2)) (hv : 0 ≤ v)
    (i : Fin n) :
    (∀ j, p.weight i j ≠ 0 → 4 * p.size j < n) ∧
    v^2 ≤ 4 * p.hit i * (1-p.hit i) := by
  constructor
  · intro j pos
    exact strictList n _ D h (p.budget i j pos).1 (p.budget i j pos).2
  · exact toggleBound (p.toggle i) (p.inv i) (p.mem i) (p.flip i)
      (p.weight i) (p.unit i) v _ hv (p.gain i) rfl

theorem hiddenGap (p : Table n D v ι) (h : D < 2^(n/2)) (hv : 0 ≤ v)
    (hn : 0 < n) (hidden : ∀ i k j, p.weight i j ^ 2 = p.weight k j ^ 2) :
    v^2 < 3/4 := by
  let k : Fin n := ⟨0, hn⟩
  have total : (∑ i, p.hit i) = ∑ j, (p.size j : ℝ) * p.weight k j ^ 2 := by
    unfold Table.hit
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    rw [← p.count j, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [hidden i k j]
    split <;> simp
  have small : (∑ i, p.hit i) ≤ ((n:ℝ)-1)/4 := by
    rw [total]
    conv_rhs => rw [← mul_one (((n:ℝ)-1)/4), ← p.unit k, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    by_cases hj : p.weight k j = 0
    · simp [hj]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    have h1 : 4*p.size j + 1 ≤ n := (shortLists p h hv k).1 j hj
    have h2 : 4*(p.size j:ℝ) + 1 ≤ n := by exact_mod_cast h1
    linarith [p.unit k]
  by_contra! bad
  have avg : ∀ i, 1/4 ≤ p.hit i := by
    intro i
    by_contra! fail
    have z := mul_pos (show 0 < 1/4 - p.hit i by linarith)
      (show 0 < 3/4 - p.hit i by linarith)
    nlinarith [(shortLists p h hv i).2]
  have aux := privateAverage p.hit _ _ avg small
  rw [Fintype.card_fin] at aux
  linarith

theorem finalLevelDelay (err : ℕ → ℝ) (d r : ℝ)
    (start : d * err 0 ≤ 3*r)
    (step : ∀ k, d * err (k+1) ≤ d * err k + 3*r) (T : ℕ) :
    d * err T ≤ 3*((T:ℝ)+1)*r := by
  induction T with
  | zero => simpa using start
  | succ k ih =>
    push_cast
    linarith [step k]

end RotationMemory
end

/- Spectrum -/
section
namespace RotationMemory
variable {ι : Type} [Fintype ι] {n : ℕ}

/-- Directed adjacency decomposed into a sum of weighted involutions.
A missing edge has weight zero. -/
structure Graph (ι : Type) [Fintype ι] (n : ℕ) where
  t : Fin n → ι ≃ ι
  inv : ∀ i j, t i (t i j) = j
  a : Fin n → ι → ℝ
  pos : ∀ i j, 0 ≤ a i j
  sym : ∀ i j, a i (t i j) = a i j

variable (G : Graph ι n)
def Graph.score (x : ι → ℝ) (i : Fin n) :=
  ∑ j, G.a i j * x j * x (G.t i j)

def Graph.feasible (v : ℝ) :=
  ∃ x : ι → ℝ, (∀ j, 0 ≤ x j) ∧ ∑ j, x j ^ 2 = 1 ∧ ∀ i, v ≤ G.score x i

theorem oneEdge (a b x y : ℝ) (ha : 0 < a) (hb : 0 < b) :
    2*x*y ≤ x^2*b/a + y^2*a/b := by
  field_simp
  nlinarith only [sq_nonneg (b*x-a*y)]

theorem rayleigh (u x : ι → ℝ) (hu : ∀ j, 0 < u j)
    (r : ℝ) (upper : ∀ j, (∑ i, G.a i j * u (G.t i j)) ≤ r * u j) :
    ∑ i, G.score x i ≤ r * ∑ j, x j ^ 2 := by
  let f := fun i j => G.a i j * (x j ^ 2 * u (G.t i j) / u j)
  have h : ∀ i, G.score x i ≤ ∑ j, f i j := by
    intro i
    have hs : (∑ j, f i (G.t i j)) = ∑ j, f i j := Equiv.sum_comp (G.t i) (f i)
    have htwo : 2 * G.score x i ≤ (∑ j, f i j) + ∑ j, f i (G.t i j) := by
      unfold Graph.score
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro j _
      simp only [f, G.inv, G.sym]
      linarith only [mul_le_mul_of_nonneg_left
        (oneEdge _ _ (x j) (x (G.t i j)) (hu j) (hu (G.t i j))) (G.pos i j)]
    linarith
  apply (Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)).trans
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  calc
    _ = (∑ i, G.a i j * u (G.t i j)) * (x j ^ 2 / u j) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      unfold f
      ring
    _ ≤ r * u j * (x j ^ 2 / u j) :=
      mul_le_mul_of_nonneg_right (upper j) (div_nonneg (sq_nonneg _) (hu j).le)
    _ = _ := by have := hu j; field_simp

/-- A positive comparison vector and a normalized symmetric optimizer
suffice. They need not coincide on lower-radius components. -/
theorem privateOptimum (hn : 0 < n) (r : ℝ) (u w : ι → ℝ)
    (hu : ∀ j, 0 < u j)
    (upper : ∀ j, (∑ i, G.a i j * u (G.t i j)) ≤ r * u j)
    (hw : ∀ j, 0 ≤ w j) (unit : ∑ j, w j ^ 2 = 1)
    (eig : ∀ j, (∑ i, G.a i j * w (G.t i j)) = r * w j)
    (bal : ∀ i k, G.score w i = G.score w k) (v : ℝ) :
    G.feasible v ↔ v ≤ r / n := by
  have np : (0:ℝ) < n := by exact_mod_cast hn
  rw [le_div_iff₀ np, mul_comm v]
  constructor
  · rintro ⟨x, _, hx, h⟩
    have z := rayleigh G u x hu r upper
    rw [hx, mul_one] at z
    simpa using privateAverage (G.score x) _ _ h z
  · intro h
    refine ⟨w, hw, unit, fun i => ?_⟩
    have total : ∑ k, G.score w k = r := by
      unfold Graph.score
      rw [Finset.sum_comm]
      calc
        _ = ∑ j, (∑ k, G.a k j * w (G.t k j)) * w j := by
          apply Finset.sum_congr rfl
          intro j _
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro k _
          ring
        _ = _ := by
          simp_rw [eig, mul_assoc, ← sq, ← Finset.mul_sum, unit, mul_one]
    have ht : (n:ℝ) * G.score w i = r := by
      rw [← total]
      conv_rhs => arg 2; ext k; rw [bal k i]
      simp
    exact le_of_mul_le_mul_left (h.trans ht.ge) np

end RotationMemory
end

/- Entropy -/
section
namespace RotationMemory
open Finset Real
variable {ι : Type} [Fintype ι] {n : ℕ}

theorem budgetLog (p q a b r : ℝ) (hp : 0 ≤ p) (hq : 0 < q)
    (ha : 0 < a) (hb : 0 < b) (hr : 0 < r) :
    p * (log q - log p) ≤
    p * (log r + log a - log b) + (q * b / (r*a) - p) := by
  rcases hp.eq_or_lt with h|h
  · simp [← h]
    positivity
  let z := q*b/(r*a)
  have hz : 0 < z := by unfold z; positivity
  have hl := mul_le_mul_of_nonneg_right (log_le_sub_one_of_pos (div_pos hz h)) hp
  rw [log_div hz.ne' h.ne', sub_mul, sub_mul, div_mul_cancel₀ _ h.ne', one_mul] at hl
  unfold z at hl
  rw [log_div (by positivity) (by positivity), log_mul hq.ne' hb.ne',
      log_mul hr.ne' ha.ne'] at hl
  linarith

variable (G : Graph ι n)
noncomputable def cond (p : Fin n → ι → ℝ) (q : ι → ℝ) :=
  ∑ j, ∑ i, p i j * (log (q j) - log (p i j))

structure Walk (p : Fin n → ι → ℝ) (q : ι → ℝ) : Prop where
  pos : ∀ i j, 0 ≤ p i j
  mass : ∑ j, q j = 1
  marg : ∀ j, ∑ i, p i j = q j
  symm : ∀ i j, p i (G.t i j) = p i j
  support : ∀ i j, p i j ≠ 0 → G.a i j = 1

theorem cancelLogs (p : Fin n → ι → ℝ) (q : ι → ℝ) (walk : Walk G p q)
    (f : ι → ℝ) (c : ℝ) :
    (∑ j, ∑ i, p i j * (c + f j - f (G.t i j))) = c := by
  have flip : (∑ j, ∑ i, p i j * f (G.t i j)) = ∑ j, ∑ i, p i j * f j := by
    rw [sum_comm, sum_comm (s := univ) (t := univ) (f := fun j i => p i j * f j)]
    apply sum_congr rfl
    intro i _
    conv_rhs => rw [← Equiv.sum_comp (G.t i) (fun j => p i j * f j)]
    simp_rw [walk.symm]
  simp_rw [mul_sub,mul_add,sum_sub_distrib,sum_add_distrib]
  rw [flip,add_sub_cancel_right]
  simp_rw [← sum_mul, walk.marg, walk.mass, one_mul]

theorem entropyBound (p : Fin n → ι → ℝ) (q : ι → ℝ) (walk : Walk G p q)
    (r : ℝ) (u : ι → ℝ) (hr : 0 < r) (hu : ∀ j, 0 < u j)
    (upper : ∀ j, (∑ i, G.a i j * u (G.t i j)) ≤ r * u j) :
    cond p q ≤ log r := by
  let L := fun j i => p i j * (log r + log (u j) - log (u (G.t i j)))
  have hq (j : ι) : 0 ≤ q j :=
    (sum_nonneg fun i _ => walk.pos i j).trans_eq (walk.marg j)
  rw [← cancelLogs G p q walk (fun j => log (u j)) (log r)]
  apply sum_le_sum
  intro j _
  let z := fun i => q j / (r*u j) * (G.a i j * u (G.t i j))
  have hz : ∑ i, z i ≤ q j := by
    unfold z
    rw [← mul_sum]
    have ha := hu j
    apply (mul_le_mul_of_nonneg_left (upper j) (div_nonneg (hq j) (by positivity))).trans
    rw [div_mul_cancel₀ _ (by positivity)]
  have b (i : Fin n) : p i j * (log (q j) - log (p i j)) ≤ L j i + (z i - p i j) := by
    by_cases hp : p i j = 0
    · have nn : 0 ≤ z i := mul_nonneg (div_nonneg (hq _) (mul_pos hr (hu _)).le)
        (mul_nonneg (G.pos _ _) (hu _).le)
      simpa [hp,L] using nn
    have pos : 0 < q j := (lt_of_le_of_ne (walk.pos i j) (Ne.symm hp)).trans_le
      ((single_le_sum (f:=fun k => p k j) (fun k _ => walk.pos k j) (mem_univ i)).trans_eq
      (walk.marg j))
    have e : z i = q j*u (G.t i j)/(r*u j) := by
      unfold z
      rw [walk.support i j hp, one_mul, div_mul_eq_mul_div]
    rw [e]
    exact budgetLog _ _ _ _ _ (walk.pos _ _) pos (hu _) (hu _) hr
  apply (sum_le_sum (s:=univ) fun i _ => b i).trans
  rw [sum_add_distrib, sum_sub_distrib, walk.marg]
  exact add_le_of_nonpos_right (sub_nonpos.mpr hz)


/-- A nonnegative eigenvector supplies the maximizing edge distribution,
including graphs with isolated vertices and zero-weight components. -/
theorem entropyAchieved (r : ℝ) (w : ι → ℝ) (hr : 0 < r)
    (hw : ∀ j, 0 ≤ w j) (unit : ∑ j, w j ^ 2 = 1)
    (binary : ∀ i j, G.a i j = 0 ∨ G.a i j = 1)
    (eig : ∀ j, (∑ i, G.a i j * w (G.t i j)) = r * w j)
    (bal : ∀ i k, G.score w i = G.score w k) :
    ∃ p q, Walk G p q ∧ cond p q = log r ∧ ∀ i k, ∑ j, p i j = ∑ j, p k j := by
  let p := fun i j => G.a i j * w j * w (G.t i j) / r
  let q := fun j => w j ^ 2
  have sup (i j) (hp : p i j ≠ 0) : G.a i j = 1 := by
    rcases binary i j with h|h
    · exact (hp (by simp [p,h])).elim
    · exact h
  have h : Walk G p q := by
    refine ⟨fun i j => div_nonneg (mul_nonneg (mul_nonneg (G.pos _ _) (hw _)) (hw _)) hr.le,
      unit,?_,?_,sup⟩
    · intro j
      calc
        _ = (∑ i, G.a i j * w (G.t i j)) * w j / r := by
          rw [sum_mul,div_eq_mul_inv,sum_mul]
          apply sum_congr rfl
          intro i _
          unfold p
          ring
        _ = _ := by rw [eig]; unfold q; field_simp
    · intro i j
      unfold p
      rw [G.inv,G.sym]
      ring
  refine ⟨p,q,h,?_,?_⟩
  · rw [← cancelLogs G p q h (fun j => log (w j)) (log r)]
    apply sum_congr rfl
    intro j _
    apply sum_congr rfl
    intro i _
    by_cases z : p i j = 0
    · simp [z]
    have hj : w j ≠ 0 := fun e => z (by simp [p,e])
    have hk : w (G.t i j) ≠ 0 := fun e => z (by simp [p,e])
    have f : p i j = w j * w (G.t i j) / r := by simp [p,sup _ _ z]
    rw [show q j = w j*w j from pow_two _, f, log_mul hj hj, log_div (mul_ne_zero hj hk) hr.ne',
        log_mul hj hk]
    ring
  · intro i k
    unfold p
    simp only [div_eq_mul_inv, ← sum_mul]
    exact congrArg (fun z => z * r⁻¹) (bal i k)

end RotationMemory
end

/- Dual -/
section
namespace RotationMemory
open Finset Real
variable {ι : Type} [Fintype ι] {n : ℕ}

noncomputable def bits (p : Fin n → ι → ℝ) (q : ι → ℝ) :=
  (log (n:ℝ) - cond p q) / log 2

/-- Exact graph duality, in bits. Equal label totals with total mass one
encode the uniform prior. Zeros in the top eigenvector are permitted. -/
theorem duality (G : Graph ι n) (hn : 0 < n) (r : ℝ) (hr : 0 < r) (u w : ι → ℝ)
    (hu : ∀ j, 0 < u j)
    (upper : ∀ j, (∑ i, G.a i j * u (G.t i j)) ≤ r * u j)
    (hw : ∀ j, 0 ≤ w j) (unit : ∑ j, w j ^ 2 = 1)
    (binary : ∀ i j, G.a i j = 0 ∨ G.a i j = 1)
    (eig : ∀ j, (∑ i, G.a i j * w (G.t i j)) = r * w j)
    (bal : ∀ i k, G.score w i = G.score w k) :
    IsGreatest {v | G.feasible v} (r/n) ∧
    IsLeast {b | ∃ p q, Walk G p q ∧ (∀ i k, ∑ j, p i j = ∑ j, p k j) ∧ b = bits p q}
      (log ((n:ℝ)/r) / log 2) := by
  have opt := privateOptimum G hn r u w hu upper hw unit eig bal
  refine ⟨⟨(opt _).mpr le_rfl,fun v hv => (opt v).mp hv⟩,?_,?_⟩
  · obtain ⟨p,q,h,c,b⟩ := entropyAchieved G r w hr hw unit binary eig bal
    refine ⟨p,q,h,b,?_⟩
    unfold bits
    rw [c,log_div (by positivity) hr.ne']
  · rintro _ ⟨p,q,h,_,rfl⟩
    unfold bits
    rw [log_div (by positivity) hr.ne']
    exact div_le_div_of_nonneg_right (sub_le_sub_left (entropyBound G p q h r u hr hu upper) _)
      (log_nonneg (by norm_num))
end RotationMemory
end

/- Exact -/
section
namespace RotationMemory
open Finset Real
variable {ι : Type} [Fintype ι] {n : ℕ}
variable (G : Graph ι n)

def ExactTable (p : Fin n → ι → ℝ) (q : ι → ℝ) : Prop :=
  (∀ i j, 0 ≤ p i j) ∧ (∑ j, q j = 1) ∧ (∀ j, ∑ i, p i j = q j) ∧
  ∀ i, ∑ j, p i j ≤ G.score (fun j => Real.sqrt (p i j)) i

theorem exactIffWalk (binary : ∀ i j, G.a i j = 0 ∨ G.a i j = 1)
    (p : Fin n → ι → ℝ) (q : ι → ℝ) : ExactTable G p q ↔ Walk G p q := by
  constructor
  · rintro ⟨pos,tot,marg,gain⟩
    have both (i : Fin n) (j : ι) :
        p i (G.t i j) = p i j ∧ (p i j ≠ 0 → G.a i j = 1) := by
      let d := fun k => p i k + p i (G.t i k) -
        2 * (G.a i k * Real.sqrt (p i k) * Real.sqrt (p i (G.t i k)))
      have nn (k : ι) : 0 ≤ d k := by
        unfold d
        rcases binary i k with e|e
        · simp only [e,zero_mul,mul_zero,sub_zero]
          exact add_nonneg (pos _ _) (pos _ _)
        rw [e,one_mul]
        nlinarith only [sq_nonneg (Real.sqrt (p i k) - Real.sqrt (p i (G.t i k))),
          Real.sq_sqrt (pos i k),Real.sq_sqrt (pos i (G.t i k))]
      have z : ∑ k, d k ≤ 0 := by
        unfold d
        rw [sum_sub_distrib,sum_add_distrib,Equiv.sum_comp (G.t i) (p i),← mul_sum]
        have g := gain i
        unfold Graph.score at g
        linarith
      have a := (single_le_sum (f:=d) (fun k _ => nn k) (mem_univ j)).trans z
      unfold d at a
      rcases binary i j with e|e
      · simp only [e,zero_mul,mul_zero,sub_zero] at a
        have h : p i j = 0 := by linarith [pos i j,pos i (G.t i j)]
        exact ⟨by linarith [pos i (G.t i j)],fun ne => (ne h).elim⟩
      rw [e,one_mul] at a
      have eq : Real.sqrt (p i j) = Real.sqrt (p i (G.t i j)) := by
        nlinarith only [a,Real.sq_sqrt (pos i j),Real.sq_sqrt (pos i (G.t i j)),
          sq_nonneg (Real.sqrt (p i j) - Real.sqrt (p i (G.t i j)))]
      exact ⟨by rw [← Real.sq_sqrt (pos i j),eq,Real.sq_sqrt (pos _ _)],fun _ => e⟩
    exact ⟨pos,tot,marg,fun i j => (both i j).1,fun i j => (both i j).2⟩
  intro h
  refine ⟨h.pos,h.mass,h.marg,fun i => ?_⟩
  unfold Graph.score
  apply sum_le_sum
  intro j _
  dsimp only
  rw [h.symm]
  by_cases z : p i j = 0
  · simp [z]
  rw [h.support i j z,one_mul,← sq,Real.sq_sqrt (h.pos _ _)]

theorem tableDuality (hn : 0 < n) (r : ℝ) (hr : 0 < r) (u w : ι → ℝ)
    (hu : ∀ j, 0 < u j)
    (upper : ∀ j, (∑ i, G.a i j * u (G.t i j)) ≤ r * u j)
    (hw : ∀ j, 0 ≤ w j) (unit : ∑ j, w j ^ 2 = 1)
    (binary : ∀ i j, G.a i j = 0 ∨ G.a i j = 1)
    (eig : ∀ j, (∑ i, G.a i j * w (G.t i j)) = r * w j)
    (bal : ∀ i k, G.score w i = G.score w k) :
    IsGreatest {v | G.feasible v} (r/n) ∧
    IsLeast {b | ∃ p q, ExactTable G p q ∧ (∀ i k, ∑ j, p i j = ∑ j, p k j) ∧ b = bits p q}
      (log ((n:ℝ)/r) / log 2) := by
  simp_rw [exactIffWalk G binary]
  exact duality G hn r hr u w hu upper hw unit binary eig bal
end RotationMemory
end

/- Blocks -/
section
noncomputable section
namespace RotationMemory
open Finset
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Use two purifications and their real inner product. The detector acts
on the system tensor the identity and is a contraction on this real space. -/
theorem blockEstimate (B : E → E) (hc : ∀ x, ‖B x‖ ≤ ‖x‖)
    (a b c d : E) (u w : ℝ) (hu : 0 ≤ u) (hw : 0 ≤ w)
    (ha : ‖a‖^2 + ‖b‖^2 = 2*u^2) (hb : ‖c‖^2 + ‖d‖^2 = 2*w^2) :
    inner ℝ a (B c) - inner ℝ b (B d) ≤ 2*u*w := by
  have c1 := (abs_le.mp (abs_real_inner_le_norm a (B c))).2
  have c2 := (abs_le.mp (abs_real_inner_le_norm b (B d))).1
  have bd : (‖a‖*‖c‖+‖b‖*‖d‖)^2 ≤ (2*u*w)^2 := by
    have p : (‖a‖^2+‖b‖^2)*(‖c‖^2+‖d‖^2) = (2*u*w)^2 := by rw [ha,hb]; ring
    nlinarith only [p,sq_nonneg (‖a‖*‖d‖ - ‖b‖*‖c‖)]
  have bnd := le_of_sq_le_sq bd (by positivity)
  linarith only [c1,c2,bnd, mul_le_mul_of_nonneg_left (hc c) (norm_nonneg a),
    mul_le_mul_of_nonneg_left (hc d) (norm_nonneg b)]

variable {n D : ℕ} {ι : Type} [Fintype ι] {v : ℝ}

structure Blocks (n D : ℕ) (ι E : Type) [Fintype ι] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] where
  size : ι → ℕ
  mem : Fin n → ι → Bool
  count : ∀ j, (∑ i, if mem i j then (1:ℝ) else 0) = size j
  toggle : Fin n → ι ≃ ι
  inv : ∀ i j, toggle i (toggle i j) = j
  flip : ∀ i j, mem i (toggle i j) = !(mem i j)
  plus : Fin n → ι → E
  minus : Fin n → ι → E
  readout : Fin n → E → E
  contract : ∀ i x, ‖readout i x‖ ≤ ‖x‖
  prob : Fin n → ι → ℝ
  law : ∀ i j, ‖plus i j‖^2 + ‖minus i j‖^2 = 2*prob i j
  total : ∀ i, ∑ j, prob i j = 1
  cost : ∀ i j, prob i j ≠ 0 → 2 * size j ≤ n ∧ n.choose (size j) ≤ D
  off : ∀ i j k, k ≠ toggle i j →
    inner ℝ (plus i j) (readout i (plus i k)) = inner ℝ (minus i j) (readout i (minus i k))

variable (b : Blocks n D ι E)

def Blocks.mean (i : Fin n) (f : Fin n → ι → E) :=
  ∑ j, ∑ k, inner ℝ (f i j) (b.readout i (f i k))

theorem positiveMass (i : Fin n) (j : ι) : 0 ≤ b.prob i j := by
  nlinarith only [b.law i j,sq_nonneg ‖b.plus i j‖,sq_nonneg ‖b.minus i j‖]

theorem gainFromBlocks (i : Fin n)
    (response : 2*v ≤ b.mean i b.plus - b.mean i b.minus) :
    v ≤ ∑ j, Real.sqrt (b.prob i j) * Real.sqrt (b.prob i (b.toggle i j)) := by
  classical
  unfold Blocks.mean at response
  rw [← sum_sub_distrib] at response
  apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ)<2)
  rw [mul_sum]
  apply response.trans
  apply sum_le_sum
  intro j _
  rw [← sum_sub_distrib, sum_eq_single (b.toggle i j), ← mul_assoc]
  · apply blockEstimate _ (b.contract i) _ _ _ _ _ _ (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    · rw [Real.sq_sqrt (positiveMass b _ _), b.law]
    · rw [Real.sq_sqrt (positiveMass b _ _), b.law]
  · intro k _ h
    exact sub_eq_zero.mpr (b.off i j k h)
  · simp

def Blocks.toTable (h : ∀ i, 2*v ≤ b.mean i b.plus - b.mean i b.minus) : Table n D v ι where
  size := b.size
  mem := b.mem
  count := b.count
  toggle := b.toggle
  inv := b.inv
  flip := b.flip
  weight i j := Real.sqrt (b.prob i j)
  unit i := by simp_rw [fun j => Real.sq_sqrt (positiveMass b i j),b.total]
  budget i j hn := b.cost i j (fun e => hn (by simp [e]))
  gain i := gainFromBlocks b i (h i)

theorem measuredLists (h : ∀ i, 2*v ≤ b.mean i b.plus - b.mean i b.minus)
    (budget : D < 2^(n/2)) (hv : 0 ≤ v) (i : Fin n) :
    (∀ j, b.prob i j ≠ 0 → 4*b.size j < n) ∧
    let hit := ∑ j, if b.mem i j then b.prob i j else 0
    v^2 ≤ 4*hit*(1-hit) := by
  have a := shortLists (b.toTable h) budget hv i
  constructor
  · intro j hj
    exact strictList n _ D budget (b.cost i j hj).1 (b.cost i j hj).2
  · simpa only [Table.hit,Blocks.toTable,fun j => Real.sq_sqrt (positiveMass b i j)] using a.2

end RotationMemory
end 
end

/- Corner -/
section
namespace Rotation
variable {A : Type} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
variable [PartialOrder A] [IsOrderedAddMonoid A]
open Module

/-- Matrix order has no nonzero direction along which both rays are upper bounded. -/
def RayOrder (A : Type) [Ring A] [Algebra ℂ A] [PartialOrder A] : Prop :=
  ∀ z b : A, (∀ t : ℝ, (t : ℂ) • z ≤ b) → z = 0

/-- Schwarz equality after projecting a second time annihilates mixed defects. -/
theorem mixed (arch : RayOrder A) (P : End ℂ A)
    (mono : Monotone P) (idp : ∀ x, P (P x) = P x)
    (schwarz : ∀ x, star (P x) * P x ≤ P (star x * x))
    (x y : A) (fx : P x = x) (ky : P y = 0) :
    P (star x*y + star y*x) = 0 := by
  apply arch _ (P (star y*y))
  intro t
  have h := mono (schwarz ((-(t:ℂ)) • x + y))
  rw [idp, map_add, map_smul, fx, ky, add_zero] at h
  rw [star_add, add_mul, mul_add, mul_add, star_smul, star_neg, Complex.star_def,
      Complex.conj_ofReal, smul_mul_assoc, mul_smul_comm, mul_smul_comm,
      map_add,map_add,map_add,map_smul,map_smul,map_smul,smul_mul_assoc,map_smul] at h
  simp only [neg_smul,smul_neg,neg_neg] at h
  rw [map_add,smul_add]
  apply sub_nonpos.mp
  have ht := sub_nonpos.mpr h
  exact le_trans (le_of_eq (by abel)) ht

theorem vanish (arch : RayOrder A) (P : End ℂ A)
    (mono : Monotone P) (idp : ∀ x, P (P x) = P x)
    (schwarz : ∀ x, star (P x) * P x ≤ P (star x * x))
    (x y : A) (fx : P x = x) (ky : P y = 0) :
    P (star x*y) = 0 ∧ P (star y*x) = 0 := by
  have a := mixed arch P mono idp schwarz x y fx ky
  have b := mixed arch P mono idp schwarz x (Complex.I • y) fx (by simp [ky])
  rw [map_add] at a
  rw [star_smul,Complex.star_def,Complex.conj_I,smul_mul_assoc,mul_smul_comm,
    map_add,map_smul,map_smul,neg_smul,← sub_eq_add_neg,← smul_sub] at b
  have eq := sub_eq_zero.mp ((smul_eq_zero.mp b).resolve_left Complex.I_ne_zero)
  rw [eq, ← two_smul ℂ] at a
  have z := (smul_eq_zero.mp a).resolve_left (by norm_num)
  exact ⟨eq.trans z,z⟩

theorem cornerAssociative (arch : RayOrder A) (P : End ℂ A)
    (mono : Monotone P) (idp : ∀ x, P (P x) = P x) (adj : ∀ x, P (star x) = star (P x))
    (schwarz : ∀ x, star (P x) * P x ≤ P (star x * x))
    (x y z : A) (fx : P x = x) (fz : P z = z) :
    P (P (x*y) * z) = P (x * P (y*z)) := by
  have a := (vanish arch P mono idp schwarz z (star (P (x*y) - x*y)) fz
    (by rw [adj,map_sub,idp,sub_self,star_zero])).2
  have b := (vanish arch P mono idp schwarz (star x) (P (y*z) - y*z)
    (by rw [adj,fx]) (by rw [map_sub,idp,sub_self])).1
  rw [star_star,sub_mul,map_sub,sub_eq_zero,mul_assoc] at a
  rw [star_star,mul_sub,map_sub,sub_eq_zero] at b
  exact a.trans b.symm

omit [StarModule ℂ A] [IsOrderedAddMonoid A] in
theorem squareAction (P F G : End ℂ A) (pm : Monotone P) (fm : Monotone F)
    (pf : ∀ x, P (F x) = F x) (fg : ∀ x, F (G x) = P x) (gf : ∀ x, G (F x) = P x)
    (fs : ∀ x, star (F x) * F x ≤ F (star x * x))
    (gs : ∀ x, star (G x) * G x ≤ G (star x * x))
    (x : A) (hx : P x = x) : P (star (F x)*F x) = F (star x*x) := by
  have u := pm (fs x)
  rw [pf] at u
  have w := fm (gs (F x))
  rw [gf,hx,fg] at w
  exact le_antisymm u w

omit [PartialOrder A] in
theorem actionProduct (P F : End ℂ A)
    (pa : ∀ x, P (star x) = star (P x)) (fa : ∀ x, F (star x) = star (F x))
    (sq : ∀ x, P x = x → P (star (F x) * F x) = F (star x * x))
    (x y : A) (hx : P x = x) (hy : P y = y) : P (F x * F y) = F (x*y) := by
  have mix (z : A) (hz : P z = z) :
      P (F x * F z) + P (star (F z) * star (F x)) =
      F (x*z) + F (star z*star x) := by
    have h := sq (star x + z) (by rw [map_add,pa,hx,hz])
    have h1 := sq (star x) (by rw [pa,hx])
    rw [fa,star_star,star_star] at h1
    simp only [map_add,fa,star_add,star_star,add_mul,mul_add,h1,sq z hz] at h
    simp only [add_assoc, add_right_inj] at h
    rw [add_comm, add_comm (F (x*z))]
    simpa only [← add_assoc, add_left_inj] using h
  have s := mix y hy
  have t := mix (Complex.I • y) (by rw [map_smul,hy])
  simp only [map_smul,star_smul,Complex.star_def,Complex.conj_I,smul_mul_assoc,
    mul_smul_comm,neg_smul,neg_mul,map_neg,← sub_eq_add_neg,← smul_sub] at t
  have u : P (F x * F y) - P (star (F y) * star (F x)) = F (x*y) - F (star y*star x) := (smul_right_injective A Complex.I_ne_zero) t
  have e : (2:ℂ) • P (F x * F y) = (2:ℂ) • F (x*y) := by
    rw [two_smul,two_smul]
    calc
      _ = (P (F x * F y) + P (star (F y) * star (F x))) + (P (F x * F y) - P (star (F y) * star (F x))) := by abel
      _ = _ := by rw [s,u]; abel
  exact smul_right_injective A (by norm_num : (2:ℂ) ≠ 0) e
end Rotation
end

/- MatrixCorner -/
section
namespace Rotation
open scoped MatrixOrder ComplexOrder Matrix.Norms.Operator
open Filter Topology Module
variable {n : Type} [Fintype n] [DecidableEq n]

theorem matrixRay : RayOrder (Matrix n n ℂ) := by
  intro z b h
  have lim : Tendsto (fun t : ℝ => t⁻¹ • b) atTop (𝓝 (0 : Matrix n n ℂ)) := by
    simpa using (tendsto_inv_atTop_zero (𝕜:=ℝ)).smul (tendsto_const_nhds (x:=b))
  have aux (x : Matrix n n ℂ) (h1 : ∀ t : ℝ, (t:ℂ) • x ≤ b) : x ≤ 0 := by
    apply ge_of_tendsto lim
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    have s := h1 t
    rw [Complex.coe_smul] at s
    simpa [inv_smul_smul₀ ht.ne'] using smul_le_smul_of_nonneg_left s (inv_pos.mpr ht).le
  exact le_antisymm (aux z h) (neg_nonpos.mp (aux (-z) (fun t => by simpa using h (-t))))

/-- The observable range has associative compressed product and the
rotation maps preserve it. No assumption of a faithful invariant state. -/
theorem observableAction {G : Type} [Group G] (F : G → End ℂ (Matrix n n ℂ))
    (mul : ∀ g h, ∀ x, F g (F h x) = F (g*h) x)
    (mono : ∀ g, Monotone (F g))
    (adj : ∀ g x, F g (star x) = star (F g x))
    (schwarz : ∀ g x, star (F g x) * F g x ≤ F g (star x * x)) :
    (∀ x y z, F 1 x = x → F 1 z = z →
      F 1 (F 1 (x*y)*z) = F 1 (x*F 1 (y*z))) ∧
    ∀ g x y, F 1 x = x → F 1 y = y → F 1 (F g x * F g y) = F g (F 1 (x*y)) := by
  refine ⟨cornerAssociative matrixRay (F 1) (mono _) (by simp [mul]) (adj _) (schwarz _),?_⟩
  intro g x y hx hy
  have hs := squareAction (F 1) (F g) (F g⁻¹) (mono _) (mono _) (by simp [mul])
    (by simp [mul]) (by simp [mul]) (schwarz _) (schwarz _)
  rw [mul g 1,mul_one]
  exact actionProduct _ _ (adj _) (adj _) hs x y hx hy
end Rotation
end

/- Merge -/
section
namespace RotationMemory
open Finset
open scoped MatrixOrder ComplexOrder
variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq β]
noncomputable def groupMass {R : Type} [AddCommMonoid R] (f : α → β) (p : α → R) (b : β) :=
  ∑ a, if f a = b then p a else 0

theorem groupTotal {R : Type} [AddCommMonoid R] (f : α → β) (p : α → R) :
    ∑ b, groupMass f p b = ∑ a, p a := by
  unfold groupMass
  rw [sum_comm]
  simp

theorem groupAffinity (f : α → β) (p : α → ℝ) (hp : ∀ a, 0 ≤ p a)
    (t : α ≃ α) (u : β → β) (s : α → Prop) [DecidablePred s]
    (good : ∀ a, s a → f (t a) = u (f a)) :
    (∑ a, if s a then Real.sqrt (p a) * Real.sqrt (p (t a)) else 0) ≤
      ∑ b, Real.sqrt (groupMass f p b) * Real.sqrt (groupMass f p (u b)) := by
  rw [← groupTotal f]
  apply sum_le_sum
  intro b _
  let x := fun a => if f a = b then Real.sqrt (p a) else 0
  let y := fun a => if f (t a) = u b then Real.sqrt (p (t a)) else 0
  have xx : ∑ a, x a ^ 2 = groupMass f p b := by
    simp [x,ite_pow,Real.sq_sqrt (hp _),groupMass]
  have yy : ∑ a, y a ^ 2 = groupMass f p (u b) := by
    unfold groupMass
    rw [← Equiv.sum_comp t (fun a => if f a = u b then p a else 0)]
    simp [y,ite_pow,Real.sq_sqrt (hp _)]
  calc
    _ ≤ ∑ a, x a*y a := by
      apply sum_le_sum
      intro a _
      by_cases h : f a = b
      · by_cases ha : s a
        · simp [x,y,ha,good a ha,h]
        · simp only [x,y,h,ite_true,ha,ite_false]
          split <;> positivity
      · simp [x,h]
    _ ≤ _ := by
      rw [← xx,← yy,← Real.sqrt_mul (by positivity)]
      exact Real.le_sqrt_of_sq_le (sum_mul_sq_le_sq_mul_sq _ x y)

variable {d e : Type} [Fintype d] [DecidableEq d] [Fintype e] [DecidableEq e]
abbrev Obs (d : Type) := Matrix d d ℂ

omit [Fintype d] [Fintype e] in
theorem assemblePOVM {I : Type} (f : α → β) (P : α → Obs d)
    (pos : ∀ a, 0 ≤ P a) (res : ∑ a, P a = 1)
    (pull : Obs d →ₗ[ℝ] Obs e) (unital : pull 1 = 1) (mono : Monotone pull)
    (ρ : I → Obs e →ₗ[ℝ] ℝ) (positive : ∀ i x, 0 ≤ x → 0 ≤ ρ i x)
    (unit : ∀ i, ρ i 1 = 1)
    (t : I → α ≃ α) (u : I → β → β) (s : I → α → Prop) [∀ i, DecidablePred (s i)]
    (good : ∀ i a, s i a → f (t i a) = u i (f a)) :
    ∃ M : β → Obs e, (∀ b, 0 ≤ M b) ∧ ∑ b, M b = 1 ∧
      ∀ i, (∑ b, ρ i (M b)) = 1 ∧
      (∀ b, ρ i (M b) = groupMass f (fun a => ρ i (pull (P a))) b) ∧
      (∑ a, if s i a then Real.sqrt (ρ i (pull (P a))) *
        Real.sqrt (ρ i (pull (P (t i a)))) else 0) ≤
        ∑ b, Real.sqrt (ρ i (M b)) * Real.sqrt (ρ i (M (u i b))) := by
  let M := groupMass f (fun a => pull (P a))
  have ps (a : α) : 0 ≤ pull (P a) := by simpa using mono (pos a)
  have total : ∑ b, M b = 1 := by unfold M; rw [groupTotal,← map_sum,res,unital]
  refine ⟨M,?_,total,?_⟩
  · intro b
    apply sum_nonneg
    intro a _
    split
    · exact ps _
    · exact le_rfl
  intro i
  have law (b : β) : ρ i (M b) = groupMass f (fun a => ρ i (pull (P a))) b := by
    simp [M,groupMass,map_sum,apply_ite (ρ i)]
  refine ⟨by rw [← map_sum,total,unit],law,?_⟩
  simp_rw [law]
  exact groupAffinity f _ (fun a => positive i _ (ps a)) (t i) (u i) (s i) (good i)
end RotationMemory
end

/- Pool -/
section
namespace RotationMemory
open Real Finset
variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq β]

noncomputable def klTerm (p q : ℝ) := p * (log p - log q)

theorem logSumBound (p q : α → ℝ) (hp : ∀ a, 0 ≤ p a) (hq : ∀ a, 0 ≤ q a)
    (ac : ∀ a, q a = 0 → p a = 0) :
    klTerm (∑ a, p a) (∑ a, q a) ≤ ∑ a, klTerm (p a) (q a) := by
  by_cases z : ∀ a, p a = 0
  · simp [klTerm,z]
  push Not at z
  obtain ⟨a,ha⟩ := z
  let P := ∑ a, p a
  let Q := ∑ a, q a
  have pp : 0 < P := (lt_of_le_of_ne (hp a) (Ne.symm ha)).trans_le
    (single_le_sum (fun i _ => hp i) (mem_univ a))
  have qq : 0 < Q := (lt_of_le_of_ne (hq a) (Ne.symm (mt (ac a) ha))).trans_le
    (single_le_sum (fun i _ => hq i) (mem_univ a))
  have pt (i : α) : p i * (log P - log Q) + (p i - q i / (Q/P)) ≤ klTerm (p i) (q i) := by
    rcases (hq i).eq_or_lt with h|h
    · simp [klTerm,ac i h.symm,← h]
    have b := budgetLog _ _ 1 1 (Q/P) (hp i) h zero_lt_one zero_lt_one (div_pos qq pp)
    rw [log_one,add_zero,sub_zero,mul_one,mul_one,log_div qq.ne' pp.ne'] at b
    unfold klTerm
    linarith
  refine le_trans ?_ (sum_le_sum fun i _ => pt i)
  rw [sum_add_distrib,sum_sub_distrib,← sum_mul,← sum_div]
  change klTerm P Q ≤ P * (log P - log Q) + (P - Q / (Q/P))
  rw [div_div_eq_mul_div,mul_div_cancel_left₀ _ qq.ne',sub_self,add_zero]
  exact le_rfl

theorem poolInfo (f : α → β) (p q : α → ℝ) (hp : ∀ a, 0 ≤ p a) (hq : ∀ a, 0 ≤ q a)
    (ac : ∀ a, q a = 0 → p a = 0) :
    ∑ b, klTerm (groupMass f p b) (groupMass f q b) ≤ ∑ a, klTerm (p a) (q a) := by
  rw [← groupTotal f (fun a => klTerm (p a) (q a))]
  apply sum_le_sum
  intro b _
  have h := logSumBound (fun a => if f a = b then p a else 0)
    (fun a => if f a = b then q a else 0)
    (fun a => by split; exact hp a; exact le_rfl)
    (fun a => by split; exact hq a; exact le_rfl)
    (fun a => by split; exact ac a; exact id)
  apply h.trans
  apply sum_le_sum
  intro a _
  split <;> simp [klTerm]

theorem poolTable (f : α → β) (p q : α → ℝ) (hp : ∀ a, 0 ≤ p a) (hq : ∀ a, 0 ≤ q a)
    (ac : ∀ a, q a = 0 → p a = 0) (t : α ≃ α) (u : β → β)
    (good : ∀ a, f (t a) = u (f a)) :
    (∑ b, klTerm (groupMass f p b) (groupMass f q b) ≤ ∑ a, klTerm (p a) (q a)) ∧
    (∑ a, √(p a) * √(p (t a))) ≤ ∑ b, √(groupMass f p b) * √(groupMass f p (u b)) := by
  refine ⟨poolInfo f p q hp hq ac,?_⟩
  simpa using groupAffinity f p hp t u (fun _ => True) (fun a _ => good a)

theorem unpoolTable (f : α → β) (p q : β → ℝ)
    (ac : ∀ b, q b = 0 → p b = 0) (t : α ≃ α) (u : β → β)
    (good : ∀ a, f (t a) = u (f a))
    (h : α → ℝ) (nonneg : ∀ a, 0 ≤ h a) (same : ∀ a, h (t a) = h a)
    (unit : ∀ b, groupMass f h b = 1) :
    let x := fun a => h a * p (f a)
    let y := fun a => h a * q (f a)
    groupMass f x = p ∧ groupMass f y = q ∧
    (∑ a, klTerm (x a) (y a)) = ∑ b, klTerm (p b) (q b) ∧
    (∑ a, √(x a) * √(x (t a))) = ∑ b, √(p b) * √(p (u b)) := by
  have flat (w : β → ℝ) : groupMass f (fun a => h a * w (f a)) = w := by
    funext b
    calc
      _ = groupMass f h b * w b := by
        unfold groupMass
        rw [sum_mul]
        apply sum_congr rfl
        intro a _
        split
        · rename_i e; simp only [e]
        · rw [zero_mul]
      _ = w b := by rw [unit,one_mul]
  have total (w : β → ℝ) : (∑ a, h a*w (f a)) = ∑ b, w b := by
    rw [← groupTotal f (fun a => h a*w (f a)),flat]
  refine ⟨flat p,flat q,?_,?_⟩
  · refine Eq.trans ?_ (total (fun b => klTerm (p b) (q b)))
    apply sum_congr rfl
    intro a _
    by_cases z : h a = 0
    · simp [klTerm,z]
    by_cases r : p (f a) = 0
    · simp [klTerm,r]
    unfold klTerm
    rw [log_mul z r,log_mul z (mt (ac _) r)]
    ring
  · refine Eq.trans ?_ (total (fun b => √(p b) * √(p (u b))))
    apply sum_congr rfl
    intro a _
    dsimp only
    rw [same,good,sqrt_mul (nonneg _),sqrt_mul (nonneg _)]
    calc
      _ = (√(h a))^2 * (√(p (f a)) * √(p (u (f a)))) := by ring
      _ = _ := by rw [sq_sqrt (nonneg _)]
end RotationMemory
end

/- Incidence -/
section
namespace RotationMemory
open Finset Real
noncomputable section
abbrev Joint (n : ℕ) := Fin n × Finset (Fin n)
abbrev Cell (n : ℕ) := Fin n × Bool
variable {n : ℕ}

def tag (a : Joint n) : Cell n :=
  (⟨(a.2.erase a.1).card,by
    have u : a.2.erase a.1 ⊂ (univ : Finset (Fin n)) :=
      ⟨subset_univ _,fun h => notMem_erase _ _ (h (mem_univ a.1))⟩
    simpa using card_lt_card u⟩,decide (a.1 ∈ a.2))

def togglePair (a : Joint n) : Joint n :=
  (a.1,if a.1 ∈ a.2 then a.2.erase a.1 else insert a.1 a.2)

theorem toggleTwice : Function.Involutive (togglePair (n:=n)) := by
  rintro ⟨i,S⟩
  by_cases h : i ∈ S
  · simp [togglePair,h,insert_erase h]
  · simp [togglePair,h]

def flipCell (c : Cell n) : Cell n := (c.1,!c.2)

theorem toggleTag (a : Joint n) : tag (togglePair a) = flipCell (tag a) := by
  obtain ⟨i,S⟩ := a
  by_cases h : i ∈ S
  · simp [tag,togglePair,flipCell,h]
  · simp [tag,togglePair,flipCell,h]

def multiplicity (c : Cell n) : ℝ := (n-1).choose c.1.val

theorem fibre (i : Fin n) (c : Cell n) :
    ((univ : Finset (Finset (Fin n))).filter fun S => tag (i,S) = c).card =
      (n-1).choose c.1.val := by
  let F := powersetCard c.1.val ((univ : Finset (Fin n)).erase i)
  have z : F.card = (n-1).choose c.1.val := by
    simp [F,card_powersetCard,card_erase_of_mem]
  rw [← z]
  apply card_bij' (fun S _ => S.erase i) (fun T _ => if c.2 then insert i T else T)
  · intro S h
    have eq := congrArg Prod.snd (mem_filter.mp h).2
    change decide (i ∈ S) = c.2 at eq
    rw [← eq]
    by_cases hi : i ∈ S
    · simp [hi,insert_erase hi]
    · simp [hi]
  · intro T h
    have ne : i ∉ T := fun hi => notMem_erase _ _ ((mem_powersetCard.mp h).1 hi)
    split <;> simp [ne]
  · intro S h
    have eq := congrArg (fun v : Cell n => v.1.val) (mem_filter.mp h).2
    exact mem_powersetCard.mpr ⟨erase_subset_erase _ (subset_univ S),eq⟩
  · intro T h
    obtain ⟨sub,num⟩ := mem_powersetCard.mp h
    have ne : i ∉ T := fun hi => notMem_erase _ _ (sub hi)
    apply mem_filter.mpr
    refine ⟨mem_univ _,Prod.ext (Fin.ext ?_) ?_⟩ <;>
      cases e : c.2 <;> simp [tag,ne,num]

theorem axisSum (i : Fin n) (w : Cell n → ℝ) :
    ∑ S, w (tag (i,S)) = ∑ c, multiplicity c * w c := by
  rw [← sum_fiberwise univ (fun S => tag (i,S)) (fun S => w (tag (i,S)))]
  apply sum_congr rfl
  intro c _
  rw [← show (((univ : Finset (Finset (Fin n))).filter fun S => tag (i,S) = c).card:ℝ) =
     multiplicity c by rw [fibre]; rfl,← nsmul_eq_mul,← sum_const]
  exact sum_congr rfl fun _ h => congrArg w (mem_filter.mp h).2

def flat (c : Cell n) := ((n:ℝ)*multiplicity c)⁻¹

theorem flatLaw (i : Fin n) (w : Cell n → ℝ) :
    ∑ S, flat (tag (i,S))*w (tag (i,S)) = (∑ c, w c)/(n:ℝ) := by
  rw [axisSum i (fun c => flat c*w c),sum_div]
  apply sum_congr rfl
  intro c _
  have h : 0 < multiplicity c := by
    unfold multiplicity
    exact_mod_cast Nat.choose_pos (by have := c.1.isLt; omega : c.1.val ≤ n-1)
  unfold flat
  field_simp

def liftMass (w : Cell n → ℝ) (a : Joint n) := flat (tag a) * w (tag a)

theorem flatUnit (hn : 0 < n) (c : Cell n) :
    groupMass tag (fun a => flat (tag a)) c = 1 := by
  unfold groupMass
  rw [Fintype.sum_prod_type]
  have h (i : Fin n) :
      (∑ S, if tag (i,S) = c then flat (tag (i,S)) else 0) = 1/(n:ℝ) := by
    simpa [mul_ite] using flatLaw i (fun d => if d=c then 1 else 0)
  simp_rw [h]
  simp [show (n:ℝ) ≠ 0 by positivity]

theorem liftUnit (hn : 0 < n) (w : Cell n → ℝ) :
    groupMass tag (liftMass w) = w := by
  funext c
  calc
    _ = groupMass tag (fun a => flat (tag a)) c * w c := by
      unfold groupMass
      rw [sum_mul]
      apply sum_congr rfl
      intro a _
      split
      · rename_i e; simp only [liftMass,e]
      · simp
    _ = w c := by rw [flatUnit hn,one_mul]

def level (c : Cell n) := c.1.val + if c.2 then 1 else 0

theorem tagLevel (i : Fin n) (S : Finset (Fin n)) : level (tag (i,S)) = S.card := by
  by_cases h : i ∈ S
  · simp [level,tag,h]; have := card_pos.mpr (show S.Nonempty from ⟨i,h⟩); omega
  · simp [level,tag,h]

def count (c : Cell n) := if c.2 then level c else n-level c

theorem tagCount (S : Finset (Fin n)) (c : Cell n) :
    (univ.filter (fun i : Fin n => tag (i,S) = c)).card =
      if S.card = level c then count c else 0 := by
  by_cases h : S.card = level c
  · have eq (i : Fin n) : tag (i,S) = c ↔ decide (i ∈ S) = c.2 := by
      refine ⟨fun e => congrArg Prod.snd e,fun e => Prod.ext (Fin.ext ?_) e⟩
      have k := (tagLevel i S).trans h
      unfold level at k
      rw [show (tag (i,S)).2 = c.2 from e] at k
      exact Nat.add_right_cancel k
    simp_rw [eq]
    rw [ite_eq_left h]
    unfold count
    rw [← h]
    cases c.2 <;> simp [← Finset.mem_compl,card_compl]
  · rw [ite_eq_right h]
    apply card_eq_zero.mpr
    exact eq_empty_of_forall_notMem fun i hi =>
      h ((tagLevel i S).symm.trans (congrArg level (mem_filter.mp hi).2))

def productMass (p : Joint n → ℝ) (a : Joint n) := (∑ i, p (i,a.2))/(n:ℝ)
def levelMass (w : Cell n → ℝ) (j : ℕ) := ∑ c, if level c = j then w c else 0
def pooledQ (w : Cell n → ℝ) (c : Cell n) := levelMass w (level c) * (count c / (n:ℝ))

theorem layerMass (p : Joint n → ℝ) (j : ℕ) :
    levelMass (groupMass tag p) j = ∑ S, if S.card = j then ∑ i, p (i,S) else 0 := by
  have h : levelMass (groupMass tag p) j =
      ∑ a : Joint n, if level (tag a) = j then p a else 0 := by
    rw [← groupTotal tag (fun a => if level (tag a) = j then p a else 0)]
    unfold levelMass
    apply sum_congr rfl
    intro c _
    unfold groupMass
    rw [ite_sum_zero]
    apply sum_congr rfl
    intro a _
    by_cases e : tag a = c <;> simp [e]
  rw [h,Fintype.sum_prod_type,sum_comm]
  simp [tagLevel]

theorem groupedProduct (p : Joint n → ℝ) :
    groupMass tag (productMass p) = pooledQ (groupMass tag p) := by
  funext c
  unfold pooledQ
  rw [layerMass]
  unfold groupMass
  rw [Fintype.sum_prod_type,sum_comm,sum_mul]
  apply sum_congr rfl
  intro S _
  simp only [productMass,← sum_filter,sum_const,nsmul_eq_mul,tagCount]
  split
  · ring
  · simp
end
end RotationMemory
end

/- Cells -/
section
namespace RotationMemory
open Finset Real
noncomputable section
variable {n : ℕ}

theorem marginalFlat (w : Cell n → ℝ) (S : Finset (Fin n)) :
    ∑ i, liftMass w (i,S) = ∑ c : Cell n,
      (if S.card = level c then (count c:ℝ) else 0) * (flat c*w c) := by
  rw [← sum_fiberwise univ (fun i => tag (i,S)) (fun i => liftMass w (i,S))]
  apply sum_congr rfl
  intro c _
  rw [show (if S.card = level c then (count c:ℝ) else 0) = ((if S.card = level c then count c else 0:ℕ):ℝ) by split <;> simp,← tagCount,← nsmul_eq_mul,← sum_const]
  apply sum_congr rfl
  exact fun i h => by simp [liftMass,(mem_filter.mp h).2]

theorem liftProduct (hn : 0 < n) (w : Cell n → ℝ) :
    productMass (liftMass w) = liftMass (pooledQ w) := by
  let q := fun j => (∑ c : Cell n,
      (if j = level c then (count c:ℝ) else 0) * (flat c*w c))/(n:ℝ)
  have val (a : Joint n) : productMass (liftMass w) a = q (level (tag a)) := by
    rcases a with ⟨i,S⟩
    rw [tagLevel]
    exact congrArg (fun t : ℝ => t/n) (marginalFlat w S)
  have h : groupMass tag (productMass (liftMass w)) = pooledQ w := by
    rw [groupedProduct,liftUnit hn]
  funext a
  rw [liftMass,← h]
  conv_lhs => rw [val,← one_mul (q _),← flatUnit hn (tag a)]
  rw [groupMass,groupMass,sum_mul,mul_sum]
  apply sum_congr rfl
  intro b _
  by_cases k : tag b = tag a
  · simp only [k,ite_true,val]
  · simp [k]

def fineInfo (p : Joint n → ℝ) := ∑ a, klTerm (p a) (productMass p a)
def cellInfo (w : Cell n → ℝ) := ∑ c, klTerm (w c) (pooledQ w c)
def cellGain (w : Cell n → ℝ) := ∑ c, √(w c)*√(w (flipCell c))
def axisGain (p : Joint n → ℝ) (i : Fin n) :=
  ∑ S, √(p (i,S))*√(p (togglePair (i,S)))

theorem positiveQ (hn : 0 < n) (p : Joint n → ℝ) (hp : ∀ a, 0 ≤ p a) (a : Joint n) :
    0 ≤ productMass p a ∧ (productMass p a = 0 → p a = 0) := by
  have q := sum_nonneg (s:=univ) (fun i _ => hp (i,a.2))
  refine ⟨div_nonneg q (by positivity),fun h => ?_⟩
  have e := (div_eq_zero_iff.mp h).resolve_right (by positivity)
  exact le_antisymm ((single_le_sum (f:=fun i => p (i,a.2)) (fun i _ => hp _) (mem_univ a.1)).trans_eq e)
    (hp a)

theorem cellLower (hn : 0 < n) (p : Joint n → ℝ) (hp : ∀ a, 0 ≤ p a) :
    cellInfo (groupMass tag p) ≤ fineInfo p ∧
    (∑ i, axisGain p i) ≤ cellGain (groupMass tag p) := by
  have h := poolTable tag p (productMass p) hp
    (fun a => (positiveQ hn p hp a).1) (fun a => (positiveQ hn p hp a).2)
    toggleTwice.toPerm flipCell toggleTag
  rw [groupedProduct] at h
  refine ⟨h.1,?_⟩
  have b := h.2
  rw [Fintype.sum_prod_type] at b
  exact b

theorem cellUpper (hn : 0 < n) (w : Cell n → ℝ) (hw : ∀ c, 0 ≤ w c) :
    fineInfo (liftMass w) = cellInfo w ∧
    ∀ i, axisGain (liftMass w) i = cellGain w/n := by
  have nn (c : Cell n) : 0 ≤ flat c := by unfold flat multiplicity; positivity
  have ac (c : Cell n) (e : pooledQ w c = 0) : w c = 0 := by
    rw [← liftUnit hn w]
    unfold groupMass
    apply sum_eq_zero
    intro a _
    split
    · rename_i h
      apply (positiveQ hn (liftMass w) (fun a => mul_nonneg (nn (tag a)) (hw _)) a).2
      rw [liftProduct hn]
      simp [liftMass,h,e]
    · rfl
  have h := unpoolTable tag w (pooledQ w) ac toggleTwice.toPerm flipCell toggleTag
    (fun a => flat (tag a)) (fun a => nn _) (by
      intro a
      change flat (tag (togglePair a)) = _
      rw [toggleTag]; rfl) (flatUnit hn)
  constructor
  · unfold fineInfo
    rw [liftProduct hn]
    exact h.2.2.1
  intro i
  unfold axisGain cellGain
  rw [← flatLaw i (fun c => √(w c)*√(w (flipCell c)))]
  apply sum_congr rfl
  intro S _
  rw [liftMass,liftMass,toggleTag,show flat (flipCell (tag (i,S))) = flat (tag (i,S)) by rfl,
    sqrt_mul (nn _),sqrt_mul (nn _)]
  rw [mul_mul_mul_comm,← sq,sq_sqrt (nn _)]

/-- An arbitrary support rule on the occupied classes, including a
weighted budget on their distinct levels. Probabilities are joint. -/
def Fine (ok : (Cell n → ℝ) → Prop) (v : ℝ) (p : Joint n → ℝ) : Prop :=
  (∀ a, 0 ≤ p a) ∧ (∀ i : Fin n, (∑ S, p (i,S)) = 1/(n:ℝ)) ∧
  (∀ i, v/n ≤ axisGain p i) ∧ ok (groupMass tag p)
def Coarse (ok : (Cell n → ℝ) → Prop) (v : ℝ) (w : Cell n → ℝ) : Prop :=
  (∀ c, 0 ≤ w c) ∧ ∑ c, w c = 1 ∧ v ≤ cellGain w ∧ ok w

theorem finiteProgram (hn : 0 < n) (ok : (Cell n → ℝ) → Prop) (v z : ℝ) :
    (∃ p : Joint n → ℝ, Fine ok v p ∧ fineInfo p ≤ z) ↔
    (∃ w : Cell n → ℝ, Coarse ok v w ∧ cellInfo w ≤ z) := by
  have nz : (n:ℝ) ≠ 0 := by positivity
  constructor
  · rintro ⟨p,⟨hp,unit,aff,h⟩,bound⟩
    obtain ⟨cost,gain⟩ := cellLower hn p hp
    refine ⟨_,⟨?_,?_,?_,h⟩,cost.trans bound⟩
    · intro c
      exact sum_nonneg fun a _ => by split; exact hp a; exact le_rfl
    · rw [groupTotal,Fintype.sum_prod_type]
      simp [unit,nz]
    · apply le_trans _ gain
      simpa [mul_div_cancel₀ _ nz] using sum_le_sum (s:=univ) (fun i _ => aff i)
  · rintro ⟨w,⟨hw,unit,aff,h⟩,bound⟩
    obtain ⟨cost,gain⟩ := cellUpper hn w hw
    refine ⟨liftMass w,⟨?_,?_,?_,?_⟩,cost.le.trans bound⟩
    · intro a
      exact mul_nonneg (by unfold flat multiplicity; positivity) (hw _)
    · intro i
      exact (flatLaw i w).trans (by rw [unit])
    · intro i
      rw [gain]
      exact div_le_div_of_nonneg_right aff (by positivity)
    · rwa [liftUnit hn]
end
end RotationMemory
end

/- Binomial -/
section
namespace RotationMemory
open Real Finset
noncomputable def atom (n : ℕ) (p : ℝ) (j : ℕ) :=
  p^j * (1-p)^(n-j) * (n.choose j : ℝ)

theorem atomStep (n j : ℕ) (h : j < n) (p : ℝ) :
    atom n p (j+1)*((j:ℝ)+1)*(1-p) = atom n p j * ((n:ℝ)-j)*p := by
  have e := congrArg (fun a : ℕ => (a : ℝ)) (Nat.choose_succ_right_eq n j)
  push_cast [Nat.cast_sub h.le] at e
  unfold atom
  rw [show n-j = n-(j+1)+1 by omega,pow_succ (1-p),pow_succ p]
  linear_combination (p^j * (1-p)^(n-(j+1)) * p * (1-p)) * e

theorem modal (n k : ℕ) (p : ℝ) (hp : 0 < p) (hq : p < 1)
    (eq : n*p = (k:ℝ)) (hk : k ≤ n) (j : ℕ) (hj : j ≤ n) :
    atom n p j ≤ atom n p k := by
  have nn (i) : 0 ≤ atom n p i := by unfold atom; have := sub_pos.mpr hq; positivity
  rcases le_total j k with l|l
  · induction l using Nat.decreasingInduction with
    | self => exact le_rfl
    | of_succ i hi ih =>
      apply le_trans _ (ih (by omega))
      have cmp : ((i:ℝ)+1)*(1-p) ≤ ((n:ℝ)-i)*p := by
        have v : (i:ℝ)+1 ≤ k := by exact_mod_cast hi
        nlinarith
      have v := mul_le_mul_of_nonneg_left cmp (nn i)
      rw [← mul_assoc,← mul_assoc,← atomStep n i (by omega) p] at v
      exact le_of_mul_le_mul_right (le_of_mul_le_mul_right v (by linarith : 0 < 1-p)) (by positivity)
  · induction j, l using Nat.le_induction with
    | base => exact le_rfl
    | succ i hi ih =>
      apply le_trans _ (ih (by omega))
      have cmp : ((n:ℝ)-i)*p ≤ ((i:ℝ)+1)*(1-p) := by
        have v : (k:ℝ) ≤ i := by exact_mod_cast hi
        nlinarith
      have v := mul_le_mul_of_nonneg_left cmp (nn i)
      rw [← mul_assoc,← mul_assoc,← atomStep n i (by omega) p] at v
      exact le_of_mul_le_mul_right (le_of_mul_le_mul_right v (by linarith : 0 < 1-p)) (by positivity)

theorem binomialBounds (n k : ℕ) (p : ℝ) (hp : 0 < p) (hq : p < 1)
    (eq : n*p = (k:ℝ)) (hk : k ≤ n) :
    n * binEntropy p - log (n+1:ℝ) ≤ log (n.choose k) ∧
    log (n.choose k) ≤ n * binEntropy p := by
  have pos := sub_pos.mpr hq
  have tot : ∑ i ∈ range (n+1), atom n p i = 1 := by
    unfold atom
    rw [← add_pow,add_sub_cancel,one_pow]
  have lo : 1 ≤ (n+1:ℝ)*atom n p k := by
    have h := sum_le_card_nsmul (range (n+1)) (atom n p) (atom n p k)
      (fun j hj => modal n k p hp hq eq hk j (Nat.le_of_lt_succ (mem_range.mp hj)))
    simpa [tot,nsmul_eq_mul] using h
  have hi : atom n p k ≤ 1 := by
    rw [← tot]
    apply single_le_sum (fun i _ => ?_) (mem_range.mpr (by omega))
    unfold atom
    positivity
  have ck : 0 < (n.choose k:ℝ) := by exact_mod_cast Nat.choose_pos hk
  have ap : 0 < atom n p k := by unfold atom; positivity
  have ident : log (atom n p k) = log (n.choose k) - n*binEntropy p := by
    unfold atom
    rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub,negMulLog_def]
    rw [log_mul (by positivity) ck.ne',log_mul (by positivity) (by positivity),
      log_pow,log_pow,Nat.cast_sub hk,← eq]
    ring
  have l := log_le_log zero_lt_one lo
  have u := log_le_log ap hi
  rw [log_one,log_mul (by positivity) ap.ne',ident] at l
  rw [ident,log_one] at u
  constructor <;> linarith
end RotationMemory
end

/- Radius -/
section
namespace RotationMemory
open Filter Topology Real Finset

theorem layerRate (n k : ℕ) (hn : 0 < n) (hk : 2*k ≤ n) :
    binEntropy ((k:ℝ)/n) - log (n+1:ℝ)/n ≤ log (n.choose k)/(n:ℝ) ∧
    log (n.choose k)/(n:ℝ) ≤ binEntropy ((k:ℝ)/n) := by
  have np : 0 < (n:ℝ) := by positivity
  by_cases e : k = 0
  · subst k
    simp [div_nonneg (log_nonneg (by linarith : (1:ℝ) ≤ n+1)) np.le]
  have h := binomialBounds n k (k/n) (by positivity)
    ((div_lt_one np).mpr (by exact_mod_cast (show k < n by omega)))
    (mul_div_cancel₀ _ np.ne') (by omega)
  rw [le_div_iff₀ np,div_le_iff₀ np,sub_mul,div_mul_cancel₀ _ np.ne']
  simpa [mul_comm] using h

def ball (n k : ℕ) := ∑ j ∈ range (k+1), n.choose j

theorem ballCap (n k : ℕ) (hk : 2*k ≤ n) : ball n k ≤ (n+1)*n.choose k := by
  have mono (j : ℕ) (hj : j ∈ range (k+1)) : n.choose j ≤ n.choose k := by
    have le : j ≤ k := Nat.le_of_lt_succ (mem_range.mp hj)
    clear hj
    induction le using Nat.decreasingInduction with
    | self => exact le_rfl
    | of_succ i hi ih => exact (Nat.choose_le_succ_of_lt_half_left (by omega : i < n/2)).trans ih
  have v := sum_le_card_nsmul _ _ _ mono
  rw [card_range,smul_eq_mul] at v
  exact v.trans (Nat.mul_le_mul_right _ (by omega))

theorem logOver : Tendsto (fun n : ℕ => log ((n:ℝ)+1)/n) atTop (𝓝 0) := by
  have h := (tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero).comp
    (tendsto_atTop_add_const_right atTop 1 (tendsto_natCast_atTop_atTop (R:=ℝ)))
  simpa [Function.comp_def] using h

theorem thinLayers (D : ℕ → ℕ) (a : ℝ) (ha : 0 < a) (hb : a < 2⁻¹)
    (rate : Tendsto (fun n => log (D n) / (n:ℝ)) atTop (𝓝 (binEntropy a)))
    (x : ℝ) (ax : a < x) :
    ∀ᶠ n in atTop, ∀ k : ℕ, 2*k ≤ n → n.choose k ≤ D n → (k:ℝ)/n < x := by
  let y := min x (2⁻¹:ℝ)
  have ay : a < y := lt_min ax hb
  have hy := binEntropy_strictMonoOn (Set.mem_Icc.mpr ⟨ha.le,hb.le⟩)
    (Set.mem_Icc.mpr ⟨ha.le.trans ay.le,min_le_right _ _⟩) ay
  have h := rate.add logOver
  rw [add_zero] at h
  filter_upwards [h.eventually_lt_const hy,eventually_gt_atTop 0] with n hn np
  intro k hk ok
  by_contra! bad
  have positive : 0 < (n:ℝ) := by positivity
  have upper : (k:ℝ)/n ≤ 2⁻¹ := by
    rw [div_le_iff₀ positive]
    have : (2:ℝ)*k ≤ n := by exact_mod_cast hk
    linarith
  have he := binEntropy_strictMonoOn.monotoneOn
    (Set.mem_Icc.mpr ⟨ha.le.trans ay.le,min_le_right _ _⟩)
    (Set.mem_Icc.mpr ⟨by positivity,upper⟩) ((min_le_left x _).trans bad)
  have hl := (layerRate n k np hk).1.trans
    (div_le_div_of_nonneg_right (log_le_log (by exact_mod_cast Nat.choose_pos (by omega : k ≤ n))
      (show (n.choose k:ℝ) ≤ D n by exact_mod_cast ok)) positive.le)
  linarith

def radius (D : ℕ → ℕ) (n : ℕ) :=
  Nat.findGreatest (fun k => ball n k ≤ D n) (n/2)

theorem radiusFacts (D : ℕ → ℕ) (n : ℕ) (pos : 0 < D n) :
    2*radius D n ≤ n ∧ ball n (radius D n) ≤ D n ∧
    ∀ j, j ≤ n/2 → ball n j ≤ D n → j ≤ radius D n := by
  unfold radius
  refine ⟨?_,?_,?_⟩
  · have := Nat.findGreatest_le (P:=fun k => ball n k ≤ D n) (n/2)
    omega
  · exact Nat.findGreatest_spec (P:=fun k => ball n k ≤ D n) (Nat.zero_le _) (by simp [ball]; omega)
  · exact fun _ hj ok => Nat.le_findGreatest hj ok

theorem radiusLimit (D : ℕ → ℕ) (a : ℝ) (ha : 0 < a) (hb : a < 2⁻¹)
    (pos : ∀ᶠ n in atTop, 0 < D n)
    (rate : Tendsto (fun n => log (D n) / (n:ℝ)) atTop (𝓝 (binEntropy a))) :
    Tendsto (fun n => (radius D n:ℝ)/n) atTop (𝓝 a) := by
  apply tendsto_order.mpr
  constructor
  · intro x hx
    obtain ⟨y,hy,ya⟩ := exists_between (max_lt hx ha)
    have yp := (le_max_right _ _).trans_lt hy
    have xy := (le_max_left _ _).trans_lt hy
    have ht := binEntropy_strictMonoOn (Set.mem_Icc.mpr ⟨yp.le,(ya.trans hb).le⟩)
      (Set.mem_Icc.mpr ⟨ha.le,hb.le⟩) ya
    have h := rate.sub logOver
    rw [sub_zero] at h
    filter_upwards [h.eventually_const_lt ht,pos,eventually_gt_atTop 0,
      (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_gt_atTop (1/(y-x)))]
      with n hh hD hn big
    have np : 0 < (n:ℝ) := by positivity
    have gap := (div_lt_iff₀ (sub_pos.mpr xy)).mp big
    by_contra! bad
    let k := radius D n + 1
    have up : (k:ℝ)/n ≤ y := by
      rw [div_le_iff₀ np]
      have t := (div_le_iff₀ np).mp bad
      dsimp [k]; push_cast; nlinarith
    have small : 2*k ≤ n := by
      have w := (div_le_iff₀ np).mp (up.trans (ya.trans hb).le)
      exact_mod_cast (show (2:ℝ)*k ≤ n by linarith)
    have no : D n < ball n k := by
      by_contra! ok
      have v := (radiusFacts D n hD).2.2 k (by omega) ok
      exact Nat.not_succ_le_self _ v
    have z : (D n:ℝ) ≤ (n+1:ℝ) * n.choose k := by exact_mod_cast no.le.trans (ballCap n k small)
    have cp : 0 < (n.choose k:ℝ) := by exact_mod_cast Nat.choose_pos (by omega : k ≤ n)
    have b := div_le_div_of_nonneg_right (log_le_log (by positivity) z) np.le
    rw [log_mul (by positivity) cp.ne',add_div] at b
    have he := binEntropy_strictMonoOn.monotoneOn
      (Set.mem_Icc.mpr ⟨by positivity,up.trans (ya.trans hb).le⟩)
      (Set.mem_Icc.mpr ⟨yp.le,(ya.trans hb).le⟩) up
    linarith [(layerRate n k hn small).2]
  · intro x hx
    filter_upwards [thinLayers D a ha hb rate x hx,pos] with n h hn
    obtain ⟨c,b,_⟩ := radiusFacts D n hn
    exact h _ c ((single_le_sum (f:=n.choose) (fun _ _ => Nat.zero_le _)
      (mem_range.mpr (Nat.lt_succ_self _))).trans b)
end RotationMemory
end

/- Shell -/
section
namespace RotationMemory
open Real Finset
noncomputable section

def bias (v : ℝ) := (1 - √(1-v^2))/2
def rowCost (x y r : ℝ) := klTerm x ((x+y)*r) + klTerm y ((x+y)*(1-r))
def binaryCost (a b : ℝ) := rowCost b (1-b) a

/-- Consecutive indexing, with zero rows allowed anywhere and a zero
endpoint available for padding. The two sums in (8) are indexed by
sites and by their intervening edges, respectively. Costs in nats. -/
structure Shell (n D : ℕ) (v : ℝ) where
  base : ℕ
  m : ℕ
  x : ℕ → ℝ
  y : ℕ → ℝ
  xp : ∀ j, 0 ≤ x j
  yp : ∀ j, 0 ≤ y j
  left : x 0 = 0
  right : y m = 0
  unit : ∑ j ∈ range (m+1), (x j + y j) = 1
  gain : v ≤ 2*∑ j ∈ range m, √(y j)*√(x (j+1))
  small : ∀ j ≤ m, x j + y j ≠ 0 → 2*(base+j) < n
  budget : ∑ j ∈ range (m+1), (if x j + y j = 0 then 0 else n.choose (base+j)) ≤ D

variable {n D : ℕ} {v : ℝ}
def Shell.cost (s : Shell n D v) :=
  ∑ j ∈ range (s.m+1), rowCost (s.x j) (s.y j) ((s.base+j:ℕ)/ (n:ℝ))

theorem Shell.hits (s : Shell n D v) (hv : 0 ≤ v) (h1 : v ≤ 1) :
    bias v ≤ ∑ j ∈ range (s.m+1), s.x j := by
  let b := ∑ j ∈ range (s.m+1), s.x j
  have hx : ∑ j ∈ range s.m, s.x (j+1) = b := by
    unfold b
    rw [sum_range_succ',s.left,add_zero]
  have hy : ∑ j ∈ range s.m, s.y j = 1-b := by
    have u := s.unit
    rw [sum_add_distrib,sum_range_succ s.y,s.right,add_zero] at u
    unfold b; linarith
  have h := sum_mul_sq_le_sq_mul_sq (range s.m) (fun j => √(s.y j)) (fun j => √(s.x (j+1)))
  simp only [sq_sqrt (s.yp _),sq_sqrt (s.xp _),hx,hy] at h
  apply (hitInterval v b _ _ (sq_sqrt (show 0 ≤ 1-v^2 by nlinarith)) (sqrt_nonneg _)).1
  nlinarith only [h,pow_le_pow_left₀ hv s.gain 2]

theorem tiltTerm (x q t : ℝ) (hx : 0 ≤ x) (hq : 0 ≤ q) (ac : q = 0 → x = 0)
    (ht : 0 < t) : x * log t + x - q*t ≤ klTerm x q := by
  rcases hq.eq_or_lt with e|e
  · simp [klTerm,ac e.symm,← e]
  have h := budgetLog x q 1 t 1 hx e one_pos ht one_pos
  rw [log_one,one_mul,div_one] at h
  unfold klTerm
  linarith

theorem tiltRow (x y r a b e : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hr : 0 ≤ r) (hr1 : r < 1) (ac : r = 0 → x = 0)
    (ha : 0 < a) (ab : a ≤ b) (hb : b < 1) (up : r ≤ a+e) :
    x * log (b/a) + y * log ((1-b)/(1-a)) -
      (x+y)*(e*(b/a - (1-b)/(1-a))) ≤ rowCost x y r := by
  have h1 : 0 < 1-a := by linarith
  have h2 : 0 < 1-b := by linarith
  have bp := ha.trans_le ab
  have t : 0 ≤ b/a - (1-b)/(1-a) := sub_nonneg.mpr
    ((div_le_div_iff₀ h1 ha).mpr (by nlinarith))
  have q := tiltTerm x ((x+y)*r) (b/a) hx (by positivity)
    (fun h => (mul_eq_zero.mp h).elim (fun f => by linarith) ac) (by positivity)
  have u := tiltTerm y ((x+y)*(1-r)) ((1-b)/(1-a)) hy
    (mul_nonneg (by positivity) (by linarith))
    (fun h => by have := (mul_eq_zero.mp h).resolve_right (by linarith); linarith) (by positivity)
  have v1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right up t) (add_nonneg hx hy)
  have eq : a*(b/a)+(1-a)*((1-b)/(1-a)) = 1 := by
    rw [mul_div_cancel₀ _ ha.ne',mul_div_cancel₀ _ h1.ne']; ring
  unfold rowCost
  linarith only [q,u,v1,congrArg (fun t => (x+y)*t) eq]

def slope (a b : ℝ) := b/a - (1-b)/(1-a)
theorem Shell.lower (s : Shell n D v) (hv : 0 ≤ v) (h1 : v ≤ 1)
    (a b e : ℝ) (ha : 0 < a) (be : b = max a (bias v)) (hb : b < 1)
    (cap : ∀ k : ℕ, 2*k ≤ n → n.choose k ≤ D → (k:ℝ)/n ≤ a+e) :
    binaryCost a b - e*slope a b ≤ s.cost := by
  let X := ∑ j ∈ range (s.m+1), s.x j
  let Y := ∑ j ∈ range (s.m+1), s.y j
  have U : X + Y = 1 := by unfold X Y; rw [← sum_add_distrib,s.unit]
  have ab : a ≤ b := be ▸ le_max_left _ _
  have lb : b * log (b/a) + (1-b)*log ((1-b)/(1-a)) ≤
      X * log (b/a) + Y * log ((1-b)/(1-a)) := by
    rcases le_total (bias v) a with h|h
    · rw [be,max_eq_left h,div_self ha.ne',div_self (by linarith : 1-a ≠ 0)]
      simp
    have bx : b ≤ X := by rw [be,max_eq_right h]; exact s.hits hv h1
    have le : log ((1-b)/(1-a)) ≤ log (b/a) := by
      have l : 0 < 1-b := by linarith
      have m : 0 < 1-a := by linarith
      exact log_le_log (by positivity) ((div_le_div_iff₀ m ha).mpr (by nlinarith))
    rw [show Y = 1-X by linarith]
    nlinarith only [mul_nonneg (sub_nonneg.mpr bx) (sub_nonneg.mpr le)]
  let f := fun j => s.x j * log (b/a) + s.y j * log ((1-b)/(1-a)) -
    (s.x j+s.y j)*(e*slope a b)
  have hd : binaryCost a b = b*log (b/a)+(1-b)*log ((1-b)/(1-a)) := by
    unfold binaryCost rowCost klTerm
    rw [show b+(1-b)=1 by ring,one_mul,one_mul,log_div (by linarith) ha.ne',
      log_div (by linarith) (by linarith)]
  calc
    _ ≤ ∑ j ∈ range (s.m+1), f j := by
      unfold f
      rw [sum_sub_distrib,← sum_mul _ _ (e*slope a b),s.unit,one_mul,sum_add_distrib,
        ← sum_mul,← sum_mul,hd]
      exact sub_le_sub lb le_rfl
    _ ≤ s.cost := by
      apply sum_le_sum
      intro j hj
      have xp := s.xp j
      have yp := s.yp j
      by_cases z : s.x j + s.y j = 0
      · simp [f,rowCost,klTerm,show s.x j = 0 by linarith,show s.y j = 0 by linarith]
      have small := s.small j (Nat.le_of_lt_succ (mem_range.mp hj)) z
      have np : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
      have ct := single_le_sum (f:=fun i => if s.x i + s.y i = 0 then 0 else n.choose (s.base+i))
        (fun _ _ => Nat.zero_le _) hj
      rw [ite_eq_right z] at ct
      exact tiltRow _ _ _ _ _ _ xp yp (by positivity)
        ((div_lt_one np).mpr (by exact_mod_cast (show s.base+j < n by omega)))
        (fun h => by
          have eq := (div_eq_zero_iff.mp h).resolve_right np.ne'
          have l : s.base+j = 0 := by exact_mod_cast eq
          rw [show j = 0 by omega,s.left])
        ha ab hb (cap _ small.le (ct.trans s.budget))
end
end RotationMemory
end

/- Band -/
section
namespace RotationMemory
open Real Finset Filter Topology
noncomputable section
def wx (m : ℕ) (b : ℝ) (j : ℕ) := if j = 0 then 0 else b/m
def wy (m : ℕ) (b : ℝ) (j : ℕ) := if j = m then 0 else (1-b)/m

def band {n D r m : ℕ} {v b : ℝ} (budget : ball n r ≤ D) (small : 2*r < n)
    (hm : 0 < m) (fit : m ≤ r) (bp : 0 < b) (b1 : b < 1)
    (ok : v ≤ 2*√(1-b)*√b) : Shell n D v where
  base := r-m
  m := m
  x := wx m b
  y := wy m b
  xp := by intro j; unfold wx; split <;> positivity
  yp := by intro j; unfold wy; have := sub_pos.mpr b1; split <;> positivity
  left := by simp [wx]
  right := by simp [wy]
  unit := by
    rw [sum_add_distrib,sum_range_succ' (wx m b),sum_range_succ (wy m b)]
    have y : ∑ j ∈ range m, wy m b j = ∑ _j ∈ range m, (1-b)/m := by
      exact sum_congr rfl fun j hj => ite_eq_right (ne_of_lt (mem_range.mp hj))
    rw [y]
    simp [wx,wy,mul_div_cancel₀ _ (show (m:ℝ) ≠ 0 by positivity)]
  gain := by
    have y : ∑ j ∈ range m, √(wy m b j)*√(wx m b (j+1)) =
        ∑ _j ∈ range m, √((1-b)/m)*√(b/m) := by
      apply sum_congr rfl
      intro j hj
      simp [wx,wy,ne_of_lt (mem_range.mp hj)]
    rw [y,sum_const,card_range,nsmul_eq_mul,sqrt_div (by linarith),sqrt_div bp.le]
    apply ok.trans_eq
    have ne : (m:ℝ) ≠ 0 := by positivity
    rw [div_mul_div_comm,← sq,sq_sqrt (by positivity),mul_div_cancel₀ _ ne,mul_assoc]
  small := by intro j hj _; omega
  budget := by
    apply le_trans _ budget
    unfold ball
    rw [show r+1 = r-m+(m+1) by omega,sum_range_add n.choose]
    apply le_trans _ (Nat.le_add_left _ _)
    exact sum_le_sum fun j _ => by split <;> omega

theorem rowLimit (x y a : ℝ) (ha : 0 < a) (hb : a < 1) (r : ℕ → ℝ)
    (hr : Tendsto r atTop (𝓝 a)) :
    Tendsto (fun n => rowCost x y (r n)) atTop (𝓝 (rowCost x y a)) := by
  by_cases t : x+y = 0
  · simp only [rowCost,t,zero_mul]; exact tendsto_const_nhds
  have p := (hr.const_mul (x+y)).log (mul_ne_zero t ha.ne')
  have q := ((tendsto_const_nhds (x:=(1:ℝ))).sub hr).const_mul (x+y)
  have z := q.log (mul_ne_zero t (sub_pos.mpr hb).ne')
  exact ((tendsto_const_nhds.sub p).const_mul x).add ((tendsto_const_nhds.sub z).const_mul y)

theorem scaleCost (m : ℝ) (hm : 0 < m) (x y a : ℝ) (hx : 0 ≤ x)
    (hy : 0 ≤ y) (h : 0 < x+y) (ha : 0 < a) (hb : a < 1) :
    rowCost (x/m) (y/m) a = rowCost x y a / m := by
  have term (z q : ℝ) (hz : 0 ≤ z) (hq : 0 < q) :
      klTerm (z/m) (q/m) = klTerm z q / m := by
    rcases hz.eq_or_lt with e|e
    · simp [← e,klTerm]
    unfold klTerm
    rw [log_div e.ne' hm.ne',log_div hq.ne' hm.ne']
    ring
  unfold rowCost
  rw [← add_div,div_mul_eq_mul_div,div_mul_eq_mul_div,term x _ hx (by positivity),
    term y _ hy (mul_pos h (sub_pos.mpr hb)),add_div]

def fixedCost (a b : ℝ) (m : ℕ) :=
  ∑ j ∈ range (m+1), rowCost (wx m b j) (wy m b j) a

theorem fixedFormula (a b : ℝ) (m : ℕ) (hm : 0 < m) (ha : 0 < a) (ha1 : a < 1)
    (hp : 0 < b) (hb : b < 1) :
    fixedCost a b m = binaryCost a b +
      (rowCost 0 (1-b) a + rowCost b 0 a - binaryCost a b)/m := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  unfold fixedCost
  rw [sum_range_succ,sum_range_succ']
  have v : ∑ j ∈ range k, rowCost (wx (k+1) b (j+1)) (wy (k+1) b (j+1)) a =
      ∑ _j ∈ range k, binaryCost a b / (↑(k+1:ℕ):ℝ) := by
    apply sum_congr rfl
    intro j hj
    have ne : j+1 ≠ k+1 := by have := mem_range.mp hj; omega
    simp only [wx,wy,ne,ite_false,Nat.succ_ne_zero]
    exact scaleCost _ (by positivity) _ _ _ hp.le (by linarith) (by linarith) ha ha1
  rw [v,sum_const,card_range,nsmul_eq_mul]
  simp only [wx,wy,Nat.succ_ne_zero,Ne.symm (Nat.succ_ne_zero _),ite_false,ite_true]
  have h := scaleCost (↑(k+1:ℕ):ℝ) (by positivity)
  have l := h 0 (1-b) a le_rfl (by linarith) (by linarith) ha ha1
  have r := h b 0 a hp.le le_rfl (by linarith) ha ha1
  rw [zero_div] at l r
  rw [l,r]
  push_cast
  field_simp
  ring
end
end RotationMemory
end

/- Limit -/
section
namespace RotationMemory
open Real Finset Filter Topology
noncomputable section
def optNat (n D : ℕ) (v : ℝ) := sInf (Set.range (Shell.cost (n:=n) (D:=D) (v:=v)))

theorem biasSpec {a v : ℝ} (ha : 0 < a) (ha2 : a < 2⁻¹) (hv : 0 ≤ v) (hv1 : v ≤ 1) :
    let b := max a (bias v)
    0 < b ∧ b < 1 ∧ v ≤ 2*√(1-b)*√b := by
  let b := max a (bias v)
  have bp : 0 < b := ha.trans_le (le_max_left _ _)
  have bl : bias v ≤ b := le_max_right _ _
  have bh : b ≤ 1/2 := max_le (by linarith) (by unfold bias; linarith [sqrt_nonneg (1-v^2)])
  have o : 0 < 1-b := by linarith
  refine ⟨bp,by linarith,?_⟩
  have eq : v^2 = 4*bias v*(1-bias v) := by
    unfold bias
    nlinarith only [sq_sqrt (show 0 ≤ 1-v^2 by nlinarith)]
  apply le_of_sq_le_sq _ (show 0 ≤ 2*√(1-b)*√b by positivity)
  rw [mul_pow,mul_pow,sq_sqrt bp.le,sq_sqrt o.le,eq]
  nlinarith only [mul_nonneg (sub_nonneg.mpr bl) (show 0 ≤ 1-b-bias v by linarith)]

variable (D : ℕ → ℕ) (a v : ℝ)
theorem cheapBands (ha : 0 < a) (hb : a < 2⁻¹) (hv : 0 ≤ v) (hv1 : v ≤ 1)
    (pos : ∀ᶠ n in atTop, 0 < D n)
    (rate : Tendsto (fun n => log (D n) / (n:ℝ)) atTop (𝓝 (binEntropy a)))
    (z : ℝ) (hz : binaryCost a (max a (bias v)) < z) :
    ∀ᶠ n in atTop, ∃ s : Shell n (D n) v, s.cost < z := by
  let b := max a (bias v)
  obtain ⟨bp,b1,ok⟩ := biasSpec ha hb hv hv1
  have ha1 : a < 1 := by linarith
  let c := rowCost 0 (1-b) a + rowCost b 0 a - binaryCost a b
  have lim : Tendsto (fun m : ℕ => binaryCost a b + c/m) atTop (𝓝 (binaryCost a b)) := by
    simpa using (tendsto_const_nhds (x:=binaryCost a b)).add
      ((tendsto_const_nhds (x:=c)).div_atTop (tendsto_natCast_atTop_atTop (R:=ℝ)))
  obtain ⟨m,hm,hz'⟩ := ((eventually_gt_atTop 0).and (lim.eventually_lt_const hz)).exists
  have small : fixedCost a b m < z := by rw [fixedFormula a b m hm ha ha1 bp b1]; exact hz'
  have r := radiusLimit D a ha hb pos rate
  have fits : ∀ᶠ n in atTop, m ≤ radius D n ∧ 2*radius D n < n := by
    filter_upwards [r.eventually_const_lt (show a/2 < a by linarith),
      r.eventually_lt_const hb, eventually_gt_atTop 0,
      (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_gt_atTop (m/(a/2)))]
      with n l h hn big
    have np : 0 < (n:ℝ) := by positivity
    have q := (lt_div_iff₀ np).mp l
    have p := (div_lt_iff₀ (by positivity : 0 < a/2)).mp big
    have w := (div_lt_iff₀ np).mp h
    constructor
    · exact_mod_cast (show (m:ℝ) ≤ radius D n by nlinarith)
    · exact_mod_cast (show 2*(radius D n:ℝ) < n by linarith)
  let f := fun j (n : ℕ) => ((radius D n-m+j:ℕ) : ℝ) / n
  have step (j : ℕ) : Tendsto (f j) atTop (𝓝 a) := by
    have k := r.add ((tendsto_const_nhds (x:=((j:ℝ)-m))).div_atTop
      (tendsto_natCast_atTop_atTop (R:=ℝ)))
    rw [add_zero] at k
    apply k.congr'
    filter_upwards [fits] with n h
    unfold f
    rw [Nat.cast_add,Nat.cast_sub h.1,← add_div]
    ring
  have sumlim : Tendsto (fun n => ∑ j ∈ range (m+1), rowCost (wx m b j) (wy m b j) (f j n))
      atTop (𝓝 (fixedCost a b m)) :=
    tendsto_finsetSum _ (fun j _ => rowLimit _ _ a ha ha1 _ (step j))
  filter_upwards [sumlim.eventually_lt_const small,pos,fits] with n h d t
  exact ⟨band (radiusFacts D n d).2.1 t.2 hm t.1 bp b1 ok,h⟩

theorem shellLimit (ha : 0 < a) (hb : a < 2⁻¹) (hv : 0 ≤ v) (hv1 : v ≤ 1)
    (pos : ∀ᶠ n in atTop, 0 < D n)
    (rate : Tendsto (fun n => log (D n) / (n:ℝ)) atTop (𝓝 (binEntropy a))) :
    Tendsto (fun n => optNat n (D n) v / log 2) atTop
      (𝓝 (binaryCost a (max a (bias v)) / log 2)) := by
  let b := max a (bias v)
  let L := binaryCost a b
  obtain ⟨bp,b1,ok⟩ := biasSpec ha hb hv hv1
  have lo (z : ℝ) (hz : z < L) :
      ∀ᶠ n in atTop, ∀ s : Shell n (D n) v, z ≤ s.cost := by
    have lim : Tendsto (fun i : ℕ => L - 1/(i:ℝ)*slope a b) atTop (𝓝 L) := by
      have k := ((tendsto_const_nhds (x:=(1:ℝ))).div_atTop
        (tendsto_natCast_atTop_atTop (R:=ℝ))).mul_const (slope a b)
      simpa using (tendsto_const_nhds (x:=L)).sub k
    obtain ⟨i,ip,h⟩ := ((eventually_gt_atTop 0).and (lim.eventually_const_lt hz)).exists
    filter_upwards [thinLayers D a ha hb rate (a+1/i) (by simp; positivity)] with n he
    exact fun s => h.le.trans (s.lower hv hv1 a b _ ha rfl b1 (fun k h1 h2 => (he k h1 h2).le))
  suffices Tendsto (fun n => optNat n (D n) v) atTop (𝓝 L) from this.div_const _
  apply tendsto_order.mpr
  constructor
  · intro z hz
    obtain ⟨w,zw,wl⟩ := exists_between hz
    filter_upwards [lo w wl,cheapBands D a v ha hb hv hv1 pos rate (L+1) (by unfold L b; linarith)]
      with n low high
    obtain ⟨s,_⟩ := high
    exact zw.trans_le (le_csInf ⟨_,s,rfl⟩ (by rintro _ ⟨t,rfl⟩; exact low t))
  · intro z hz
    filter_upwards [lo (L-1) (by linarith),cheapBands D a v ha hb hv hv1 pos rate z hz]
      with n low high
    obtain ⟨s,lt⟩ := high
    exact lt_of_le_of_lt (csInf_le ⟨L-1,by rintro _ ⟨t,rfl⟩; exact low t⟩ ⟨s,rfl⟩) lt
end
end RotationMemory
end

/- Grid -/
section
namespace RotationMemory
open Finset Real
noncomputable section
variable {n : ℕ}
def pack (n : ℕ) (x y : ℕ → ℝ) (c : Cell n) :=
  if c.2 then x (level c) else y (level c)

theorem sumPack (x y : ℕ → ℝ) (l : x 0 = 0) (r : y n = 0) :
    ∑ c : Cell n, pack n x y c = ∑ j ∈ range (n+1), (x j + y j) := by
  rw [Fintype.sum_prod_type,sum_add_distrib,sum_range_succ' x,sum_range_succ y,l,r,
    add_zero,add_zero,← Fin.sum_univ_eq_sum_range,← Fin.sum_univ_eq_sum_range,← sum_add_distrib]
  exact sum_congr rfl fun i _ => by rw [Fintype.sum_bool]; simp [pack,level]

theorem massPack (x y : ℕ → ℝ) (l : x 0 = 0) (r : y n = 0)
    (j : ℕ) (hj : j ≤ n) : levelMass (pack n x y) j = x j+y j := by
  let t := fun (z : ℕ → ℝ) k => if k=j then z k else 0
  have u := sumPack (t x) (t y) (by simp [t,l]) (n:=n) (by simp [t,r])
  apply Eq.trans _ (u.trans (by
    unfold t
    rw [sum_add_distrib,sum_ite_eq',sum_ite_eq',ite_eq_left (mem_range.mpr (by omega : j<n+1)),
      ite_eq_left (mem_range.mpr (by omega : j<n+1))]))
  apply sum_congr rfl
  intro c _
  unfold t pack
  dsimp only
  split_ifs <;> rfl

theorem gainPack (n : ℕ) (x y : ℕ → ℝ) :
    cellGain (pack n x y) = 2*∑ j ∈ range n, √(y j)*√(x (j+1)) := by
  rw [cellGain,Fintype.sum_prod_type,← Fin.sum_univ_eq_sum_range,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [Fintype.sum_bool]
  simp [flipCell,pack,level]
  ring

theorem infoPack (hn : 0 < n) (x y : ℕ → ℝ) (l : x 0 = 0) (r : y n = 0) :
    cellInfo (pack n x y) = ∑ j ∈ range (n+1), rowCost (x j) (y j) (j/(n:ℝ)) := by
  let X := fun j : ℕ => klTerm (x j) ((x j+y j)*(j/(n:ℝ)))
  let Y := fun j : ℕ => klTerm (y j) ((x j+y j)*(1-j/(n:ℝ)))
  apply Eq.trans _ (sumPack (n:=n) X Y (by simp [X,l,klTerm]) (by simp [Y,r,klTerm]))
  apply sum_congr rfl
  rintro ⟨i,b⟩ _
  rw [pooledQ,massPack x y l r _ (by unfold level; have := i.isLt; split <;> omega)]
  cases b
  · have e : ((n-i.val:ℕ):ℝ)/(n:ℝ) = 1-i.val/(n:ℝ) := by
      rw [Nat.cast_sub i.isLt.le,sub_div,div_self (by positivity : (n:ℝ) ≠ 0)]
    rw [Nat.cast_sub i.isLt.le] at e
    simp [pack,level,count,Y,e]
  · simp [pack,level,count,X]

def budgetOK (n D : ℕ) (w : Cell n → ℝ) :=
  (∀ j ≤ n, levelMass w j ≠ 0 → 2*j < n) ∧
  ∑ j ∈ range (n+1), (if levelMass w j = 0 then 0 else n.choose j) ≤ D

theorem fromCells {D : ℕ} {v : ℝ} (hn : 0 < n) (w : Cell n → ℝ)
    (ok : Coarse (budgetOK n D) v w) : ∃ s : Shell n D v, s.cost = cellInfo w := by
  let x := fun j => if h : 0 < j ∧ j ≤ n then w (⟨j-1,by omega⟩,true) else 0
  let y := fun j => if h : j < n then w (⟨j,h⟩,false) else 0
  have l : x 0 = 0 := by simp [x]
  have r : y n = 0 := by simp [y]
  have eq : w = pack n x y := by
    funext c
    rcases c with ⟨i,b⟩
    cases b <;> simp [pack,level,x,y,i.isLt]
  obtain ⟨pos,u,g,sm,bd⟩ := ok
  have mass (j) (hj : j ≤ n) : levelMass w j = x j + y j := by
    rw [eq]; exact massPack x y l r _ hj
  let s : Shell n D v := {
    base := 0
    m := n
    x := x
    y := y
    xp := fun j => by unfold x; split; exact pos _; exact le_rfl
    yp := fun j => by unfold y; split; exact pos _; exact le_rfl
    left := l
    right := r
    unit := (sumPack x y l r).symm.trans (eq ▸ u)
    gain := g.trans_eq (by rw [eq,gainPack])
    small := by intro j hj h; rw [zero_add]; exact sm j hj (by rwa [mass j hj])
    budget := by
      apply le_trans _ bd
      apply sum_le_sum
      intro j hj
      rw [zero_add,mass j (Nat.le_of_lt_succ (mem_range.mp hj))]
  }
  refine ⟨s,?_⟩
  rw [eq,infoPack hn x y l r]
  simp [Shell.cost,s]
end
end RotationMemory
end

/- Padded -/
section
namespace RotationMemory
open Finset Real
noncomputable section
variable {n D : ℕ} {v : ℝ}

theorem alignSum {R : Type} [AddCommMonoid R] (m b n : ℕ) (f g : ℕ → R)
    (before : ∀ j < b, g j = 0)
    (after : ∀ j, b+m ≤ j → g j = 0)
    (trim : ∀ j, n ≤ j → g j = 0)
    (agree : ∀ j < m, g (b+j) = f j) :
    ∑ j ∈ range n, g j = ∑ j ∈ range m, f j := by
  have eq (k : ℕ) (h : ∀ j, k ≤ j → g j = 0) (u : ℕ) (ku : k ≤ u) :
      ∑ j ∈ range k, g j = ∑ j ∈ range u, g j :=
    sum_subset (range_mono ku) (fun i _ hi => h i (not_lt.mp (mt mem_range.mpr hi)))
  rw [eq n trim (n+(b+m)) (by omega),← eq (b+m) after _ (by omega),sum_range_add,
    sum_eq_zero (s:=range b) (f:=g) (fun i hi => before i (mem_range.mp hi)),zero_add]
  exact sum_congr rfl fun j hj => agree j (mem_range.mp hj)

def pad (s : Shell n D v) (f : ℕ → ℝ) (j : ℕ) :=
  if s.base ≤ j ∧ j ≤ s.base+s.m then f (j-s.base) else 0

theorem atPad (s : Shell n D v) (f : ℕ → ℝ) (j : ℕ) (hj : j ≤ s.m) :
    pad s f (s.base+j) = f j := by simp [pad,hj]

theorem vanishPad (s : Shell n D v) (j : ℕ)
    (h : j < s.base ∨ s.base+s.m < j ∨ n ≤ 2*j) :
    pad s s.x j = 0 ∧ pad s s.y j = 0 := by
  unfold pad
  split
  · rename_i p
    have t := s.small (j-s.base) (by omega)
    have z : s.x (j-s.base)+s.y (j-s.base) = 0 := by by_contra e; have := t e; omega
    constructor <;> linarith [s.xp (j-s.base),s.yp (j-s.base)]
  · exact ⟨rfl,rfl⟩

theorem padSum {R : Type} [AddCommMonoid R] (s : Shell n D v)
    (F : ℕ → ℝ → ℝ → R) (zero : ∀ j, F j 0 0 = 0) :
    ∑ j ∈ range (n+1), F j (pad s s.x j) (pad s s.y j) =
      ∑ j ∈ range (s.m+1), F (s.base+j) (s.x j) (s.y j) := by
  have z (j) (h : j < s.base ∨ s.base+s.m < j ∨ n ≤ 2*j) :
      F j (pad s s.x j) (pad s s.y j) = 0 := by
    rw [(vanishPad s j h).1,(vanishPad s j h).2,zero]
  apply alignSum _ s.base
  · exact fun j hj => z j (by omega)
  · exact fun j hj => z j (by omega)
  · exact fun j hj => z j (by omega)
  · intro j hj
    rw [atPad _ _ _ (by omega),atPad _ _ _ (by omega)]

theorem padGain (s : Shell n D v) :
    ∑ j ∈ range n, √(pad s s.y j) * √(pad s s.x (j+1)) =
      ∑ j ∈ range s.m, √(s.y j)*√(s.x (j+1)) := by
  apply alignSum _ s.base
  · intro j hj
    rw [(vanishPad s j (by omega)).2,sqrt_zero,zero_mul]
  · intro j hj
    rw [(vanishPad s (j+1) (by omega)).1,sqrt_zero,mul_zero]
  · intro j hj
    rw [(vanishPad s j (by omega)).2,sqrt_zero,zero_mul]
  · intro j hj
    rw [atPad _ _ _ hj.le,Nat.add_assoc,atPad _ _ _ hj]

theorem toCells (hn : 0 < n) (s : Shell n D v) :
    ∃ w, Coarse (budgetOK n D) v w ∧ cellInfo w = s.cost := by
  let x := pad s s.x
  let y := pad s s.y
  have l : x 0 = 0 := by
    unfold x pad
    split <;> simp [s.left]
  have r : y n = 0 := (vanishPad s n (by omega)).2
  have nn (f : ℕ → ℝ) (h : ∀ j, 0 ≤ f j) (j : ℕ) : 0 ≤ pad s f j := by
    unfold pad; split; exact h _; exact le_rfl
  refine ⟨pack n x y,⟨?_,?_,?_,?_,?_⟩,?_⟩
  · intro c; unfold pack; split; exact nn _ s.xp _; exact nn _ s.yp _
  · rw [sumPack _ _ l r]
    exact (padSum s (fun _ a b => a+b) (by simp)).trans s.unit
  · rw [gainPack,padGain]; exact s.gain
  · intro j hj ne
    by_contra! h
    obtain ⟨a,b⟩ := vanishPad s j (by omega)
    apply ne
    rw [massPack _ _ l r j hj]; exact (congrArg₂ (·+·) a b).trans (zero_add 0)
  · apply le_trans _ s.budget
    rw [← padSum s (fun j a b => if a+b=0 then 0 else n.choose j) (by simp)]
    apply sum_le_sum
    intro j hj
    rw [massPack _ _ l r _ (Nat.le_of_lt_succ (mem_range.mp hj))]
  · rw [infoPack hn _ _ l r]
    exact padSum s (fun j a b => rowCost a b (j/(n:ℝ))) (by simp [rowCost,klTerm])

/-- Finite equivalence at every objective threshold, including the
infeasible case. The variable p is joint mass, with uniform axis. -/
theorem programIff (hn : 0 < n) (D : ℕ) (v z : ℝ) :
    (∃ p, Fine (budgetOK n D) v p ∧ fineInfo p ≤ z) ↔
    ∃ s : Shell n D v, s.cost ≤ z := by
  rw [finiteProgram hn]
  constructor
  · rintro ⟨w,h,le⟩
    obtain ⟨s,eq⟩ := fromCells hn w h
    exact ⟨s,eq.trans_le le⟩
  · rintro ⟨s,le⟩
    obtain ⟨w,h,eq⟩ := toCells hn s
    exact ⟨w,h,eq.trans_le le⟩

def listOpt (n D : ℕ) (v : ℝ) :=
  sInf {b | ∃ p, Fine (budgetOK n D) v p ∧ b = fineInfo p}

theorem sameInf (hn : 0 < n) (D : ℕ) (v : ℝ) :
    listOpt n D v = optNat n D v := by
  apply csInf_eq_csInf_of_forall_exists_le <;> intro b h
  · obtain ⟨p,f,rfl⟩ := h
    obtain ⟨s,le⟩ := (programIff hn D v _).mp ⟨p,f,le_rfl⟩
    exact ⟨_,⟨s,rfl⟩,le⟩
  · obtain ⟨s,rfl⟩ := h
    obtain ⟨p,f,le⟩ := (programIff hn D v _).mpr ⟨s,le_rfl⟩
    exact ⟨_,⟨p,f,rfl⟩,le⟩

open Filter Topology
theorem listLimit (dim : ℕ → ℕ) (a v : ℝ)
    (ha : 0 < a) (hb : a < 2⁻¹) (hv : 0 ≤ v) (hv1 : v ≤ 1)
    (pos : ∀ᶠ n in atTop, 0 < dim n)
    (rate : Tendsto (fun n => log (dim n) / (n:ℝ)) atTop (𝓝 (binEntropy a))) :
    (∀ᶠ n in atTop, ∃ p, Fine (budgetOK n (dim n)) v p) ∧
    Tendsto (fun n => listOpt n (dim n) v / log 2) atTop
      (𝓝 (binaryCost a (max a (bias v)) / log 2)) := by
  constructor
  · let z := binaryCost a (max a (bias v)) + 1
    filter_upwards [cheapBands dim a v ha hb hv hv1 pos rate z (by unfold z; linarith),
      eventually_gt_atTop 0] with n h hn
    obtain ⟨s,_⟩ := h
    obtain ⟨p,f,_⟩ := (programIff hn (dim n) v s.cost).mpr ⟨s,le_rfl⟩
    exact ⟨p,f⟩
  · apply (shellLimit dim a v ha hb hv hv1 pos rate).congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [sameInf hn]
end
end RotationMemory
end

/- Attain -/
section
namespace RotationMemory
open Filter Real Finset Topology
noncomputable section
variable {n D : ℕ} {v : ℝ}

theorem closedBudget (n D : ℕ) :
    IsClosed {w : Cell n → ℝ | budgetOK n D w} := by
  rw [isClosed_iff_frequently]
  intro w freq
  have event : ∀ᶠ u in 𝓝 w, ∀ j ∈ range (n+1), levelMass w j ≠ 0 → levelMass u j ≠ 0 := by
    apply (eventually_all_finset _).mpr
    intro j _
    by_cases h : levelMass w j = 0
    · exact Eventually.of_forall (fun _ g => (g h).elim)
    have c : Continuous (fun u : Cell n → ℝ => levelMass u j) := by
      unfold levelMass
      apply continuous_finsetSum
      intro i _
      split <;> fun_prop
    exact (c.continuousAt.eventually_ne h).mono (fun _ a _ => a)
  obtain ⟨u,⟨sm,b⟩,ok⟩ := (freq.and_eventually event).exists
  refine ⟨fun j h z => sm j h (ok j (mem_range.mpr (by omega)) z),le_trans ?_ b⟩
  apply sum_le_sum
  intro i hi
  by_cases t : levelMass w i = 0
  · simp [t]
  simp [t,ok i hi t]

theorem compactFine (n D : ℕ) (v : ℝ) :
    IsCompact {p : Joint n → ℝ | Fine (budgetOK n D) v p} := by
  have c : Continuous (fun p : Joint n → ℝ => groupMass tag p) := by
    apply continuous_pi
    intro a
    unfold groupMass
    apply continuous_finsetSum
    intro i _
    split <;> fun_prop
  have cl : IsClosed {p : Joint n → ℝ | Fine (budgetOK n D) v p} := by
    unfold Fine
    simp only [Set.ofPred_and,Set.ofPred_forall]
    refine IsClosed.inter (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i))
      (IsClosed.inter (isClosed_iInter fun i => isClosed_eq ?_ continuous_const)
      (IsClosed.inter (isClosed_iInter fun i => isClosed_le continuous_const ?_)
        ((closedBudget n D).preimage c)))
    · fun_prop
    · unfold axisGain
      fun_prop
  apply (isCompact_Icc (a:=(0 : Joint n → ℝ)) (b:=(fun _ => 1/(n:ℝ)))).of_isClosed_subset cl
  rintro p ⟨hp,unit,_⟩
  exact ⟨hp,fun a => (single_le_sum (f:=fun S => p (a.1,S)) (fun i _ => hp _) (mem_univ a.2)).trans_eq
    (unit a.1)⟩

theorem infoContinuous (n : ℕ) : Continuous (fineInfo (n:=n)) := by
  let q := fun (p : Joint n → ℝ) S => ∑ i, p (i,S)
  have eq : fineInfo (n:=n) = fun p =>
      (∑ a, p a * log (p a)) - ∑ S, (q p S * log (q p S) - q p S * log n) := by
    funext p
    unfold fineInfo klTerm
    simp only [mul_sub,sum_sub_distrib]
    congr 1
    rw [Fintype.sum_prod_type,sum_comm,← sum_sub_distrib]
    apply sum_congr rfl
    intro S _
    change (∑ i, p (i,S) * log (q p S / n)) = _
    rw [← sum_mul]
    change q p S * _ = _
    by_cases h : q p S = 0
    · simp [h]
    have nz : (n:ℝ) ≠ 0 := by
      have nt : n ≠ 0 := by
        intro z; subst n; simp [q] at h
      exact_mod_cast nt
    rw [log_div h nz,mul_sub]
  rw [eq]
  apply Continuous.sub
  · exact continuous_finsetSum _ fun i _ => continuous_mul_log.comp (continuous_apply i)
  · refine continuous_finsetSum (f:=fun S p => q p S * log (q p S) - q p S * log n) univ ?_
    intro S _
    have c : Continuous (fun p => q p S) := by unfold q; fun_prop
    exact (continuous_mul_log.comp c).sub (c.mul continuous_const)

theorem attainedProgram (hn : 0 < n) (feas : ∃ p, Fine (budgetOK n D) v p) :
    (∃ p, Fine (budgetOK n D) v p ∧ fineInfo p = listOpt n D v) ∧
    (∃ s : Shell n D v, s.cost = listOpt n D v) := by
  obtain ⟨p,hp,low⟩ := (compactFine n D v).exists_isMinOn feas (infoContinuous n).continuousOn
  have least : IsLeast {b | ∃ q, Fine (budgetOK n D) v q ∧ b = fineInfo q} (fineInfo p) :=
    ⟨⟨p,hp,rfl⟩,by rintro _ ⟨q,hq,rfl⟩; exact low hq⟩
  have e : listOpt n D v = fineInfo p := least.csInf_eq
  obtain ⟨s,h⟩ := (programIff hn D v _).mp ⟨p,hp,le_rfl⟩
  obtain ⟨q,hq,a⟩ := (programIff hn D v _).mpr ⟨s,le_rfl⟩
  exact ⟨⟨p,hp,e.symm⟩,s,(le_antisymm h ((low hq).trans a)).trans e.symm⟩
end
end RotationMemory
end

/- Loads -/
section
noncomputable section
namespace RotationMemory
open scoped MatrixOrder ComplexOrder
open Finset Matrix
variable {α ι : Type} [Fintype α] [DecidableEq α] [DecidableEq ι]
abbrev CMat (α : Type) := Matrix α α ℂ

def rootD (p : α → ℝ) : CMat α := diagonal fun a => (Real.sqrt (p a) : ℂ)
def prepare (p : α → ℝ) (B : CMat α) (z : ℝ) : Matrix α α ℂ :=
  star (rootD p) * (1 + z • B) * rootD p

omit [Fintype α] in
theorem rootAdj (p : α → ℝ) : star (rootD p) = rootD p := by
  ext a b
  by_cases h : a=b
  · subst b; simp [rootD,star_apply]
  · simp [rootD,star_apply,h,Ne.symm h]

theorem preparePos (p : α → ℝ) (B : CMat α) (lo : -(1 : CMat α) ≤ B) (hi : B ≤ 1)
    (z : ℝ) (hz : |z| ≤ 1) : 0 ≤ prepare p B z := by
  apply star_left_conjugate_nonneg
  obtain ⟨l,h⟩ := abs_le.mp hz
  have a := smul_nonneg (show 0 ≤ (1+z)/2 by linarith)
    (show 0 ≤ 1+B by simpa [add_comm] using sub_nonneg.mpr lo)
  have b := smul_nonneg (show 0 ≤ (1-z)/2 by linarith) (sub_nonneg.mpr hi)
  convert add_nonneg a b using 1
  module

theorem prepareEntry (p : α → ℝ) (B : CMat α) (z : ℝ) (a b : α) :
    prepare p B z a b = (Real.sqrt (p a) : ℂ) *
      ((if a=b then (1:ℂ) else 0) + (z:ℂ)*B a b) * Real.sqrt (p b) := by
  rw [prepare,rootAdj]
  simp [rootD,mul_diagonal,diagonal_mul,Matrix.one_apply,Complex.real_smul]

theorem prepareTrace (p : α → ℝ) (hp : ∀ a, 0 ≤ p a) (unit : ∑ a, p a = 1)
    (B : CMat α) (diag : ∀ a, B a a = 0) (z : ℝ) :
    trace (prepare p B z) = 1 := by
  unfold trace
  simp only [diag_apply,prepareEntry,diag,ite_true,mul_zero,add_zero,mul_one,
    ← sq,← Complex.ofReal_pow,Real.sq_sqrt (hp _),← Complex.ofReal_sum,unit,Complex.ofReal_one]

theorem midpoint (p : α → ℝ) (hp : ∀ a, 0 ≤ p a) (B : CMat α) (z : ℝ) :
    prepare p B z + prepare p B (-z) = (2:ℂ) • diagonal (fun a => (p a:ℂ)) := by
  ext a b
  simp only [Matrix.add_apply,prepareEntry,Matrix.smul_apply,smul_eq_mul,diagonal_apply,Complex.ofReal_neg]
  by_cases e : a=b
  · subst b
    rw [ite_eq_left rfl,ite_eq_left rfl]
    have h : (Real.sqrt (p a):ℂ)^2 = p a := by rw [← Complex.ofReal_pow,Real.sq_sqrt (hp _)]
    linear_combination 2*h
  · rw [ite_eq_right e,ite_eq_right e]
    ring

def affinity (edge : α → α → ℝ) (p : α → ℝ) :=
  ∑ a, ∑ b, Real.sqrt (p a) * edge a b * Real.sqrt (p b)

theorem readPrepared (p : α → ℝ) (B C : CMat α) (diag : ∀ a, C a a = 0)
    (edge : α → α → ℝ) (e : ∀ a b, B a b * C b a = (edge a b : ℂ)) (z : ℝ) :
    trace (prepare p B z * C) = (z:ℂ) * affinity edge p := by
  simp only [trace,diag_apply,Matrix.mul_apply,affinity,Complex.ofReal_sum,
    Complex.ofReal_mul,Finset.mul_sum]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro b _
  rw [prepareEntry,← e]
  by_cases ab : a=b
  · subst b; simp [diag]
  · rw [ite_eq_right ab]; ring

variable [Fintype ι]
theorem signedLoads {W : Type}
    (B : ι → CMat α) (lo : ∀ i, -(1:CMat α) ≤ B i) (hi : ∀ i, B i ≤ 1)
    (diag : ∀ i a, B i a a = 0) (edge : ι → α → α → ℝ)
    (prod : ∀ i j a b, B i a b * B j b a = if j=i then (edge i a b:ℂ) else 0)
    (v : ℝ) (hv : 0 < v) (p : ι → α → ℝ) (hp : ∀ i a, 0 ≤ p i a)
    (unit : ∀ i, ∑ a, p i a = 1) (gain : ∀ i, v ≤ affinity (edge i) (p i))
    (R : W → ι → ℝ) (D : W → CMat α)
    (cov : ∀ w, D w = ∑ j, (R w j : ℂ) • B j) :
    ∃ ρ : ι → ℝ → CMat α, (∀ i, ρ i 1 + ρ i (-1) =
      (2:ℂ) • diagonal (fun a => (p i a:ℂ))) ∧
      ∀ i s, |s| = 1 → 0 ≤ ρ i s ∧ trace (ρ i s) = 1 ∧
        ∀ w, trace (ρ i s * D w) = ((s*v*R w i:ℝ):ℂ) := by
  let A := fun i => affinity (edge i) (p i)
  let η := fun i => v / A i
  have pos (i) : 0 < A i := hv.trans_le (gain i)
  refine ⟨fun i s => prepare (p i) (B i) (s*η i),?_,?_⟩
  · intro i
    simpa using midpoint (p i) (hp i) (B i) (η i)
  intro i s hs
  have bd : |s*η i| ≤ 1 := by
    rw [abs_mul,hs,one_mul,abs_of_pos (div_pos hv (pos i)),div_le_iff₀ (pos i),one_mul]
    exact gain i
  refine ⟨preparePos _ _ (lo i) (hi i) _ bd,prepareTrace _ (hp i) (unit i) _ (diag i) _,?_⟩
  intro w
  rw [cov,Finset.mul_sum,Matrix.trace_sum,sum_eq_single i]
  · rw [Matrix.mul_smul,Matrix.trace_smul,smul_eq_mul,
        readPrepared _ _ _ (diag i) (edge i) (by intro a b; simpa using prod i i a b)]
    change (R w i:ℂ) * (↑(s * (v / A i)) * ↑(A i)) = _
    rw [← Complex.ofReal_mul,← Complex.ofReal_mul,mul_assoc s,div_mul_cancel₀ _ (pos i).ne']
    rw [mul_comm (R w i)]
  · intro j _ ne
    rw [Matrix.mul_smul,Matrix.trace_smul,readPrepared _ _ _ (diag j) (fun _ _ => 0)
      (by intro a b; simpa [ne] using prod i j a b)]
    simp [affinity]
  · simp
end RotationMemory
end 
end

/- Flip -/
section
namespace RotationMemory
open Matrix Finset
open scoped MatrixOrder ComplexOrder
noncomputable section
variable {α β ι : Type} [DecidableEq β]
structure Flips (ι β : Type) where
  t : ι → β → β
  rev : ∀ i a, t i (t i a) = a
  move : ∀ i a, t i a ≠ a
  separate : ∀ a, Function.Injective (fun i => t i a)
  sign : ι → β → ℂ
  realSign : ∀ i a, star (sign i a) = sign i a
  pair : ∀ i a, sign i (t i a) = sign i a
  square : ∀ i a, sign i a * sign i a = 1

variable (F : Flips ι β)
def Flips.full (i : ι) : CMat β := Matrix.of fun a b =>
  if F.t i a = b then F.sign i a else 0

def Flips.cut (e : α → β) (i : ι) : CMat α := (F.full i).submatrix e e
def Flips.edge (e : α → β) (i : ι) (a b : α) : ℝ := if F.t i (e a) = e b then 1 else 0

theorem Flips.self (i : ι) : star (F.full i) = F.full i := by
  ext a b
  rw [Matrix.star_apply]
  by_cases h : F.t i a = b
  · subst b; simp [full,F.rev,F.pair,F.realSign]
  · have k : F.t i b ≠ a := fun e => h (by rw [← e,F.rev])
    simp [full,h,k]

theorem Flips.product [DecidableEq ι] (e : α → β) (i j : ι) (a b : α) :
    F.cut e i a b * F.cut e j b a = if j=i then (F.edge e i a b:ℂ) else 0 := by
  by_cases h : F.t i (e a) = e b
  · by_cases q : j=i
    · subst j
      simp [cut,edge,full,← h,F.pair,F.rev,F.square]
    · have w : F.t j (e b) ≠ e a := by
        intro w
        apply q
        apply F.separate (e b)
        exact w.trans (by simp only [← h,F.rev])
      simp [q,cut,full,w]
  · simp [cut,edge,full,h]

variable [Fintype β]
theorem Flips.involution (i : ι) : F.full i * F.full i = 1 := by
  ext a b
  rw [Matrix.mul_apply,sum_eq_single (F.t i a)]
  · by_cases h : a=b
    · subst b; simp [full,F.rev,F.pair,F.square]
    · simp [full,F.rev,h]
  · intro k _ ne
    simp [full,Ne.symm ne]
  · simp

theorem reflectionPositive (A : CMat β) (h : star A = A) (inv : A*A = 1) :
    0 ≤ (1:CMat β)+A := by
  have t := smul_nonneg (show (0:ℝ) ≤ 1/2 by norm_num) (star_mul_self_nonneg (1+A))
  rw [star_add,star_one,h,add_mul,one_mul,mul_add,mul_one,inv] at t
  convert t using 1
  module

theorem Flips.bounds [DecidableEq α] (e : α ↪ β) (i : ι) :
    -(1:CMat α) ≤ F.cut e i ∧ F.cut e i ≤ 1 := by
  have l := (nonneg_iff_posSemidef.mp (reflectionPositive _ (F.self i) (F.involution i))).submatrix e
  have r := (nonneg_iff_posSemidef.mp (reflectionPositive (-(F.full i))
    (by rw [star_neg,F.self]) (by rw [neg_mul_neg,F.involution]))).submatrix e
  have one : (1:CMat β).submatrix e e = 1 := submatrix_one e e.injective
  rw [← nonneg_iff_posSemidef,submatrix_add] at l r
  change 0 ≤ (1:CMat β).submatrix e e + F.cut e i at l
  change 0 ≤ (1:CMat β).submatrix e e + -F.cut e i at r
  rw [one] at l r
  constructor
  · apply sub_nonneg.mp
    simpa [add_comm] using l
  · exact sub_nonneg.mp (by simpa [sub_eq_add_neg] using r)

variable {L : Type} [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]

def runU (U : L → CMat α) : List L → CMat α
  | [] => 1
  | l :: w => U l * runU U w

def runRow (A : L → ι → ι → ℝ) (i : ι) : List L → ι → ℝ
  | [] => fun j => if i=j then 1 else 0
  | l :: w => fun j => ∑ k, A l i k * runRow A k w j

theorem iterateRow (U : L → CMat α) (A : L → ι → ι → ℝ) (B : ι → CMat α)
    (letter : ∀ l i, star (U l)*B i*U l = ∑ k, (A l i k:ℂ) • B k)
    (w : List L) (i : ι) :
    star (runU U w)*B i*runU U w = ∑ j, (runRow A i w j:ℂ) • B j := by
  induction w generalizing i with
  | nil =>
    simp [runU,runRow,ite_smul]
  | cons l w ih =>
    rw [runU,star_mul,mul_assoc (star _) (star _),mul_assoc,
      ← mul_assoc (star (U l)*B i),letter]
    simp only [Matrix.sum_mul,Matrix.mul_sum,Matrix.smul_mul,Matrix.mul_smul,
      ← mul_assoc (star (runU U w)),ih,Finset.smul_sum,smul_smul,runRow,
      Complex.ofReal_sum,Complex.ofReal_mul,Finset.sum_smul]
    rw [sum_comm]

theorem Flips.machine (e : α ↪ β) (U : L → CMat α) (A : L → ι → ι → ℝ)
    (unitary : ∀ l, star (U l)*U l = 1)
    (letter : ∀ l i, star (U l)*F.cut e i*U l = ∑ k, (A l i k:ℂ) • F.cut e k)
    (v : ℝ) (hv : 0 < v) (p : ι → α → ℝ) (hp : ∀ i a, 0 ≤ p i a)
    (unit : ∀ i, ∑ a, p i a = 1) (gain : ∀ i, v ≤ affinity (F.edge e i) (p i))
    (o : ι) :
    (∀ w, star (runU U w)*runU U w = 1) ∧
    (-(1:CMat α) ≤ F.cut e o ∧ F.cut e o ≤ 1) ∧
    ∃ ρ : ι → ℝ → CMat α, (∀ i, ρ i 1 + ρ i (-1) =
      (2:ℂ) • diagonal (fun a => (p i a:ℂ))) ∧
      ∀ i s, |s| = 1 → 0 ≤ ρ i s ∧ trace (ρ i s) = 1 ∧
        ∀ w, trace (runU U w * ρ i s * star (runU U w) * F.cut e o) =
          ((s*v*runRow A o w i:ℝ):ℂ) := by
  refine ⟨?_, F.bounds e o,?_⟩
  · intro w
    induction w with
    | nil => simp [runU]
    | cons l w ih =>
      rw [runU,star_mul,mul_assoc,← mul_assoc (star (U l)),unitary,one_mul,ih]
  obtain ⟨ρ,mid,t⟩ := signedLoads (F.cut e) (fun i => (F.bounds e i).1)
    (fun i => (F.bounds e i).2) (by intro i a; simp [cut,full,F.move])
    (F.edge e) (F.product e) v hv p hp unit gain (runRow A o)
    (fun w => star (runU U w)*F.cut e o*runU U w) (fun w => iterateRow U A _ letter w o)
  refine ⟨ρ,mid,fun i s h => ⟨(t i s h).1,(t i s h).2.1,?_⟩⟩
  intro w
  rw [mul_assoc,mul_assoc,trace_mul_comm]
  simpa only [mul_assoc] using (t i s h).2.2 w
end
end RotationMemory
end

/- Subsets -/
section
namespace RotationMemory
open Real Finset
noncomputable section
variable {n D : ℕ} {v : ℝ}

def switch (i : Fin n) (S : Finset (Fin n)) := (togglePair (i,S)).2
theorem switchMem (i j : Fin n) (S : Finset (Fin n)) :
    j ∈ switch i S ↔ if j=i then j ∉ S else j ∈ S := by
  by_cases h : i ∈ S <;> by_cases k : j=i <;> simp [switch,togglePair,h,k]

def phase (i : Fin n) (S : Finset (Fin n)) : ℂ :=
  (-1:ℂ)^(S.filter (· < i)).card

def wedge (n : ℕ) : Flips (Fin n) (Finset (Fin n)) where
  t := switch
  rev := fun i S => congrArg Prod.snd (toggleTwice (i,S))
  move := by
    intro i S h
    have t := switchMem i i S
    rw [h] at t
    simp at t
  separate := by
    intro S i j eq
    by_contra ne
    have t := switchMem i i S
    change switch i S = switch j S at eq
    rw [eq,switchMem] at t
    simp [ne] at t
  sign := phase
  realSign := by intro i a; simp [phase]
  pair := by
    intro i S
    have e : (switch i S).filter (· < i) = S.filter (· < i) := by
      ext j
      by_cases h : j=i <;> simp [switchMem,h]
    unfold phase
    rw [e]
  square := by intro i a; unfold phase; rw [← mul_pow]; simp

def active (p : Joint n → ℝ) :=
  (univ : Finset (Finset (Fin n))).filter fun S => levelMass (groupMass tag p) S.card ≠ 0

theorem activeCost (p : Joint n → ℝ) (h : Fine (budgetOK n D) v p) :
    (active p).card ≤ D := by
  have map : Set.MapsTo (fun S : Finset (Fin n) => S.card) (active p : Set (Finset (Fin n))) (range (n+1) : Set ℕ) := by
    intro S _
    exact mem_range.mpr (Nat.lt_succ_of_le (by simpa using card_le_univ S))
  rw [card_eq_sum_card_fiberwise map]
  apply le_trans _ h.2.2.2.2
  apply sum_le_sum
  intro j _
  split
  · rename_i e
    apply Nat.le_zero.mpr
    apply card_eq_zero.mpr
    exact eq_empty_of_forall_notMem fun S hs =>
      (mem_filter.mp (mem_filter.mp hs).1).2 (by rw [(mem_filter.mp hs).2]; exact e)
  · have le : ((active p).filter (fun S => S.card = j)) ⊆
        powersetCard j (univ : Finset (Fin n)) :=
      fun S hS => mem_powersetCard.mpr ⟨subset_univ _,(mem_filter.mp hS).2⟩
    simpa using card_le_card le

theorem zeroOutside (p : Joint n → ℝ) (hp : ∀ a, 0 ≤ p a) (i : Fin n) (S : Finset (Fin n))
    (h : S ∉ active p) : p (i,S) = 0 := by
  simp only [active,mem_filter,mem_univ,true_and,not_not,layerMass] at h
  apply le_antisymm _ (hp _)
  apply le_trans (single_le_sum (f:=fun j => p (j,S)) (fun _ _ => hp _) (mem_univ i))
  have b := single_le_sum (f:=fun T : Finset (Fin n) =>
    if T.card = S.card then ∑ j, p (j,T) else 0)
    (fun _ _ => by split; exact sum_nonneg (fun _ _ => hp _); exact le_rfl) (mem_univ S)
  simpa using b.trans_eq h

theorem sumActive (p : Joint n → ℝ) (hp : ∀ a, 0 ≤ p a) (i : Fin n)
    (f : Finset (Fin n) → ℝ) (z : ∀ S, p (i,S) = 0 → f S = 0) :
    ∑ S : ↥(active p), f S.val = ∑ S, f S := by
  rw [← sum_subtype (active p) (p:=fun x => x ∈ active p) (fun _ => Iff.rfl) f]
  exact sum_subset (subset_univ _) fun S _ h => z S (zeroOutside p hp i S h)

def includeSet (p : Joint n → ℝ) : ↥(active p) ↪ Finset (Fin n) :=
  Function.Embedding.subtype _
def conditional (p : Joint n → ℝ) (i : Fin n) (S : ↥(active p)) := n*p (i,S.val)

theorem activeGain (p : Joint n → ℝ) (hp : ∀ a, 0 ≤ p a) (i : Fin n) :
    affinity ((wedge n).edge (includeSet p) i) (conditional p i) = n*axisGain p i := by
  have row (S : ↥(active p)) :
      (∑ T : ↥(active p), √(conditional p i S)* (wedge n).edge (includeSet p) i S T *
        √(conditional p i T)) = n * (√(p (i,S.val))*√(p (i,switch i S.val))) := by
    let f := fun T => √(n*p (i,S.val))*(if switch i S.val = T then (1:ℝ) else 0)*√(n*p (i,T))
    change ∑ T : ↥(active p), f T.val = _
    rw [sumActive p hp i f (by intro T h; simp [f,h]),sum_eq_single_of_mem
      (switch i S.val) (mem_univ _)]
    · unfold f
      rw [ite_eq_left rfl,mul_one,sqrt_mul (by positivity),sqrt_mul (by positivity),
        mul_mul_mul_comm,← sq,sq_sqrt (by positivity)]
    · intro T _ ne; simp [f,Ne.symm ne]
  unfold affinity
  simp_rw [row]
  rw [← mul_sum]
  exact congrArg (fun a : ℝ => n*a) (sumActive p hp i
    (fun S => √(p (i,S))*√(p (i,switch i S))) (by intro S h; simp [h]))
end
end RotationMemory
end

/- Readable -/
section
namespace RotationMemory
open Finset Real Matrix
open scoped MatrixOrder ComplexOrder
noncomputable section
variable {n : ℕ} {Y : Type} [Fintype Y]

def information (a : Fin n → Y → ℝ) :=
  ∑ i, ∑ y, klTerm (a i y) ((∑ j, a j y)/n)

theorem dataProcessing (hn : 0 < n) (p : Joint n → ℝ) (hp : ∀ a, 0 ≤ p a)
    (K : Finset (Fin n) → Y → ℝ) (nn : ∀ a y, 0 ≤ K a y) (total : ∀ a, ∑ y, K a y = 1) :
    information (fun i y => ∑ S, p (i,S)*K S y) ≤ fineInfo p := by
  unfold information fineInfo
  rw [Fintype.sum_prod_type]
  apply sum_le_sum
  intro i _
  calc
    _ ≤ ∑ y, ∑ S, klTerm (p (i,S)) (productMass p (i,S)) * K S y := by
      apply sum_le_sum
      intro y _
      have eq : (∑ j, ∑ S, p (j,S) * K S y) / n =
          ∑ S, productMass p (i,S) * K S y := by
        rw [sum_comm,sum_div]
        apply sum_congr rfl
        intro S _
        simp only [productMass,← sum_mul,div_mul_eq_mul_div]
      rw [eq]
      apply (logSumBound _ _ (fun a => mul_nonneg (hp _) (nn _ _))
        (fun a => mul_nonneg (positiveQ hn p hp _).1 (nn _ _)) ?_).trans
      · apply sum_le_sum
        intro S _
        by_cases z : K S y = 0
        · simp [z,klTerm]
        by_cases e : p (i,S) = 0
        · simp [e,klTerm]
        have q := mt (positiveQ hn p hp (i,S)).2 e
        unfold klTerm
        rw [log_mul e z,log_mul q z]
        exact le_of_eq (by ring)
      · intro a h
        rcases mul_eq_zero.mp h with h|h
        · rw [(positiveQ hn p hp _).2 h,zero_mul]
        · rw [h,mul_zero]
    _ = _ := by rw [sum_comm]; simp_rw [← Finset.mul_sum,total,mul_one]

def diagLoad (p : Joint n → ℝ) (i : Fin n) : CMat ↥(active p) :=
  diagonal fun S => (conditional p i S:ℂ)

def measured {α : Type} [Fintype α] (ρ : Fin n → CMat α) (M : Y → CMat α) :=
  fun (i : Fin n) y => (trace (M y * ρ i)).re / n

theorem measurementLaw [Nonempty Y] [DecidableEq Y] (hn : 0 < n) (p : Joint n → ℝ) (hp : ∀ a, 0 ≤ p a)
    (M : Y → CMat ↥(active p)) (pos : ∀ y, 0 ≤ M y) (total : ∑ y, M y = 1) :
    information (measured (diagLoad p) M) ≤ fineInfo p := by
  obtain ⟨y0⟩ := (inferInstance : Nonempty Y)
  let K := fun S y => if e : S ∈ active p then (M y ⟨S,e⟩ ⟨S,e⟩).re else
      if y=y0 then 1 else 0
  have ne (S y) : 0 ≤ K S y := by
    unfold K
    split
    · exact (Complex.nonneg_iff.mp (nonneg_iff_posSemidef.mp (pos y)).diag_nonneg).1
    · split <;> norm_num
  have one (S) : ∑ y, K S y = 1 := by
    by_cases e : S ∈ active p
    · have k := congrArg (fun B => (B ⟨S,e⟩ ⟨S,e⟩).re) total
      simpa [K,e,Matrix.sum_apply,Complex.re_sum] using k
    · simp [K,e]
  have law : measured (diagLoad p) M = fun i y => ∑ S, p (i,S)*K S y := by
    funext i y
    rw [← sumActive p hp i (fun S => p (i,S)*K S y) (by intro S z; simp [z])]
    simp only [measured,diagLoad,trace,diag_apply,Matrix.mul_diagonal,Complex.re_sum,sum_div]
    apply sum_congr rfl
    intro S _
    simp [conditional,K,S.property,Complex.mul_re]
    field_simp
  rw [law]
  exact dataProcessing hn p hp K ne one
theorem basisLaw (hn : 0 < n) (p : Joint n → ℝ) (hp : ∀ a, 0 ≤ p a) :
    ∃ M : Finset (Fin n) → CMat ↥(active p), (∀ y, 0 ≤ M y) ∧ ∑ y, M y = 1 ∧
      measured (diagLoad p) M = (fun i S => p (i,S)) ∧
      information (measured (diagLoad p) M) = fineInfo p := by
  let M := fun y => diagonal fun a : ↥(active p) => if a.val=y then (1:ℂ) else 0
  have law : measured (diagLoad p) M = fun i S => p (i,S) := by
    funext i y
    simp only [measured,diagLoad,trace,diag_apply,Matrix.mul_diagonal,Complex.re_sum,sum_div]
    let f := fun S => if S=y then p (i,S) else 0
    have eq : ∑ S : ↥(active p), f S.val = p (i,y) := by
      rw [sumActive p hp i f (by intro S z; simp [f,z])]
      simp [f]
    refine Eq.trans ?_ eq
    apply sum_congr rfl
    intro S _
    by_cases e : S.val=y
    · simp [M,conditional,f,e]; field_simp
    · simp [M,f,e]
  refine ⟨M,?_,?_,law,?_⟩
  · intro y
    apply nonneg_iff_posSemidef.mpr
    apply PosSemidef.diagonal
    intro a
    simp only [Pi.zero_apply]
    split <;> simp
  · ext a b
    simp [M,Matrix.sum_apply,Matrix.diagonal_apply,Matrix.one_apply]
  · rw [law,fineInfo,Fintype.sum_prod_type]; rfl

theorem realize {D : ℕ} {L : Type} (p : Joint n → ℝ) (v : ℝ) (hv : 0 < v)
    (h : Fine (budgetOK n D) v p) (o : Fin n)
    (U : L → CMat ↥(active p)) (A : L → Fin n → Fin n → ℝ)
    (unitary : ∀ l, star (U l)*U l = 1)
    (letter : ∀ l i, star (U l)*(wedge n).cut (includeSet p) i*U l =
      ∑ k, (A l i k:ℂ) • (wedge n).cut (includeSet p) k) :
    (active p).card ≤ D ∧ (∀ w, star (runU U w)*runU U w = 1) ∧
    ∃ B : CMat ↥(active p), (-1 ≤ B ∧ B ≤ 1) ∧
    ∃ ρ : Fin n → ℝ → CMat ↥(active p), (∀ i, ρ i 1 + ρ i (-1) =
      (2:ℂ) • diagLoad p i) ∧
      ∀ i s, |s| = 1 → 0 ≤ ρ i s ∧ trace (ρ i s) = 1 ∧
        ∀ w, trace (runU U w * ρ i s * star (runU U w) * B) =
          ((s*v*runRow A o w i:ℝ):ℂ) := by
  have hn : 0 < n := Nat.zero_lt_of_lt o.isLt
  have unit (i) : ∑ S, conditional p i S = 1 := by
    unfold conditional
    rw [← Finset.mul_sum,sumActive p h.1 i (fun S => p (i,S)) (by simp),h.2.1]
    field_simp
  have gain (i) : v ≤ affinity ((wedge n).edge (includeSet p) i) (conditional p i) := by
    rw [activeGain p h.1 i,mul_comm]
    exact (div_le_iff₀ (by positivity : (0:ℝ)<n)).mp (h.2.2.1 i)
  obtain ⟨u,b,t⟩ := (wedge n).machine (includeSet p) U A unitary letter v hv
    (conditional p) (fun i a => mul_nonneg (by positivity) (h.1 _)) unit gain o
  exact ⟨activeCost p h,u,_,b,t⟩

theorem measuredLower {D : ℕ} {v : ℝ} (hn : 0 < n)
    (p : Fin n → Finset (Fin n) → ℝ) (pos : ∀ i S, 0 ≤ p i S)
    (law : ∀ i, (∑ S, p i S) = 1 ∧ v ≤ ∑ S, √(p i S)*√(p i (switch i S)))
    (L : Finset ℕ) (small : ∀ j ∈ L, 2*j < n)
    (budget : ∑ j ∈ L, n.choose j ≤ D) (support : ∀ i S, S.card ∉ L → p i S = 0) :
    ∃ s : Shell n D v, s.cost ≤ information (fun i S => p i S/n) := by
  let q : Joint n → ℝ := fun a => p a.1 a.2/n
  have mem (j) (h : levelMass (groupMass tag q) j ≠ 0) : j ∈ L := by
    by_contra e
    apply h
    rw [layerMass]
    apply sum_eq_zero
    intro S _
    split
    · rename_i eq
      exact sum_eq_zero (fun i _ => by simp [q,support i S (by rwa [eq])])
    · rfl
  apply (programIff hn D v _).mp
  refine ⟨q,⟨fun a => div_nonneg (pos _ _) (by positivity),?_,?_,?_,?_⟩,?_⟩
  · intro i
    simp only [q,← sum_div,(law i).1]
  · intro i
    apply le_trans (div_le_div_of_nonneg_right (law i).2 (by positivity : 0 ≤ (n:ℝ)))
    rw [sum_div]
    apply le_of_eq
    apply sum_congr rfl
    intro S _
    change _ = √(p i S/n)*√(p i (switch i S)/n)
    rw [sqrt_div (pos _ _),sqrt_div (pos _ _),div_mul_div_comm,← sq,sq_sqrt (by positivity)]
  · exact fun j _ e => small j (mem j e)
  · apply le_trans _ budget
    simp_rw [← ite_not (levelMass (groupMass tag q) _ = 0)]
    rw [← sum_filter]
    exact sum_le_sum_of_subset_of_nonneg (fun j hj => mem j (mem_filter.mp hj).2) (by intros; omega)
  · rw [fineInfo,Fintype.sum_prod_type]
    exact le_rfl
end
end RotationMemory
end

/- CAR -/
section
namespace RotationMemory
open Finset Matrix
noncomputable section
variable {n : ℕ}
abbrev Lab (n : ℕ) := Finset (Fin n)
def C (i : Fin n) := (wedge n).full i
def zed (i : Fin n) (S : Lab n) : ℂ := if i ∈ S then -1 else 1
def Z (i : Fin n) : CMat (Lab n) := diagonal (zed i)
def F (i : Fin n) := C i * Z i

theorem phaseStep (i j : Fin n) (S : Lab n) :
    phase j (switch i S) = if i<j then -phase j S else phase j S := by
  unfold phase
  by_cases lt : i<j
  · rw [ite_eq_left lt]
    by_cases h : i ∈ S
    · have e : S.filter (· < j) = insert i ((switch i S).filter (· < j)) := by
        ext k
        by_cases a : k=i <;> simp [switchMem,a,h,lt]
      rw [e,card_insert_of_notMem (by simp [switchMem,h]),pow_succ]
      ring
    · have e : (switch i S).filter (· < j) = insert i (S.filter (· < j)) := by
        ext k
        by_cases a : k=i <;> simp [switchMem,a,h,lt]
      rw [e,card_insert_of_notMem (by simp [h]),pow_succ]
      ring
  · have e : (switch i S).filter (· < j) = S.filter (· < j) := by
      ext k
      by_cases a : k=i <;> simp [switchMem,a,lt]
    rw [e,ite_eq_right lt]

theorem ccEntry (i j : Fin n) (S T : Lab n) :
    (C i * C j) S T = if switch j (switch i S) = T then
      phase i S * phase j (switch i S) else 0 := by
  rw [Matrix.mul_apply,sum_eq_single_of_mem (switch i S) (mem_univ _)]
  · simp [C,Flips.full,wedge]; by_cases h : switch j (switch i S) = T <;> simp [h]
  · intro k _ h
    simp [C,Flips.full,wedge,Ne.symm h]

theorem cc (i j : Fin n) (h : i ≠ j) : C i * C j = -(C j * C i) := by
  ext S T
  have e : switch j (switch i S) = switch i (switch j S) := by
    ext k
    by_cases a : k=i <;> by_cases b : k=j <;> simp [switchMem,a,b,h,h.symm]
  rw [Matrix.neg_apply,ccEntry,ccEntry,e,phaseStep,phaseStep]
  split
  · rcases lt_or_gt_of_ne h with l|l <;> simp [l,not_lt_of_ge l.le,mul_comm]
  · simp

theorem zz (i j : Fin n) : Z i * Z j = Z j * Z i := by
  ext S T
  by_cases e : S=T <;> simp [Z,mul_comm,e]

theorem zsq (i : Fin n) : Z i * Z i = 1 := by
  ext S T
  by_cases e : S=T <;> by_cases a : i ∈ T <;> simp [Z,Matrix.one_apply,zed,e,a]

theorem zc (i j : Fin n) :
    Z i * C j = if i=j then -(C j * Z i) else C j * Z i := by
  ext S T
  by_cases e : switch j S = T
  · subst T
    by_cases h : i=j <;> simp [Z,C,Flips.full,wedge,zed,switchMem,h,mul_comm]
    split <;> simp_all
  · by_cases h : i=j <;> simp_all [Z,C,Flips.full,wedge]

theorem csq (i : Fin n) : C i*C i = 1 := (wedge n).involution i
theorem cadj (i : Fin n) : star (C i) = C i := (wedge n).self i
theorem fadj (i : Fin n) : star (F i) = - F i := by
  have a : star (Z i) = Z i := by
    ext S T
    by_cases h : S=T <;> simp [Z,Matrix.star_apply,zed,h,Ne.symm]; split <;> simp_all
  rw [F,star_mul,a,cadj,zc,ite_eq_left rfl]
theorem cf (i j : Fin n) : C i*F j = -(F j*C i) := by
  unfold F
  rw [mul_assoc (C j),zc]
  by_cases h : j=i
  · subst j; simp
  · rw [ite_eq_right h,← mul_assoc,cc i j (Ne.symm h),neg_mul,mul_assoc]
theorem ff (i j : Fin n) (h : i ≠ j) : F i*F j = -(F j*F i) := by
  have a : Z i * F j = F j * Z i := by
    rw [F,← mul_assoc,zc,ite_eq_right h,mul_assoc,zz,mul_assoc]
  change (C i*Z i)*F j = -(F j*(C i*Z i))
  rw [mul_assoc,a,← mul_assoc,cf,neg_mul,mul_assoc]
theorem fsq (i : Fin n) : F i * F i = -1 := by
  unfold F
  rw [mul_assoc,← mul_assoc (Z i),zc,ite_eq_left rfl,neg_mul,mul_assoc, zsq,mul_one,mul_neg,csq]
end
end RotationMemory
end

/- VectorCAR -/
section
namespace RotationMemory
open Finset Matrix
noncomputable section
variable {n : ℕ} {α : Type} [Fintype α] [DecidableEq α]
abbrev Vec (n : ℕ) := EuclideanSpace ℝ (Fin n)

def mix (G : Fin n → CMat α) : Vec n →ₗ[ℝ] CMat α where
  toFun x := ∑ i, x i • G i
  map_add' := by intros; simp [add_smul,sum_add_distrib]
  map_smul' := by intros; simp [mul_smul,Finset.smul_sum]

theorem polar (G : Fin n → CMat α) (B : CMat α) (diag : ∀ i, G i*G i = B)
    (anti : ∀ i j, i ≠ j → G i*G j = -(G j*G i)) (x y : Vec n) :
    mix G x * mix G y + mix G y * mix G x = (2 * inner ℝ x y) • B := by
  have step (i : Fin n) : G i * mix G y + mix G y * G i = (2*y i) • B := by
    simp only [mix,LinearMap.coe_mk,AddHom.coe_mk,Finset.mul_sum,Finset.sum_mul,
      mul_smul_comm,smul_mul_assoc,← sum_add_distrib]
    rw [sum_eq_single_of_mem i (mem_univ i)]
    · rw [diag,two_mul,add_smul]
    · intro j _ ne
      rw [anti j i ne,smul_neg,add_neg_cancel]
  change (∑ i, x i • G i)*mix G y + mix G y*(∑ i, x i • G i) = _
  rw [Finset.sum_mul,Finset.mul_sum,← sum_add_distrib,PiLp.inner_apply,Finset.mul_sum,
      Finset.sum_smul]
  apply sum_congr rfl
  intro i _
  rw [smul_mul_assoc,mul_smul_comm,← smul_add,step,smul_smul,Real.inner_apply]
  congr 1
  ring

theorem mixSq (G : Fin n → CMat α) (B : CMat α) (diag : ∀ i, G i*G i = B)
    (anti : ∀ i j, i ≠ j → G i*G j = -(G j*G i)) (x : Vec n) (hx : ‖x‖ = 1) :
    mix G x * mix G x = B := by
  have h := polar G B diag anti x x
  rw [real_inner_self_eq_norm_sq,hx,one_pow,mul_one,two_smul] at h
  exact (smul_right_injective _ (show (2:ℝ) ≠ 0 by norm_num)) (by simpa only [two_smul] using h)

theorem mixCF (x y : Vec n) : mix C x * mix F y = -(mix F y * mix C x) := by
  change (∑ i, x i • C i)*mix F y = -(mix F y * (∑ i, x i • C i))
  rw [Finset.sum_mul,Finset.mul_sum,← Finset.sum_neg_distrib]
  apply sum_congr rfl
  intro i _
  simp only [mix,LinearMap.coe_mk,AddHom.coe_mk,Finset.mul_sum,Finset.sum_mul,
    mul_smul_comm,smul_mul_assoc,cf,smul_neg,Finset.sum_neg_distrib,Finset.smul_sum,smul_comm (x i)]

def house (x : Vec n) := mix C x * mix F x

theorem houseAdj (x : Vec n) : star (house x) = house x := by
  rw [house,star_mul]
  have a : star (mix C x) = mix C x := by simp [mix,star_sum,cadj]
  have b : star (mix F x) = -mix F x := by simp [mix,star_sum,fadj,Finset.sum_neg_distrib]
  rw [a,b,neg_mul,← mixCF]

theorem houseSq (x : Vec n) (h : ‖x‖ = 1) : house x*house x = 1 := by
  unfold house
  rw [← mul_assoc,mul_assoc (mix C x),show mix F x*mix C x = -(mix C x*mix F x) by
    rw [mixCF,neg_neg],mul_neg,← mul_assoc,mixSq C 1 csq cc x h,one_mul,
    neg_mul,mixSq F (-1) fsq ff x h,neg_neg]

theorem houseAction (x : Vec n) (h : ‖x‖ = 1) (y : Vec n) :
    star (house x) * mix C y * house x =
    mix C (y - (2 * inner ℝ x y) • x) := by
  have p := polar C 1 csq cc x y
  rw [houseAdj,house,mul_assoc (mix C x) (mix F x) (mix C y),
      show mix F x*mix C y = -(mix C y*mix F x) by rw [mixCF,neg_neg],
      mul_neg,← mul_assoc (mix C x) (mix C y),neg_mul,mul_assoc (mix C x * mix C y),
      show mix F x * (mix C x * mix F x) = mix C x by
        rw [← mul_assoc,show mix F x*mix C x = -(mix C x*mix F x) by rw [mixCF,neg_neg],
          neg_mul,mul_assoc,mixSq F (-1) fsq ff x h,mul_neg,mul_one,neg_neg],
      eq_sub_of_add_eq p,sub_mul,smul_mul_assoc,one_mul,mul_assoc,mixSq C 1 csq cc x h,
      mul_one,neg_sub,map_sub,map_smul]
end
end RotationMemory
end

/- Degrees -/
section
namespace RotationMemory
open Finset Matrix
noncomputable section
variable {n : ℕ}

def number (n : ℕ) : CMat (Lab n) := diagonal fun S => (S.card:ℂ)

theorem countC (i : Fin n) : number n*C i - C i*number n = F i := by
  ext S T
  simp only [number,F,Z,Matrix.sub_apply,diagonal_mul,mul_diagonal]
  by_cases e : switch i S = T
  · subst T
    have b : (S.card:ℂ) - ((switch i S).card:ℂ) = zed i (switch i S) := by
      by_cases h : i ∈ S
      · have t := card_erase_add_one h
        simp [zed,switch,togglePair,h]
        exact sub_eq_iff_eq_add.mpr (by rw [add_comm]; norm_cast; omega)
      · simp [zed,switch,togglePair,h]
    rw [← b]; ring
  · simp [C,Flips.full,wedge,e]

theorem countF (i : Fin n) : number n*F i - F i*number n = C i := by
  have h : Z i*number n = number n*Z i := by
    ext S T
    by_cases e : S=T <;> simp [Z,number,e,mul_comm]
  calc
    _ = (number n*C i-C i*number n)*Z i := by rw [F,sub_mul,mul_assoc,mul_assoc,mul_assoc,h]
    _ = _ := by rw [countC,F,mul_assoc,zsq,mul_one]

theorem countMix (G H : Fin n → CMat (Lab n)) (x : Vec n)
    (eq : ∀ i, number n*G i-G i*number n=H i) :
    number n*mix G x = mix G x*number n + mix H x := by
  rw [add_comm,← sub_eq_iff_eq_add]
  simp only [mix,LinearMap.coe_mk,AddHom.coe_mk,Finset.mul_sum,Finset.sum_mul,
    mul_smul_comm,smul_mul_assoc,← sum_sub_distrib,← smul_sub,eq]

theorem degree (x : Vec n) (hx : ‖x‖ = 1) (S T : Lab n) (d : S.card ≠ T.card) :
    house x S T = 0 := by
  have eq : number n*house x = house x*number n := by
    rw [house,← mul_assoc,countMix C F x countC,add_mul,mul_assoc,mixSq F (-1) fsq ff x hx,
        countMix F C x countF,mul_add,mixSq C 1 csq cc x hx,mul_assoc]
    abel
  have a := congrArg (fun M => M S T) eq
  simp only [number,diagonal_mul,mul_diagonal] at a
  exact (mul_eq_zero.mp (show ((S.card:ℂ) - T.card) * house x S T = 0 by
    rw [sub_mul,a,mul_comm,sub_self])).resolve_left (sub_ne_zero.mpr (by exact_mod_cast d))
end
end RotationMemory
end

/- Restrict -/
section
namespace RotationMemory
open Matrix Finset Submodule
noncomputable section
variable {n : ℕ}
def restrictSet (p : Joint n → ℝ) (A : CMat (Lab n)) :=
  A.submatrix (includeSet p) (includeSet p)
def fieldOp (p : Joint n → ℝ) (x : Vec n) := restrictSet p (mix C x)
theorem restrictOne (p : Joint n → ℝ) : restrictSet p 1 = 1 :=
  submatrix_one _ (includeSet p).injective
theorem restrictAdj (p : Joint n → ℝ) (A : CMat (Lab n)) :
    star (restrictSet p A) = restrictSet p (star A) := by
  ext S T; rfl

theorem restrictMul (p : Joint n → ℝ) (A B : CMat (Lab n))
    (fixed : (∀ S T : Lab n, S.card ≠ T.card → A S T = 0) ∨
             (∀ S T : Lab n, S.card ≠ T.card → B S T = 0)) :
    restrictSet p A * restrictSet p B = restrictSet p (A*B) := by
  ext S T
  change (∑ R : ↥(active p), A S.val R.val * B R.val T.val) = ∑ R, A S.val R * B R T.val
  rw [← sum_subtype (active p) (p:=fun x => x ∈ active p) (fun _ => Iff.rfl)
    (fun R => A S.val R * B R T.val)]
  apply sum_subset (subset_univ _)
  intro R _ h
  have d (X : ↥(active p)) : X.val.card ≠ R.card := by
    intro e
    apply h
    have f := X.property
    simp only [active,mem_filter,mem_univ,true_and] at f ⊢
    rwa [← e]
  rcases fixed with l|r
  · rw [l _ _ (d S),zero_mul]
  · rw [r _ _ (Ne.symm (d T)),mul_zero]

def acts (p : Joint n → ℝ) (g : Vec n ≃ₗᵢ[ℝ] Vec n) :=
  ∃ U : CMat ↥(active p), star U*U=1 ∧ ∀ y, star U*fieldOp p y*U = fieldOp p (g y)

theorem actsUnit (p : Joint n → ℝ) (x : Vec n) (hx : ‖x‖ = 1) :
    acts p (ℝ ∙ x)ᗮ.reflection := by
  refine ⟨restrictSet p (house x),?_,?_⟩
  · rw [restrictAdj,houseAdj,restrictMul p _ _
        (.inl (degree x hx)),houseSq x hx,restrictOne]
  intro y
  have form : (ℝ ∙ x)ᗮ.reflection y = y - (2 * inner ℝ x y) • x := by
    rw [reflection_orthogonal_apply,reflection_singleton_apply,hx]
    simp [two_smul,add_smul,two_mul]
  unfold fieldOp
  rw [restrictAdj,houseAdj,restrictMul p _ _
    (.inl (degree x hx)),restrictMul p _ _
    (.inr (degree x hx)),form,← houseAction x hx y,houseAdj]
end
end RotationMemory
end

/- Orthogonal -/
section
namespace RotationMemory
open Submodule Matrix Finset
noncomputable section
variable {n : ℕ}

theorem actsId (p : Joint n → ℝ) : acts p 1 :=
  ⟨1,by simp,by intro y; simp⟩

theorem actsReflection (p : Joint n → ℝ) (x : Vec n) : acts p (ℝ ∙ x)ᗮ.reflection := by
  by_cases h : x = 0
  · subst x
    have a : (ℝ ∙ (0 : Vec n))ᗮ.reflection = 1 := by
      ext y
      rw [reflection_orthogonal_apply,reflection_singleton_apply]; simp
    rw [a]
    exact actsId p
  · have u : ‖‖x‖⁻¹ • x‖ = 1 := by rw [norm_smul,norm_inv,norm_norm,inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]
    have e := actsUnit p _ u
    simpa only [span_singleton_smul_eq (isUnit_iff_ne_zero.mpr (inv_ne_zero (norm_ne_zero_iff.mpr h)))] using e

theorem actsMul (p : Joint n → ℝ) (g h : Vec n ≃ₗᵢ[ℝ] Vec n)
    (a : acts p g) (b : acts p h) : acts p (g*h) := by
  obtain ⟨U,hu,u⟩ := a
  obtain ⟨V,hv,v⟩ := b
  refine ⟨V*U,?_,?_⟩
  · rw [star_mul,mul_assoc,← mul_assoc (star V),hv,one_mul,hu]
  intro y
  rw [star_mul,mul_assoc (star U),mul_assoc,← mul_assoc (star V*fieldOp p y),v,← mul_assoc,u]
  rfl

theorem actsAll (p : Joint n → ℝ) (g : Vec n ≃ₗᵢ[ℝ] Vec n) : acts p g := by
  obtain ⟨l,len,rfl⟩ := g.reflections_generate_dim
  clear len
  induction l with
  | nil => exact actsId p
  | cons x l ih => exact actsMul p _ _ (actsReflection p x) ih

def axis (i : Fin n) : Vec n := WithLp.toLp 2 (fun j => if i=j then 1 else 0)

theorem fieldAxis (p : Joint n → ℝ) (i : Fin n) :
    fieldOp p (axis i) = (wedge n).cut (includeSet p) i := by
  have t : mix C (axis i) = C i := by simp [mix,axis,ite_smul]
  rw [fieldOp,t]; rfl

theorem fieldExpansion (p : Joint n → ℝ) (x : Vec n) :
    fieldOp p x = ∑ j, (x j:ℂ) • (wedge n).cut (includeSet p) j := by
  ext S T
  simp only [fieldOp,restrictSet,submatrix_apply,mix,LinearMap.coe_mk,AddHom.coe_mk,
    Matrix.sum_apply,Matrix.smul_apply,Complex.coe_smul]
  rfl

def rows (g : Vec n ≃ₗᵢ[ℝ] Vec n) (i j : Fin n) := g.symm (axis i) j

theorem letters (p : Joint n → ℝ) (g : Vec n ≃ₗᵢ[ℝ] Vec n) :
    ∃ U : CMat ↥(active p), star U*U=1 ∧ ∀ i, star U*(wedge n).cut (includeSet p) i*U =
      ∑ j, (rows g i j:ℂ) • (wedge n).cut (includeSet p) j := by
  obtain ⟨U,u,h⟩ := actsAll p g.symm
  refine ⟨U,u,fun i => ?_⟩
  rw [← fieldAxis,h,fieldExpansion]
  rfl
end
end RotationMemory
end

/- Synthesis -/
section
namespace RotationMemory
open Finset Matrix
open scoped MatrixOrder ComplexOrder
noncomputable section
variable {n D : ℕ} {v : ℝ} {L : Type}

def action (g : L → Vec n ≃ₗᵢ[ℝ] Vec n) : List L → Vec n → Vec n
  | [], y => y
  | l::w, y => g l (action g w y)

theorem coord (i : Fin n) (y : Vec n) : inner ℝ (axis i) y = y i := by
  simp [PiLp.inner_apply,axis]

theorem runActual (g : L → Vec n ≃ₗᵢ[ℝ] Vec n) (o : Fin n) (w : List L) (i : Fin n) :
    runRow (fun l => rows (g l)) o w i = (action g w (axis i)) o := by
  induction w generalizing o with
  | nil => simp [action,axis,runRow,eq_comm]
  | cons l w ih =>
    rw [runRow,action,← coord o]
    rw [← (g l).symm.inner_map_map,LinearIsometryEquiv.symm_apply_apply,PiLp.inner_apply]
    simp only [ih,rows,Real.inner_apply,mul_comm]

structure Implementation (g : L → Vec n ≃ₗᵢ[ℝ] Vec n) (o : Fin n) (p : Joint n → ℝ)
    (v : ℝ) where
  U : L → CMat ↥(active p)
  B : CMat ↥(active p)
  ρ : Fin n → ℝ → CMat ↥(active p)
  unitary : ∀ w, star (runU U w)*runU U w = 1
  detector : -1 ≤ B ∧ B ≤ 1
  midpoint : ∀ i, ρ i 1 + ρ i (-1) = (2:ℂ) • diagLoad p i
  answers : ∀ i s, |s| = 1 → 0 ≤ ρ i s ∧ trace (ρ i s) = 1 ∧
    ∀ w, trace (runU U w * ρ i s * star (runU U w) * B) =
      ((s*v*(action g w (axis i)) o:ℝ):ℂ)

theorem synthesis (g : L → Vec n ≃ₗᵢ[ℝ] Vec n) (o : Fin n) (p : Joint n → ℝ)
    (hv : 0 < v) (h : Fine (budgetOK n D) v p) :
    (active p).card ≤ D ∧ Nonempty (Implementation g o p v) := by
  choose U u l using fun a => letters p (g a)
  obtain ⟨d,w,B,b,ρ,m,r⟩ := realize p v hv h o U (fun a => rows (g a)) u l
  refine ⟨d,⟨⟨U,B,ρ,w,b,m,fun i s hs => ?_⟩⟩⟩
  simpa only [runActual] using r i s hs

def readableCost (p : Joint n → ℝ) : Set ℝ :=
  {z | ∃ (k : ℕ) (M : Fin k → CMat ↥(active p)), 0 < k ∧
    (∀ y, 0 ≤ M y) ∧ ∑ y, M y = 1 ∧ information (measured (diagLoad p) M) = z}

theorem optimalRead (hn : 0 < n) (p : Joint n → ℝ) (hp : ∀ a, 0 ≤ p a) :
    IsGreatest (readableCost p) (fineInfo p) := by
  constructor
  · obtain ⟨M,pos,tot,_,info⟩ := basisLaw hn p hp
    let e := (Fintype.equivFin (Finset (Fin n))).symm
    refine ⟨_,M ∘ e,Fintype.card_pos,fun y => pos _,(e.sum_comp M).trans tot,?_⟩
    rw [← info]
    unfold information
    apply sum_congr rfl
    intro i _
    exact e.sum_comp (fun S => klTerm (measured (diagLoad p) M i S)
      ((∑ j, measured (diagLoad p) M j S)/n))
  · rintro _ ⟨k,M,hk,pos,tot,rfl⟩
    let : NeZero k := ⟨hk.ne'⟩
    exact measurementLaw hn p hp M pos tot

theorem optimalSynthesis (g : L → Vec n ≃ₗᵢ[ℝ] Vec n) (o : Fin n)
    (hv : 0 < v) (feas : ∃ p, Fine (budgetOK n D) v p) :
    ∃ p, Fine (budgetOK n D) v p ∧ (active p).card ≤ D ∧
      Nonempty (Implementation g o p v) ∧ IsGreatest (readableCost p) (listOpt n D v) := by
  have hn : 0 < n := Nat.zero_lt_of_lt o.isLt
  obtain ⟨⟨p,h,eq⟩,_⟩ := attainedProgram hn feas
  obtain ⟨le,t⟩ := synthesis g o p hv h
  exact ⟨p,h,le,t,eq ▸ optimalRead hn p h.1⟩
end
end RotationMemory
end

/- Prescribed -/
section
namespace RotationMemory
open Finset Matrix Real
open scoped MatrixOrder ComplexOrder
noncomputable section
variable {n : ℕ}

def mask (L : Finset ℕ) (a : Joint n) : ℝ := if a.2.card ∈ L then 1 else 0

theorem maskSpec (o : Fin n) (L : Finset ℕ) (S : Lab n) :
    S ∈ active (mask L) ↔ S.card ∈ L := by
  simp only [active,mem_filter,mem_univ,true_and,layerMass]
  constructor
  · intro h
    by_contra e
    apply h
    apply sum_eq_zero
    intro T _
    split
    · rename_i eq
      simp [mask,eq,e]
    · rfl
  · intro h
    apply ne_of_gt
    apply sum_pos'
    · intro T _
      split
      · apply sum_nonneg; intro i _; unfold mask; split <;> norm_num
      · exact le_rfl
    · exact ⟨S,mem_univ _,by simp [mask,h]; exact Nat.zero_lt_of_lt o.isLt⟩

theorem maskCard (o : Fin n) (L : Finset ℕ) :
    (active (mask (n:=n) L)).card = ∑ j ∈ L, n.choose j := by
  have f : Set.MapsTo (fun S : Lab n => S.card) (active (mask (n:=n) L) : Set (Lab n)) (L : Set ℕ) :=
    fun S h => (maskSpec o L S).mp h
  rw [card_eq_sum_card_fiberwise f]
  apply sum_congr rfl
  intro j hj
  have eq : (active (mask (n:=n) L)).filter (fun S : Lab n => S.card=j) =
      powersetCard j (univ : Finset (Fin n)) := by
    ext S
    simp only [mem_filter,maskSpec o,mem_powersetCard,subset_univ,true_and]
    exact and_iff_right_of_imp (fun e => e.symm ▸ hj)
  rw [eq,card_powersetCard,card_univ,Fintype.card_fin]

def givenLaw (L : Finset ℕ) (p : Fin n → Lab n → ℝ) (i : Fin n)
    (S : ↥(active (mask (n:=n) L))) := p i S.val

theorem sumMask (o : Fin n) (L : Finset ℕ) (f : Lab n → ℝ)
    (zero : ∀ S, S.card ∉ L → f S = 0) :
    ∑ S : ↥(active (mask (n:=n) L)), f S.val = ∑ S, f S := by
  rw [← sum_subtype _ (p:=fun x => x ∈ active (mask L)) (fun _ => Iff.rfl) f]
  exact sum_subset (subset_univ _) fun S _ h => zero S (mt (maskSpec o L S).mpr h)

theorem maskGain (L : Finset ℕ) (p : Fin n → Lab n → ℝ)
    (zero : ∀ i S, S.card ∉ L → p i S = 0) (i : Fin n) :
    affinity ((wedge n).edge (includeSet (mask L)) i) (givenLaw L p i) =
      ∑ S, √(p i S)*√(p i (switch i S)) := by
  unfold affinity
  rw [← sumMask i L (fun S => √(p i S)*√(p i (switch i S))) (by intro S h; simp [zero i S h])]
  apply sum_congr rfl
  intro S _
  let f := fun T => √(p i S.val)*(if switch i S.val=T then (1:ℝ) else 0)*√(p i T)
  change ∑ T : ↥(active (mask (n:=n) L)), f T.val = _
  rw [sumMask i L f (by intro T h; simp [f,zero i T h]),sum_eq_single_of_mem
    (switch i S.val) (mem_univ _)]
  · simp [f]
  · intro T _ ne; simp [f,Ne.symm ne]

theorem theoremOneConverse {A : Type} (g : A → Vec n ≃ₗᵢ[ℝ] Vec n) (o : Fin n)
    (L : Finset ℕ) (p : Fin n → Lab n → ℝ) (pos : ∀ i S, 0 ≤ p i S)
    (unit : ∀ i, ∑ S, p i S = 1) (zero : ∀ i S, S.card ∉ L → p i S = 0)
    (v : ℝ) (hv : 0 < v) (gain : ∀ i, v ≤ ∑ S, √(p i S)*√(p i (switch i S))) :
    (active (mask (n:=n) L)).card = (∑ j ∈ L, n.choose j) ∧
    ∃ (U : A → CMat ↥(active (mask (n:=n) L))) (B : CMat ↥(active (mask (n:=n) L)))
      (ρ : Fin n → ℝ → CMat ↥(active (mask (n:=n) L))),
      (∀ w, star (runU U w)*runU U w = 1) ∧ (-1 ≤ B ∧ B ≤ 1) ∧
      (∀ i, ρ i 1 + ρ i (-1) = (2:ℂ) • diagonal (fun S => (p i S.val:ℂ))) ∧
      ∀ i s, |s| = 1 → 0 ≤ ρ i s ∧ trace (ρ i s) = 1 ∧
        ∀ w, trace (runU U w * ρ i s * star (runU U w) * B) =
          ((s*v*(action g w (axis i)) o:ℝ):ℂ) := by
  choose U u l using fun a => letters (mask L) (g a)
  have prob (i) : ∑ S, givenLaw L p i S = 1 := (sumMask o L (p i) (zero i)).trans (unit i)
  obtain ⟨w,b,ρ,m,r⟩ := (wedge n).machine (includeSet (mask L)) U (fun a => rows (g a))
    u l v hv (givenLaw L p) (fun i S => pos i S.val) prob
    (fun i => by rw [maskGain L p zero i]; exact gain i) o
  refine ⟨maskCard o L,U,_,ρ,w,b,m,fun i s hs => ?_⟩
  simpa only [runActual] using r i s hs
end
end RotationMemory
end

/- Spin -/
section
namespace RotationMemory
open Finset Matrix
noncomputable section
variable {r : ℕ}
def chir (r : ℕ) : CMat (Lab r) := diagonal fun S => (-1:ℂ)^S.card
def J (i : Fin r) := Complex.I • F i
theorem jadj (i : Fin r) : star (J i) = J i := by simp [J,fadj]
theorem jsq (i : Fin r) : J i*J i = 1 := by
  rw [J,smul_mul_assoc,mul_smul_comm,fsq,smul_smul,Complex.I_mul_I]; simp
theorem jj (i j : Fin r) (h : i ≠ j) : J i*J j = -(J j*J i) := by
  simp only [J,smul_mul_assoc,mul_smul_comm,ff i j h,smul_neg]
theorem cj (i j : Fin r) : C i * J j = -(J j*C i) := by
  rw [J,smul_mul_assoc,mul_smul_comm,cf,smul_neg]
theorem chirAdj (r : ℕ) : star (chir r) = chir r := by
  ext S T
  by_cases e : S=T <;> simp [chir,Matrix.star_apply,e,Ne.symm]
theorem chirSq (r : ℕ) : chir r*chir r = 1 := by
  ext S T
  by_cases e : S=T <;> simp [chir,e,Matrix.one_apply,← mul_pow]
theorem cchir (i : Fin r) : C i * chir r = -(chir r*C i) := by
  ext S T
  simp only [chir,mul_diagonal,Matrix.neg_apply,diagonal_mul]
  by_cases e : switch i S = T
  · subst T
    have d : (-1:ℂ)^(switch i S).card = -(-1:ℂ)^S.card := by
      by_cases h : i ∈ S
      · have t : (switch i S).card+1 = S.card := by
          simpa only [switch,togglePair,ite_eq_left h] using card_erase_add_one h
        rw [← t,pow_succ]; ring
      · simp [switch,togglePair,h,pow_succ]
    rw [d]; ring
  · simp [C,Flips.full,wedge,e]
theorem jchir (i : Fin r) : J i * chir r = -(chir r*J i) := by
  have h : Z i*chir r = chir r*Z i := by
    ext S T
    by_cases e : S=T <;> simp [Z,chir,e,mul_comm]
  rw [J,F,smul_mul_assoc,mul_assoc,h,← mul_assoc,cchir,neg_mul,smul_neg,
    mul_smul_comm,mul_assoc]

def gamma (r k : ℕ) : CMat (Lab r) :=
  if a : k < r then C ⟨k,a⟩ else if b : k < 2*r then J ⟨k-r,by omega⟩ else chir r

theorem gammaSq (r k : ℕ) : gamma r k * gamma r k = 1 := by
  unfold gamma
  split
  · exact csq _
  split
  · exact jsq _
  · exact chirSq _
theorem gammaAdj (r k : ℕ) : star (gamma r k) = gamma r k := by
  unfold gamma
  split
  · exact cadj _
  split
  · exact jadj _
  · exact chirAdj _
theorem gammaLt (i j : ℕ) (a : i < j) (b : j ≤ 2*r) :
    gamma r i * gamma r j = -(gamma r j*gamma r i) := by
  unfold gamma
  split
  · split
    · apply cc; intro e; have := congrArg Fin.val e; simp at this; omega
    · split
      · exact cj _ _
      · exact cchir _
  · split
    · split
      · omega
      · split
        · apply jj; intro e; have := congrArg Fin.val e; simp at this; omega
        · exact jchir _
    · omega
theorem gammaAnti {i j : ℕ} (a : i ≤ 2*r) (b : j ≤ 2*r) (h : i ≠ j) :
    gamma r i * gamma r j = -(gamma r j*gamma r i) := by
  rcases lt_or_gt_of_ne h with l|l
  · exact gammaLt _ _ l b
  · rw [gammaLt _ _ l a,neg_neg]

theorem gammaTrace (hr : 0 < r) {i : ℕ} (hi : i ≤ 2*r) : trace (gamma r i) = 0 := by
  let j := if i=0 then 1 else 0
  have ne : i ≠ j := by unfold j; split <;> omega
  have e := gammaAnti hi (show j ≤ 2*r by unfold j; split <;> omega) ne
  have a := trace_mul_comm (gamma r i * gamma r j) (gamma r j)
  rw [mul_assoc,gammaSq,mul_one,e,mul_neg,← mul_assoc,gammaSq,one_mul,trace_neg] at a
  linear_combination a / 2

theorem gammaPair {i j : ℕ} (hi : i ≤ 2*r) (hj : j ≤ 2*r) :
    trace (gamma r i*gamma r j) = if i=j then (2:ℂ)^r else 0 := by
  by_cases h : i=j
  · subst j
    rw [gammaSq]; simp [Lab]
  · rw [ite_eq_right h]
    have a := trace_mul_comm (gamma r i) (gamma r j)
    conv_rhs at a => rw [gammaAnti hj hi (Ne.symm h),trace_neg]
    linear_combination a / 2
end
end RotationMemory
end

/- HorizonProof -/
section
/-! Zero-based sites.  A sweep to j takes j letters.  A marked edge
    d < j receives one extra turn.  The transpose orientation convention
    is encoded by the negative sine in the second entry of a column.
    All operator coefficient identities may be tested one real scalar
    coordinate at a time. -/
namespace HorizonProof
noncomputable section
open Finset
abbrev Row := ℕ → ℝ
def start : Row := fun i => if i = 0 then 1 else 0
def turn (k : ℕ) (x : Row) : Row := fun i =>
  if i = k then (3 * x k + 4 * x (k+1))/5
  else if i = k+1 then (-4 * x k + 3 * x (k+1))/5
  else x i

def run (w : List ℕ) := w.foldl (fun x k => turn k x) start

theorem append (w : List ℕ) (k : ℕ) :
    run (w ++ [k]) = turn k (run w) := by simp [run]

theorem cone (w : List ℕ) {i : ℕ} (hi : w.length < i) : run w i = 0 := by
  induction w using List.reverseRecOn generalizing i with
  | nil => simp [run, start, show i ≠ 0 by simp at hi; omega]
  | append_singleton w k ih =>
    simp only [List.length_append, List.length_cons, List.length_nil] at hi
    rw [append]; unfold turn
    split
    · rw [ih (i:=k) (by omega), ih (i:=k+1) (by omega)]; norm_num
    · split
      · rw [ih (i:=k) (by omega), ih (i:=k+1) (by omega)]; norm_num
      · exact ih (by omega)

theorem truncate (w : List ℕ) (m : ℕ) (h : w.length < m) :
    run (w.filter fun k => decide (k+1 < m)) = run w := by
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton w k ih =>
    simp only [List.length_append, List.length_cons, List.length_nil] at h
    rw [List.filter_append, append]
    by_cases hk : k+1 < m
    · simp only [List.filter_cons, decide_eq_true hk, ↓reduceIte, List.filter_nil]
      rw [append, ih (by omega)]
    · simp [hk, ih (by omega)]
      funext i
      unfold turn
      split
      · subst i; rw [cone w (i:=k) (by omega), cone w (i:=k+1) (by omega)]; norm_num
      · split
        · subst i; rw [cone w (i:=k) (by omega), cone w (i:=k+1) (by omega)]; norm_num
        · rfl

def sweep (d : ℕ) : ℕ → List ℕ
  | 0 => []
  | j+1 => if d = j then (sweep d j ++ [j]) ++ [j] else sweep d j ++ [j]

theorem time (d j : ℕ) :
    (sweep d j).length = j + if d < j then 1 else 0 := by
  induction j with
  | zero => simp [sweep]
  | succ j ih =>
    rw [sweep]
    split <;> simp only [List.length_append, List.length_cons, List.length_nil, ih] <;>
      split_ifs <;> omega

def row (d j : ℕ) := run (sweep d j)

theorem step (d j : ℕ) (hz : row d j (j+1) = 0) :
    row d (j+1) j = (if d = j then -7/25 else 3/5) * row d j j ∧
    row d (j+1) (j+1) = (if d = j then -24/25 else -4/5) * row d j j ∧
    (∀ i, i ≠ j → i ≠ j+1 → row d (j+1) i = row d j i) := by
  unfold row at *
  rw [sweep]
  by_cases h : d = j
  · rw [ite_eq_left h, append, append, ite_eq_left h, ite_eq_left h]
    refine ⟨?_, ?_, ?_⟩
    · simp [turn, hz]; ring
    · simp [turn, hz]; ring
    · intro i hi hi'; simp [turn, hi, hi']
  · rw [ite_eq_right h, append, ite_eq_right h, ite_eq_right h]
    refine ⟨?_, ?_, ?_⟩
    · simp [turn, hz]; ring
    · simp [turn, hz]; ring
    · intro i hi hi'; simp [turn, hi, hi']

theorem tip (d j : ℕ) : row d j j ≠ 0 ∧ ∀ i, j < i → row d j i = 0 := by
  induction j with
  | zero => simp [row, run, sweep, start]; intros; omega
  | succ j ih =>
    have s := step d j (ih.2 _ (by omega))
    constructor
    · rw [s.2.1]; exact mul_ne_zero (by split <;> norm_num) ih.1
    · intro i hi; rw [s.2.2 i (by omega) (by omega)]; exact ih.2 i (by omega)

theorem old (d j i : ℕ) (hi : i < j) :
    row d j i = (if d = i then -7/25 else 3/5) * row d i i := by
  induction j with
  | zero => omega
  | succ j ih =>
    have s := step d j ((tip d j).2 _ (by omega))
    by_cases h : i = j
    · subst i; exact s.1
    · rw [s.2.2 i h (by omega)]; exact ih (by omega)

theorem noMark (d j : ℕ) (h : j ≤ d) : sweep d j = sweep j j := by
  suffices ∀ e, j ≤ e → sweep d j = sweep e j from this _ le_rfl
  induction j with
  | zero => intros; rfl
  | succ j ih =>
    intro e he
    rw [sweep, sweep, ite_eq_right (show d ≠ j by omega), ite_eq_right (show e ≠ j by omega),
      ih (by omega) e (by omega)]

theorem triangular (d j : ℕ) (h : d < j) :
    (∀ i, i < d → row d j i = row j j i) ∧ row d j d ≠ row j j d := by
  constructor
  · intro i hi
    rw [old d j i (by omega), old j j i (by omega), ite_eq_right (show d ≠ i by omega),
      ite_eq_right (show j ≠ i by omega)]
    unfold row
    rw [noMark d i (by omega), noMark j i (by omega)]
  · rw [old d j d h, old j j d h, ite_eq_left rfl, ite_eq_right (show j ≠ d by omega)]
    have he : row j d d = row d d d := by unfold row; rw [noMark j d (by omega)]
    rw [he]
    exact fun eq => (tip d d).1 (by linarith)

def test (m : ℕ) (x a : Row) := ∑ i ∈ range m, x i * a i

theorem last (m j : ℕ) (hj : j < m) (a : Row) (h : ∀ i, i < j → a i = 0) :
    test m (row j j) a = row j j j * a j := by
  unfold test
  apply sum_eq_single_of_mem j (mem_range.mpr hj)
  intro i _ hij
  rcases lt_or_gt_of_ne hij with hi|hi
  · rw [h i hi, mul_zero]
  · rw [(tip j j).2 i hi, zero_mul]

/-- A linear functional vanishing on the shortest suffixes is zero. -/
theorem shortestSpan (m : ℕ) (a : Row)
    (h : ∀ j, j < m → test m (row j j) a = 0) :
    ∀ j, j < m → a j = 0 := by
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    intro hj
    have eq := h j hj
    rw [last m j hj a (fun i hi => ih i hi (by omega))] at eq
    exact (mul_eq_zero.mp eq).resolve_left (tip j j).1

/-- The doubled-edge experiments on sites 0…j force the j mixed
    coefficients against site j to vanish independently. -/
theorem doubledSpan (j : ℕ) (a : Row)
    (h : ∀ d, d ≤ j → test j (row d j) a = 0) :
    ∀ i, i < j → a i = 0 := by
  suffices ∀ b : ℕ, ∀ i, i < j → j - i ≤ b → a i = 0 from
    fun i hi => this j i hi (by omega)
  intro b
  induction b with
  | zero => intros; omega
  | succ b ih =>
    intro i hi hib
    have eq : ∑ k ∈ range j, (row i j k * a k - row j j k * a k) = 0 := by
      rw [sum_sub_distrib]; exact sub_eq_zero.mpr ((h i hi.le).trans (h j le_rfl).symm)
    rw [sum_eq_single_of_mem i (mem_range.mpr hi)] at eq
    · rw [← sub_mul] at eq
      exact (mul_eq_zero.mp eq).resolve_left (sub_ne_zero.mpr (triangular i j hi).2)
    · intro k hk hki
      rcases lt_or_gt_of_ne hki with hk'|hk'
      · rw [(triangular i j hi).1 k hk', sub_self]
      · rw [ih k (mem_range.mp hk) (by omega), mul_zero, mul_zero, sub_self]

/-- E = I - G. The lower detector inequality gives a nonpositive
    quadratic defect. Saturation gives zero residual in every coordinate.
    The tested rows and the diagonal condition alone then force G = I. -/
theorem gram (m : ℕ) (E : ℕ → Row) (symm : ∀ i k, E i k = E k i)
    (diag : ∀ j, j < m → 0 ≤ E j j)
    (detect : ∀ j, j < m → test m (row j j) (fun i => test m (row j j) (E i)) ≤ 0)
    (sat : ∀ j, j < m → test m (row j j) (fun i => test m (row j j) (E i)) = 0 →
      ∀ i, i < m → test m (row j j) (E i) = 0) :
    ∀ j, j < m → ∀ i, i < m → E i j = 0 := by
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    intro hj
    have reduce : ∀ i, i < m → test m (row j j) (E i) = row j j j * E i j :=
      fun i hi => last m j hj _ (fun k hk => ih k hk (by omega) i hi)
    have eq := detect j hj
    have val := last m j hj (fun i => test m (row j j) (E i)) (by
      intro i hi
      rw [reduce i (by omega), symm i j, ih i hi (by omega) j hj, mul_zero])
    rw [val, reduce j hj, ← mul_assoc] at eq
    have zero := le_antisymm eq (mul_nonneg (mul_self_nonneg _) (diag j hj))
    have exactRow := sat j hj (by rw [val, reduce j hj, ← mul_assoc]; exact zero)
    intro i hi
    have e := exactRow i hi
    rw [reduce i hi] at e
    exact (mul_eq_zero.mp e).resolve_left (tip j j).1

/-- A scalar coordinate of the mixed part of the square of a linear
    pencil of reflections, indexed by its larger coordinate. -/
def mixed (m : ℕ) (x : Row) (C : ℕ → Row) := test m x (fun i => test i x (C i))

theorem admissible {d j m : ℕ} (hj : j + 1 < m) :
    (sweep d j).length < m ∧ ∀ k ∈ sweep d j, k+1 < m := by
  constructor
  · rw [time]; split <;> omega
  · suffices ∀ k ∈ sweep d j, k < j from fun k hk => by have := this k hk; omega
    clear hj
    induction j with
    | zero => simp [sweep]
    | succ j ih =>
      intro k hk
      rw [sweep] at hk
      split at hk <;> simp only [List.mem_append, List.mem_singleton] at hk
      · rcases hk with ((h|h)|h)
        · exact (ih k h).trans (by omega)
        · omega
        · omega
      · rcases hk with h|h
        · exact (ih k h).trans (by omega)
        · omega

/-- No formal axis queries are needed.  Zero mixed square for all
    admissible detector words forces every cross coefficient among the
    first m−1 axes to vanish. -/
theorem anti (m : ℕ) (C : ℕ → Row)
    (sq : ∀ w : List ℕ, w.length < m → (∀ k ∈ w, k+1 < m) → mixed m (run w) C = 0) :
    ∀ j, j+1 < m → ∀ i, i < j → C j i = 0 := by
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    intro hj
    apply doubledSpan
    intro d _
    have ha := admissible (d:=d) hj
    have eq := sq _ ha.1 ha.2
    change ∑ k ∈ range m, row d j k * test k (row d j) (C k) = 0 at eq
    rw [sum_eq_single_of_mem j (mem_range.mpr (by omega))] at eq
    · exact (mul_eq_zero.mp eq).resolve_left (tip d j).1
    · intro k _ hkj
      rcases lt_or_gt_of_ne hkj with hk|hk
      · have hz : test k (row d j) (C k) = 0 := by
          apply sum_eq_zero
          intro l hl; rw [ih k hk (by omega) l (mem_range.mp hl), mul_zero]
        rw [hz, mul_zero]
      · rw [(tip d j).2 _ hk, zero_mul]

/-- Distinct signs cannot cancel a sum of nonnegative Kraus defects. -/
theorem noDefect {ι : Type} [Fintype ι] (a : ι → ℝ)
    (pos : ∀ k, 0 ≤ a k) (zero : ∑ k, a k = 0) (k : ι) : a k = 0 := by
  have h : a k ≤ ∑ i, a i := single_le_sum (f:=a) (fun i _ => pos i) (mem_univ k)
  exact le_antisymm (h.trans zero.le) (pos k)

/-- The scalar compression intertwining relation at the final edge
    contradicts the two unit norms.  Each vector may be embedded in real
    coordinates, dividing by its common norm before applying this lemma. -/
theorem lastEdge {ι : Type} [Fintype ι] (x y : ι → ℝ)
    (hx : ∑ i, x i ^ 2 = 1) (hy : ∑ i, y i ^ 2 = 1)
    (s : ℝ) (hs : s ^ 2 = 1) (c : ℝ) (hc : c ≠ 0)
    (inter : ∀ i, c * x i = c * (3/5 * x i + s * (4/5) * y i)) : False := by
  have eq : ∑ i, x i ^ 2 = ∑ i, 4 * y i ^ 2 := by
    apply sum_congr rfl
    intro i _
    have h : x i = 2 * s * y i := by linarith [mul_left_cancel₀ hc (inter i)]
    rw [h, mul_pow, mul_pow, hs]; ring
  rw [← mul_sum, hx, hy] at eq; norm_num at eq

/-- Equality of dimensions for sign spaces linked by a one-bit toggle. -/
def Toggles (r : ℕ) (rank : (Fin r → Bool) → ℕ) :=
  ∀ (i : Fin r) (x y : Fin r → Bool), (∀ k, k ≠ i → x k = y k) → rank x = rank y

theorem rankCount (r : ℕ) (rank : (Fin r → Bool) → ℕ) (toggle : Toggles r rank) :
    ∑ x, rank x = 2 ^ r * rank (fun _ => false) := by
  have uniform : ∀ x y : Fin r → Bool, rank x = rank y := by
    intro x y
    let patch := fun (n : ℕ) (k : Fin r) => if k.val < n then y k else x k
    have ph : ∀ n ≤ r, rank x = rank (patch n) := by
      intro n
      induction n with
      | zero => intro _; simp [patch]
      | succ n ih =>
        intro hn
        rw [ih (by omega)]
        apply toggle ⟨n, hn⟩
        intro k hk
        have he : k.val ≠ n := fun h => hk (Fin.ext h)
        unfold patch
        split_ifs <;> first | rfl | omega
    have e : patch r = y := by
      funext k; simp [patch, k.isLt]
    exact (ph r le_rfl).trans (congrArg rank e)
  calc
    _ = ∑ _x : Fin r → Bool, rank (fun _ => false) :=
        sum_congr rfl (fun x _ => uniform x _)
    _ = _ := by simp

/-- Physical bridge required in the even, multiplicity-one case.
    The vectors come from normalized real coordinates of the two
    reflections. Obtaining this relation via a nonzero scalar Kraus
    compression is a separate operator-algebraic argument. -/
def FinalIntertwining (r D : ℕ) (rank : (Fin r → Bool) → ℕ) :=
  rank (fun _ => false) = 1 → D < 2 * 2^r →
    ∃ (a : ℕ) (x y : Fin a → ℝ) (s c : ℝ),
    (∑ i, x i ^ 2) = 1 ∧ (∑ i, y i ^ 2) = 1 ∧ s ^ 2 = 1 ∧ c ≠ 0 ∧
      ∀ i, c * x i = c * (3/5 * x i + s * (4/5) * y i)

/-- Conditional lower bound including the even-site obstruction.
    The input ranks are those of the joint sign spaces of the paired
    first m−1 reflections. -/
theorem dimension (m D : ℕ) (hm : 2 ≤ m)
    (rank : (Fin ((m-1)/2) → Bool) → ℕ)
    (pos : 0 < ∑ x, rank x) (budget : ∑ x, rank x ≤ D)
    (toggle : Toggles ((m-1)/2) rank)
    (lastGate : m % 2 = 0 → FinalIntertwining ((m-1)/2) D rank) :
    2 ^ (m / 2) ≤ D := by
  have eq := rankCount _ rank toggle
  rw [eq] at pos budget
  have h1 : 1 ≤ rank (fun _ => false) := by
    by_contra! h
    rw [show rank (fun _ => false) = 0 by omega, mul_zero] at pos
    omega
  by_cases even : m % 2 = 0
  · rw [show m / 2 = (m - 1) / 2 + 1 by omega, Nat.pow_succ]
    by_contra! narrow
    have h2 : rank (fun _ => false) = 1 := by
      by_contra! h
      have ht : 2 ≤ rank (fun _ => false) := by omega
      exact (not_le.mpr narrow) ((Nat.mul_le_mul_left _ ht).trans budget)
    obtain ⟨a, x, y, s, c, hx, hy, hs, hc, inter⟩ := lastGate even h2 (by omega)
    exact lastEdge x y hx hy s hs c hc inter
  · rw [show m / 2 = (m - 1) / 2 by omega]
    exact (by simpa only [Nat.mul_one] using Nat.mul_le_mul_left (2^((m-1)/2)) h1 :
      2^((m-1)/2) ≤ 2^((m-1)/2) * rank (fun _ => false)).trans budget

theorem firstFull (n T : ℕ) (hn : 3 ≤ n) :
    2 ^ (min n (T+1) / 2) = (2:ℕ) ^ (n / 2) ↔ 2 * (n/2) - 1 ≤ T := by
  constructor
  · intro eq
    have same : min n (T+1) / 2 = n / 2 := Nat.pow_right_injective (by decide : 2 ≤ 2) eq
    omega
  · intro h
    rw [show min n (T+1) / 2 = n / 2 by omega]
/-- The dimension formula uses a separate empty-word case. In particular
the three-axis machine is at full size before the first command. -/
def deadlineLevels (n T : ℕ) :=
  if T = 0 then 2 else (2:ℕ) ^ (min n (T+1) / 2)

theorem firstFullIncludingEmpty (n T : ℕ) (hn : 3 ≤ n) :
    deadlineLevels n T = 2 ^ (n/2) ↔ n = 3 ∨ 2 * (n/2) - 1 ≤ T := by
  unfold deadlineLevels
  by_cases ht : T = 0
  · subst T
    rw [ite_eq_left rfl]
    constructor
    · intro e
      have h : 1 = n/2 := Nat.pow_right_injective (by decide : 2 ≤ 2)
        (show (2:ℕ)^1 = 2^(n/2) by simpa using e)
      omega
    · intro h
      rw [show n/2 = 1 by omega, pow_one]
  · rw [ite_eq_right ht, firstFull n T hn]
    omega


end
end HorizonProof
end

/- Rotor -/
section
namespace RotationMemory
open Matrix Real Finset
noncomputable section
variable {α : Type} [Fintype α] [DecidableEq α]
def rotor (A B : CMat α) := (√5)⁻¹ • ((2:ℝ) • (1:CMat α) - A*B)

theorem rotorUnit (A B : CMat α) (a : star A=A) (b : star B=B)
    (aa : A*A=1) (bb : B*B=1) (ab : A*B= -(B*A)) :
    star (rotor A B) * rotor A B = 1 := by
  have p : (A*B)*(A*B) = -1 := by
    rw [mul_assoc,← mul_assoc B A B,← neg_eq_iff_eq_neg.mpr ab,
      neg_mul,mul_assoc,bb,mul_one,mul_neg,aa]
  have h : (√5)⁻¹ * (√5)⁻¹ = (1/5:ℝ) := by
    rw [← mul_inv,← sq,sq_sqrt (by norm_num),one_div]
  unfold rotor
  rw [star_smul,star_trivial,star_sub,star_smul,star_trivial,star_one,star_mul,a,b,
    ← neg_eq_iff_eq_neg.mpr ab,sub_neg_eq_add,smul_mul_assoc,mul_smul_comm,smul_smul,h,
    add_mul,mul_sub,mul_sub,p,smul_mul_assoc,one_mul,smul_mul_assoc,one_mul,
    mul_smul_comm,mul_one]
  module

theorem rotorPull (A B : CMat α) (u : star (rotor A B)*rotor A B=1)
    (aa : A*A=1) (bb : B*B=1) (ab : A*B= -(B*A)) :
    star (rotor A B)*A*rotor A B = (3/5:ℝ) • A - (4/5:ℝ) • B ∧
    star (rotor A B)*B*rotor A B = (4/5:ℝ) • A + (3/5:ℝ) • B := by
  have rule (D E : CMat α) (h : D*rotor A B = rotor A B*E) :
      star (rotor A B)*D*rotor A B = E := by rw [mul_assoc,h,← mul_assoc,u,one_mul]
  have l : A*B*A = -B := by rw [mul_assoc,← neg_eq_iff_eq_neg.mpr ab,mul_neg,← mul_assoc,aa,one_mul]
  have k : B*(A*B) = -A := by rw [← mul_assoc,← neg_eq_iff_eq_neg.mpr ab,neg_mul,mul_assoc,bb,mul_one]
  constructor
  · apply rule
    unfold rotor
    rw [mul_smul_comm,smul_mul_assoc,mul_sub,mul_smul_comm,mul_one,← mul_assoc,aa,one_mul,
      sub_mul,smul_mul_assoc,one_mul,mul_sub,mul_smul_comm,mul_smul_comm,l,mul_assoc,bb,mul_one]
    module
  · apply rule
    unfold rotor
    rw [mul_smul_comm,smul_mul_assoc,mul_sub,mul_smul_comm,mul_one,k,sub_mul,
      smul_mul_assoc,one_mul,mul_add,mul_smul_comm,mul_smul_comm,l,mul_assoc,bb,mul_one]
    module

theorem rotorFixed (A B D : CMat α) (u : star (rotor A B)*rotor A B=1)
    (a : D*A= -(A*D)) (b : D*B= -(B*D)) : star (rotor A B)*D*rotor A B = D := by
  have h : D*rotor A B = rotor A B*D := by
    unfold rotor
    rw [mul_smul_comm,smul_mul_assoc,mul_sub,sub_mul,mul_smul_comm,smul_mul_assoc,
      one_mul,mul_one,← mul_assoc,a,neg_mul,mul_assoc,b,mul_neg,neg_neg,mul_assoc]
  rw [mul_assoc,h,← mul_assoc,u,one_mul]
end
end RotationMemory
end

/- Sweep -/
section
namespace RotationMemory
open Finset Matrix HorizonProof
noncomputable section

def pulse (m k : ℕ) : CMat (Lab (m/2)) :=
  if k+1<m then rotor (gamma (m/2) k) (gamma (m/2) (k+1)) else 1
def lin (m : ℕ) (x : Row) := ∑ i ∈ range m, x i • gamma (m/2) i
theorem pulseUnit (m k : ℕ) : star (pulse m k)*pulse m k=1 := by
  unfold pulse
  split
  · apply rotorUnit _ _ (gammaAdj _ _) (gammaAdj _ _) (gammaSq _ _) (gammaSq _ _)
    exact gammaLt _ _ (by omega) (by omega)
  · simp

theorem stepLin (m k : ℕ) (x : Row) (h : k+1 < m) :
    star (pulse m k) * lin m x * pulse m k = lin m (turn k x) := by
  let A := gamma (m/2) k
  let B := gamma (m/2) (k+1)
  let U := rotor A B
  have eq : pulse m k = U := ite_eq_left h
  have unit := pulseUnit m k
  rw [eq] at unit ⊢
  have ab : A*B = -(B*A) := gammaLt _ _ (by omega) (by omega)
  obtain ⟨l,r⟩ := rotorPull A B unit (gammaSq _ _) (gammaSq _ _) ab
  let t := fun i => star U * gamma (m/2) i * U
  have fixed (i : ℕ) (hi : i < m) (ne : i ≠ k) (ne' : i ≠ k+1) :
      t i = gamma (m/2) i :=
    rotorFixed A B _ unit (gammaAnti (by omega) (by omega) ne)
      (gammaAnti (by omega) (by omega) ne')
  have left : t k = (3/5:ℝ) • A - (4/5:ℝ) • B := l
  have right : t (k+1) = (4/5:ℝ) • A + (3/5:ℝ) • B := r
  have kg : k ∈ range m := mem_range.mpr (by omega)
  have bg : k+1 ∈ (range m).erase k := mem_erase.mpr ⟨by omega,mem_range.mpr h⟩
  simp only [lin,Finset.mul_sum,Finset.sum_mul,mul_smul_comm,smul_mul_assoc]
  change (∑ i ∈ range m, x i • t i) = _
  rw [← add_sum_erase _ _ kg,← add_sum_erase _ (fun i => turn k x i • gamma (m/2) i) kg,
    ← add_sum_erase _ _ bg,← add_sum_erase _ (fun i => turn k x i • gamma (m/2) i) bg,
    ← add_assoc,← add_assoc,left,right]
  congr 1
  · simp [turn]
    change _ = ((3*x k+4*x (k+1))/5) • A + ((-(4*x k)+3*x (k+1))/5) • B
    module
  · apply sum_congr rfl
    intro i hi
    obtain ⟨a,b⟩ := mem_erase.mp hi
    obtain ⟨c,d⟩ := mem_erase.mp b
    rw [fixed i (mem_range.mp d) c a]
    simp [turn,c,a]

theorem appendU {α L : Type} [Fintype α] [DecidableEq α] (U : L → CMat α)
    (w : List L) (k : L) : runU U (w++[k]) = runU U w * U k := by
  induction w with
  | nil => simp [runU]
  | cons a w ih => simp [runU,ih,mul_assoc]

theorem pullSweep (m : ℕ) (hm : 0 < m) (w : List ℕ) :
    star (runU (pulse m) w)*gamma (m/2) 0*runU (pulse m) w =
      lin m (run (w.filter fun k => decide (k+1<m))) := by
  induction w using List.reverseRecOn with
  | nil =>
    simp [runU,lin,run,start,ite_smul,hm]
  | append_singleton w k ih =>
    rw [appendU,star_mul,mul_assoc (star (pulse m k)),mul_assoc,
      ← mul_assoc (star (runU (pulse m) w)*gamma (m/2) 0),ih,← mul_assoc,List.filter_append]
    by_cases h : k+1<m
    · simp [h,HorizonProof.append,stepLin m k _ h]
    · simp [pulse,h]
end
end RotationMemory
end

/- SpinLoad -/
section
namespace RotationMemory
open Matrix Finset HorizonProof
open scoped MatrixOrder ComplexOrder
noncomputable section
def signedG (m i : ℕ) (s : ℝ) : CMat (Lab (m/2)) :=
  if i<m then s • gamma (m/2) i else 0
def spinLoad (m i : ℕ) (s : ℝ) :=
  ((2:ℂ)^(m/2))⁻¹ • (1 + signedG m i s)
theorem spinPos (m i : ℕ) (s : ℝ) (h : |s| = 1) : 0 ≤ spinLoad m i s := by
  apply smul_nonneg
  · simp
  unfold signedG
  split
  · apply reflectionPositive
    · rw [star_smul,star_trivial,gammaAdj]
    rw [smul_mul_assoc,mul_smul_comm,gammaSq,smul_smul,← sq,← sq_abs,h,one_pow,one_smul]
  · simp

theorem spinMid (m i : ℕ) :
    spinLoad m i 1 + spinLoad m i (-1) = (2:ℂ) • (((2:ℂ)^(m/2))⁻¹ • (1:CMat (Lab (m/2)))) := by
  unfold spinLoad signedG
  rw [← smul_add,two_smul,← smul_add]
  split <;> simp ; abel

theorem spinTrace {m : ℕ} (hm : 2 ≤ m) (i : ℕ) (s : ℝ) : trace (spinLoad m i s) = 1 := by
  have zero : trace (signedG m i s) = 0 := by
    unfold signedG
    split
    · rw [trace_smul,gammaTrace (by omega) (by omega),smul_zero]
    · exact trace_zero _ _
  rw [spinLoad,trace_smul,trace_add,zero,add_zero,smul_eq_mul,trace_one]
  simp [Lab]

theorem spinCoordinate {m : ℕ} (hm : 2 ≤ m) (i : ℕ) (s : ℝ) (j : ℕ) (hj : j<m) :
    trace (spinLoad m i s * gamma (m/2) j) = if i=j then (s:ℂ) else 0 := by
  rw [spinLoad,smul_mul_assoc,trace_smul,add_mul,one_mul,trace_add,
    gammaTrace (by omega) (by omega),zero_add,smul_eq_mul,signedG]
  split
  · rw [smul_mul_assoc,trace_smul,gammaPair (by omega) (by omega),← Complex.coe_smul,smul_eq_mul]
    split
    · field_simp
    · simp
  · rw [zero_mul,trace_zero,mul_zero,ite_eq_right (by omega)]

theorem spinMean {m : ℕ} (hm : 2 ≤ m) (i : ℕ) (s : ℝ) (x : Row) :
    trace (spinLoad m i s * lin m x) = if i<m then ((s*x i:ℝ):ℂ) else (0:ℂ) := by
  rw [lin,Finset.mul_sum,trace_sum]
  by_cases a : i<m
  · rw [sum_eq_single_of_mem i (mem_range.mpr a),mul_smul_comm,trace_smul,
      spinCoordinate hm i s i a,ite_eq_left rfl,ite_eq_left a,← Complex.coe_smul,smul_eq_mul]
    · simp [mul_comm]
    · intro j hj ne
      rw [mul_smul_comm,trace_smul,spinCoordinate hm i s j (mem_range.mp hj),
        ite_eq_right (Ne.symm ne),smul_zero]
  · rw [ite_eq_right a]
    apply sum_eq_zero
    intro j hj
    rw [mul_smul_comm,trace_smul,spinCoordinate hm i s j (mem_range.mp hj),
      ite_eq_right (by rintro rfl; exact a (mem_range.mp hj)),smul_zero]
end
end RotationMemory
end

/- Deadline -/
section
namespace RotationMemory
open Matrix Finset HorizonProof
open scoped MatrixOrder ComplexOrder
noncomputable section

theorem spinDetector (r : ℕ) : -(1:CMat (Lab r)) ≤ gamma r 0 ∧ gamma r 0 ≤ 1 := by
  have a := reflectionPositive _ (gammaAdj r 0) (gammaSq r 0)
  have b := reflectionPositive (-gamma r 0) (by rw [star_neg,gammaAdj])
    (by rw [neg_mul_neg,gammaSq])
  exact ⟨sub_nonneg.mp (by simpa [add_comm] using a),sub_nonneg.mp (by simpa [sub_eq_add_neg] using b)⟩

theorem sweepUnit (m : ℕ) (w : List ℕ) :
    star (runU (pulse m) w) * runU (pulse m) w = 1 := by
  induction w with
  | nil => simp [runU]
  | cons k w ih =>
    rw [runU,star_mul,mul_assoc,← mul_assoc (star (pulse m k)),pulseUnit,one_mul,ih]

theorem through (n T m : ℕ) (hm : 2 ≤ m) (reach : n ≤ m ∨ T < m)
    (w : List ℕ) (time : w.length ≤ T) (valid : ∀ k ∈ w, k+1<n)
    (i : ℕ) (hi : i<n) (s : ℝ) :
    trace (runU (pulse m) w * spinLoad m i s * star (runU (pulse m) w) * gamma (m/2) 0)
      = ((s * run w i : ℝ):ℂ) := by
  have eq : run (w.filter fun k => decide (k+1<m)) = run w := by
    rcases reach with a|a
    · rw [List.filter_eq_self.mpr (fun k h => decide_eq_true ((valid k h).trans_le a))]
    · exact HorizonProof.truncate w m (by omega)
  rw [mul_assoc,mul_assoc,trace_mul_comm,mul_assoc,
    pullSweep m (by omega),eq,spinMean hm]
  split
  · rfl
  · rw [cone w (by omega : w.length < i),mul_zero,Complex.ofReal_zero]

theorem theoremFourUpper (n T : ℕ) (hn : 3 ≤ n) :
    ∃ (r : ℕ) (U : ℕ → CMat (Lab r)) (B τ : CMat (Lab r)) (ρ : ℕ → ℝ → CMat (Lab r)),
      Fintype.card (Lab r) = deadlineLevels n T ∧
      (∀ w, star (runU U w)*runU U w=1) ∧ (-1 ≤ B ∧ B ≤ 1) ∧
      (∀ i, ρ i 1 + ρ i (-1) = (2:ℂ) • τ) ∧
      ∀ i, i<n → ∀ s, |s|=1 → 0 ≤ ρ i s ∧ trace (ρ i s)=1 ∧
        ∀ w : List ℕ, w.length ≤ T → (∀ k ∈ w, k+1<n) →
          trace (runU U w * ρ i s * star (runU U w) * B) = ((s * run w i : ℝ):ℂ) := by
  let m := max 2 (min n (T+1))
  have hm : 2 ≤ m := le_max_left _ _
  refine ⟨m/2,pulse m,gamma (m/2) 0,_,spinLoad m,?_,sweepUnit m,spinDetector _,spinMid m,
    fun i hi s h => ⟨spinPos _ _ _ h,spinTrace hm i s,fun w t valid =>
    through n T m hm (by unfold m; omega) w t valid i hi s⟩⟩
  simp only [Lab,Fintype.card_finset,Fintype.card_fin,deadlineLevels]
  split
  · rw [show m/2=1 by unfold m; omega,pow_one]
  · rw [show m=min n (T+1) by unfold m; omega]
end
end RotationMemory
end

/- Collapse -/
section
/- Compact convex identity fibres of finite-dimensional operator monoids. -/
noncomputable section
namespace Rotation
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
abbrev Op (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] := V →L[ℝ] V

theorem fixed (S : Set (Op V)) (one : 1 ∈ S) (comp : ∀ x ∈ S, ∀ y ∈ S, x*y ∈ S)
    (compact : IsCompact S) (convex : Convex ℝ S) (x : Op V) (hx : x ∈ S) :
    ∃ y ∈ S, x*y = y := by
  obtain ⟨y,hy,hm⟩ := compact.exists_isMinOn ⟨1,one⟩
    (f := fun z => ‖x*z-z‖) (by fun_prop)
  refine ⟨y,hy,?_⟩
  by_contra hn
  have hp := norm_pos_iff.mpr (sub_ne_zero.mpr hn)
  obtain ⟨b,_,hb⟩ := compact.exists_isMaxOn ⟨1,one⟩
    (f := fun z => ‖z-1‖) (by fun_prop)
  obtain ⟨n,hnn⟩ := exists_nat_gt (‖b-1‖ / ‖x*y-y‖)
  have hn0 : 0 < (n:ℝ) := lt_of_le_of_lt (by positivity) hnn
  have hpw (i : ℕ) : x^i ∈ S := by
    induction i with
    | zero => simpa using one
    | succ i ih => rw [pow_succ]; exact comp _ ih _ hx
  let a := ∑ i ∈ Finset.range n, (n:ℝ)⁻¹ • (x^i)
  have ha : a ∈ S := by
    apply convex.sum_mem (fun _ _ => by positivity) _ (fun i _ => hpw i)
    simp [hn0.ne']
  have tel : x*a-a = (n:ℝ)⁻¹ • (x^n-1) := by
    unfold a
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    have eq := Finset.sum_range_sub (fun i => (n:ℝ)⁻¹ • (x^i)) n
    simp only [mul_smul_comm, ← pow_succ', eq, pow_zero, smul_sub]
  have low : ‖x*y-y‖ ≤ ‖x*a-a‖ := hm ha
  rw [tel,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hn0),
      inv_mul_eq_div,le_div_iff₀ hn0] at low
  have high : ‖x^n-1‖ ≤ ‖b-1‖ := hb (hpw n)
  rw [div_lt_iff₀ hp] at hnn
  exact (not_lt_of_ge (low.trans high)) (by rwa [mul_comm] at hnn)

def ran (x : Op V) := LinearMap.range x.toLinearMap

variable [FiniteDimensional ℝ V]

theorem collapse (S : Set (Op V)) (one : 1 ∈ S) (comp : ∀ x ∈ S, ∀ y ∈ S, x*y ∈ S)
    (compact : IsCompact S) (convex : Convex ℝ S) :
    ∃ e ∈ S, e*e=e ∧ ∀ x ∈ S, e*x*e=e := by
  classical
  let r := fun x : Op V => Module.finrank ℝ (ran x)
  have he : ∃ n, ∃ x ∈ S, r x = n := ⟨_,1,one,rfl⟩
  obtain ⟨e,em,er⟩ := Nat.find_spec he
  have sub (x : Op V) (xm : x ∈ S) (le : ran x ≤ ran e) : ran x = ran e := by
    apply Submodule.eq_of_le_of_finrank_le le
    change r e ≤ r x
    rw [er]
    exact Nat.find_min' he ⟨x,xm,rfl⟩
  have aux (x : Op V) (xm : x ∈ S) (le : ran x ≤ ran e) : x*e=e := by
    obtain ⟨y,ym,hy⟩ := fixed S one comp compact convex x xm
    have yl : ran y ≤ ran e := by
      rw [← hy]
      exact le_trans (LinearMap.range_comp_le_range y.toLinearMap x.toLinearMap) le
    ext v
    have mem : e v ∈ ran y := by rw [sub y ym yl]; exact ⟨v,rfl⟩
    obtain ⟨z,hz⟩ := mem
    change y z = e v at hz
    change x (e v) = e v
    rw [← hz]
    exact DFunLike.congr_fun hy z
  have ee := aux e em le_rfl
  refine ⟨e,em,ee,fun x xm => ?_⟩
  exact aux (e*x) (comp _ em _ xm) (LinearMap.range_comp_le_range x.toLinearMap e.toLinearMap)

end Rotation
end 
end

/- Word -/
section
noncomputable section
namespace Rotation
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
variable {G : Type} [Group G]

omit [FiniteDimensional ℝ V] in
theorem fibreMul (S : G → Set (Op V))
    (prod : ∀ g h, ∀ x ∈ S g, ∀ y ∈ S h, x*y ∈ S (g*h))
    (g h : G) (x : Op V) (hx : x ∈ closedConvexHull ℝ (S g))
    (y : Op V) (hy : y ∈ closedConvexHull ℝ (S h)) :
    x*y ∈ closedConvexHull ℝ (S (g*h)) := by
  let R := closedConvexHull ℝ (S (g*h))
  have left (z : Op V) (hz : z ∈ S g) : z*y ∈ R := by
    have sub : S h ⊆ (fun w => z*w) ⁻¹' R :=
      fun w hw => subset_closedConvexHull (prod g h z hz w hw)
    refine closedConvexHull_min sub ?_ (isClosed_closedConvexHull.preimage (by fun_prop)) hy
    intro a ha b hb r t hr ht hs
    change z*(r • a + t • b) ∈ R
    rw [mul_add, mul_smul_comm, mul_smul_comm]
    exact convex_closedConvexHull ha hb hr ht hs
  have sub : S g ⊆ (fun z => z*y) ⁻¹' R := fun z hz => left z hz
  refine closedConvexHull_min sub ?_ (isClosed_closedConvexHull.preimage (by fun_prop)) hx
  intro a ha b hb r t hr ht hs
  change (r • a + t • b)*y ∈ R
  rw [add_mul, smul_mul_assoc, smul_mul_assoc]
  exact convex_closedConvexHull ha hb hr ht hs

variable [TopologicalSpace G] [CompactSpace G] [T2Space G] [ContinuousMul G]

/-- On all dense words, pass simultaneously from possibly irreversible letters to
a continuous action whose identity is an idempotent. No covariance of letters. -/
theorem wordReduction {W : Type} [Monoid W] (rot : W →* G) (act : W →* Op V)
    (dense : DenseRange rot) (A : Set (Op V)) (compact : IsCompact A)
    (conv : Convex ℝ A) (physical : ∀ w, act w ∈ A)
    (P : G → Op V → Prop) (closed : IsClosed {p : G × Op V | P p.1 p.2})
    (mix : ∀ g, Convex ℝ {x | P g x}) (ok : ∀ w, P (rot w) (act w)) :
    ∃ F : G → Op V, Continuous F ∧ (∀ g, F g ∈ A ∧ P g (F g)) ∧
      ∀ g h, F g * F h = F (g*h) := by
  classical
  let R := (MonoidHom.mrange (rot.prod act)).topologicalClosure
  have base : ∀ w, (rot w,act w) ∈ R :=
    fun w => subset_closure (s := Set.range (rot.prod act)) (show (rot w,act w) ∈ Set.range ⇑(rot.prod act) from ⟨w,rfl⟩)
  have sub : (R : Set (G × Op V)) ⊆ Set.univ ×ˢ A :=
    closure_minimal (fun _ ⟨w,hw⟩ => hw ▸
      (show (rot.prod act) w ∈ Set.univ ×ˢ A from ⟨Set.mem_univ _, physical w⟩))
      (isClosed_univ.prod compact.isClosed)
  have cp : IsCompact (R : Set (G × Op V)) :=
    (isCompact_univ.prod compact).of_isClosed_subset isClosed_closure sub
  have agree : (R : Set (G × Op V)) ⊆ {p | P p.1 p.2} := by
    apply closure_minimal _ closed
    rintro _ ⟨w,rfl⟩
    exact ok w
  let S := fun g => {x : Op V | (g,x) ∈ R}
  have ne (g : G) : (S g).Nonempty := by
    have m : g ∈ Prod.fst '' (R : Set (G × Op V)) :=
      closure_minimal (show Set.range rot ⊆ Prod.fst '' (R : Set (G × Op V)) from Set.range_subset_iff.mpr fun w => ⟨(rot w,act w),base w,rfl⟩)
        (cp.image continuous_fst).isClosed (dense g)
    obtain ⟨⟨u,x⟩,hx,rfl⟩ := m
    exact ⟨x,hx⟩
  let C := fun g => closedConvexHull ℝ (S g)
  have ca (g : G) : C g ⊆ A :=
    closedConvexHull_min (fun _ h => (sub h).2) conv compact.isClosed
  have co (g : G) : C g ⊆ {x | P g x} :=
    closedConvexHull_min (fun _ h => agree h) (mix g)
      (closed.preimage (continuous_const.prodMk continuous_id))
  have cm := fibreMul S (fun _ _ _ h _ k => R.mul_mem h k)
  have c1 : (1 : Op V) ∈ C 1 := subset_closedConvexHull (show (1:Op V) ∈ S 1 from R.one_mem)
  obtain ⟨e,he,ee,absorb⟩ := collapse (C 1) c1
    (fun x hx y hy => by simpa using cm 1 1 x hx y hy)
    (compact.of_isClosed_subset isClosed_closedConvexHull (ca 1)) convex_closedConvexHull
  have sand (g : G) (x : Op V) (hx : x ∈ C g) : e*x*e ∈ C g := by
    simpa [C] using cm (1*g) 1 _ (cm 1 g e he x hx) e he
  have cancel (g : G) (x y : Op V) (hx : x ∈ C g) (hy : y ∈ C g⁻¹) :
      (e*x*e)*(e*y*e)=e := by
    have m : x*(e*y*e) ∈ C 1 := by simpa [C] using cm g g⁻¹ x hx _ (sand _ _ hy)
    rw [mul_assoc (e*x), ← mul_assoc e (e*y), ← mul_assoc e e y, ee]
    simpa only [mul_assoc,ee] using absorb _ m
  have unique (g : G) (x y : Op V) (hx : x ∈ C g) (hy : y ∈ C g) :
      e*x*e=e*y*e := by
    obtain ⟨z,hz⟩ := ne g⁻¹
    have hz' : z ∈ C g⁻¹ := subset_closedConvexHull hz
    have r : (e*z*e)*(e*y*e) = e := cancel g⁻¹ z y hz' (by simpa)
    calc
      _ = (e*x*e)*((e*z*e)*(e*y*e)) := by rw [r,mul_assoc (e*x),ee]
      _ = _ := by rw [← mul_assoc, cancel g x z hx hz', ← mul_assoc, ← mul_assoc, ee]
  choose f hf using ne
  have mem (g : G) : f g ∈ C g := subset_closedConvexHull (hf g)
  let F := fun g => e*f g*e
  refine ⟨F,?_,fun g => ⟨ca _ (sand _ _ (mem g)),co _ (sand _ _ (mem g))⟩,?_⟩
  · rw [continuous_iff_isClosed]
    intro B hB
    have eq : F ⁻¹' B = Prod.fst '' ((R : Set (G × Op V)) ∩
        (fun p : G × Op V => e*p.2*e) ⁻¹' B) := by
      ext g
      constructor
      · exact fun h => ⟨(g,f g),⟨hf g,h⟩,rfl⟩
      · rintro ⟨⟨g,x⟩,⟨hx,h⟩,rfl⟩
        change e*f g*e ∈ B
        rw [unique g (f g) x (mem g) (subset_closedConvexHull (show x ∈ S g from hx))]
        exact h
    rw [eq]
    exact ((cp.inter_right (hB.preimage (by fun_prop))).image continuous_fst).isClosed
  · intro g h
    have m : F g * F h ∈ C (g*h) := cm g h _ (sand _ _ (mem g)) _ (sand _ _ (mem h))
    have a := unique _ _ _ m (mem (g*h))
    simpa only [F,mul_assoc,ee,← mul_assoc e e] using a
end Rotation
end 
end

/- Detector -/
section
noncomputable section
namespace Rotation
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
variable {G : Type} [Group G] [TopologicalSpace G] [CompactSpace G] [T2Space G] [ContinuousMul G]

/-- Simultaneous reduction with one fixed detector. The tolerance is in mean units. -/
theorem detectorReduction {W I : Type} [Monoid W] (rot : W →* G) (act : W →* Op V)
    (dense : DenseRange rot) (A : Set (Op V)) (compact : IsCompact A)
    (conv : Convex ℝ A) (physical : ∀ w, act w ∈ A)
    (load : I → V) (readout : V →L[ℝ] ℝ) (ideal : I → G → ℝ)
    (target : ∀ i, Continuous (ideal i)) (tol : ℝ)
    (ok : ∀ w i, |readout (act w (load i)) - ideal i (rot w)| ≤ tol) :
    ∃ F : G → Op V, Continuous F ∧ (∀ g, F g ∈ A) ∧
      (∀ g h, F g * F h = F (g*h)) ∧
      (∀ g i, |readout (F g (load i)) - ideal i g| ≤ tol) ∧
      (∀ g, F g⁻¹ * F g = F 1 ∧ F g * F g⁻¹ = F 1) ∧
      (∀ g v, F 1 (F g v) = F g v ∧ F g (F 1 v) = F g v) := by
  let P := fun g (x : Op V) => ∀ i, |readout (x (load i)) - ideal i g| ≤ tol
  have cl : IsClosed {p : G × Op V | P p.1 p.2} := by
    unfold P
    rw [Set.ofPred_forall]
    apply isClosed_iInter
    intro i
    apply isClosed_le _ continuous_const
    have hc := target i
    fun_prop
  have cv (g : G) : Convex ℝ {x | P g x} := by
    intro x hx y hy a b ha hb hab i
    change |readout ((a • x + b • y) (load i)) - ideal i g| ≤ tol
    simp only [add_apply, smul_apply, map_add,
      map_smul,smul_eq_mul]
    obtain ⟨x1,x2⟩ := abs_le.mp (hx i)
    obtain ⟨y1,y2⟩ := abs_le.mp (hy i)
    apply abs_le.mpr
    constructor
    · linarith only [congrArg (fun r => r*(ideal i g-tol)) hab,
        mul_le_mul_of_nonneg_left x1 ha, mul_le_mul_of_nonneg_left y1 hb]
    · linarith only [congrArg (fun r => r*(ideal i g+tol)) hab,
        mul_le_mul_of_nonneg_left x2 ha, mul_le_mul_of_nonneg_left y2 hb]
  obtain ⟨F,hf,pa,m⟩ := wordReduction rot act dense A compact conv physical P cl cv ok
  refine ⟨F,hf,fun g => (pa g).1,m,fun g => (pa g).2,?_,?_⟩
  · intro g
    simp [m]
  · intro g v
    rw [← mul_apply_eq_comp, ← mul_apply_eq_comp,
        m, m, one_mul, mul_one]
    exact ⟨rfl,rfl⟩
end Rotation
end 
end

/- Signs -/
section
noncomputable section
namespace Rotation
open Finset
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {G H I : Type} [Group G] [Group H] [Fintype H]

structure Signs (G H I : Type) [Group G] [Group H] where
  embed : H →* G
  χ : I → H →* ℝ
  square : ∀ i h, χ i h * χ i h = 1

variable (a : Signs G H I) (F : G → Op V) (ρ : I → ℝ → V)

def twirl (i : I) (s : ℝ) : V :=
  (Fintype.card H : ℝ)⁻¹ • ∑ h, F (a.embed h) (ρ i (s * a.χ i h))

def forget : Op V :=
  (Fintype.card H : ℝ)⁻¹ • ∑ h, F (a.embed h)

theorem common (i : I) :
    twirl a F ρ i 1 + twirl a F ρ i (-1) =
      forget a F (ρ i 1 + ρ i (-1)) := by
  unfold twirl forget
  rw [← smul_add, ← sum_add_distrib, smul_apply, sum_apply]
  congr 1
  apply sum_congr rfl
  intro h _
  have h1 : a.χ i h = 1 ∨ a.χ i h = -1 := by
    have hh := a.square i h
    apply eq_or_eq_neg_of_sq_eq_sq
    simpa [pow_two] using hh
  rcases h1 with q|q <;> simp [q,add_comm]

theorem equivariant (m : ∀ g h, F g * F h = F (g*h)) (i : I) (s : ℝ) (h : H) :
    F (a.embed h) (twirl a F ρ i s) = twirl a F ρ i (s * a.χ i h) := by
  unfold twirl
  rw [map_smul,map_sum]
  congr 1
  symm
  rw [← Equiv.sum_comp (Equiv.mulLeft h) (fun u =>
    F (a.embed u) (ρ i (s * a.χ i h * a.χ i u)))]
  apply sum_congr rfl
  intro k _
  rw [show Equiv.mulLeft h k = h*k from rfl, map_mul, map_mul, ← m, mul_apply_eq_comp]
  rw [← mul_assoc (s * _), mul_assoc s, a.square, mul_one]

theorem forgetPhysical (A : Set (Op V)) (cv : Convex ℝ A) (phys : ∀ g, F g ∈ A) :
    forget a F ∈ A := by
  unfold forget
  rw [smul_sum]
  apply cv.sum_mem (fun _ _ => by positivity) _ (fun _ _ => phys _)
  simp [Fintype.card_ne_zero]

theorem sameError (m : ∀ g h, F g * F h = F (g*h))
    (B : V →L[ℝ] ℝ) (target : I → G → ℝ)
    (sign : ∀ i g h, target i (g*a.embed h) = a.χ i h * target i g)
    (δ : ℝ) (ok : ∀ g i s, s*s=1 → |B (F g (ρ i s)) - s*target i g| ≤ δ)
    (g : G) (i : I) (s : ℝ) (hs : s*s=1) :
    |B (F g (twirl a F ρ i s)) - s*target i g| ≤ δ := by
  let v := fun h => B (F g (F (a.embed h) (ρ i (s * a.χ i h))))
  have bounds (h : H) : |v h - s * target i g| ≤ δ := by
    have u := ok (g*a.embed h) i (s * a.χ i h)
      (by rw [mul_mul_mul_comm, hs, a.square, one_mul])
    rw [← m, mul_apply_eq_comp, sign, ← mul_assoc (s * _), mul_assoc s, a.square, mul_one] at u
    exact u
  have N : 0 < (Fintype.card H:ℝ) := by exact_mod_cast (Fintype.card_pos (α:=H))
  unfold twirl
  simp only [map_smul,map_sum,smul_eq_mul]
  change |(Fintype.card H:ℝ)⁻¹ * ∑ h, v h - s*target i g| ≤ δ
  have low := sum_le_sum (s:=univ) (fun h _ =>
    show s*target i g - δ ≤ v h by linarith [(abs_le.mp (bounds h)).1])
  have high := sum_le_sum (s:=univ) (fun h _ =>
    show v h ≤ δ+s*target i g by linarith [(abs_le.mp (bounds h)).2])
  simp only [sum_const, card_univ, nsmul_eq_mul] at low high
  rw [inv_mul_eq_div]
  exact abs_le.mpr ⟨by linarith [(le_div_iff₀ N).mpr (by rw [mul_comm]; exact low :
    (s * target i g - δ) * (Fintype.card H:ℝ) ≤ ∑ h, v h)],
    by linarith [(div_le_iff₀ N).mpr (by rw [mul_comm]; exact high :
    (∑ h, v h) ≤ (δ + s * target i g) * (Fintype.card H:ℝ))]⟩
end Rotation
end 
end

/- Reduction -/
section
noncomputable section
namespace Rotation
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
variable {G H I : Type} [Group G] [TopologicalSpace G] [CompactSpace G]
  [T2Space G] [ContinuousMul G] [Group H] [Fintype H]

/-- Dense command words to a reversible corner, one common preprocessing
of all midpoints, and exactly covariant signed loads with the original error.
Neither the actions nor the original signed loads are assumed covariant. -/
theorem reduceWords {W : Type} [Monoid W] (rot : W →* G) (act : W →* Op V)
    (dense : DenseRange rot) (A : Set (Op V)) (compact : IsCompact A)
    (conv : Convex ℝ A) (physical : ∀ w, act w ∈ A)
    (states : Set V) (cv : Convex ℝ states) (pos : ∀ f ∈ A, ∀ x ∈ states, f x ∈ states)
    (ρ : I → ℝ → V) (load : ∀ i s, s*s=1 → ρ i s ∈ states) (B : V →L[ℝ] ℝ) (x : I → G → ℝ)
    (target : ∀ i, Continuous (x i)) (a : Signs G H I)
    (sign : ∀ i g h, x i (g*a.embed h) = a.χ i h * x i g)
    (v : ℝ) (ok : ∀ w i s, s*s=1 → |B (act w (ρ i s)) - s*x i (rot w)| ≤ 1-v) :
    ∃ (F : G → Op V) (M : Op V) (σ : I → ℝ → V),
      Continuous F ∧ (∀ g, F g ∈ A) ∧ M ∈ A ∧
      (∀ i s, s*s=1 → σ i s ∈ states) ∧
      (∀ g h, F g * F h = F (g*h)) ∧
      (∀ i, σ i 1 + σ i (-1) = M (ρ i 1 + ρ i (-1))) ∧
      (∀ i s h, F (a.embed h) (σ i s) = σ i (s * a.χ i h)) ∧
      (∀ g i s, s*s=1 → |B (F g (σ i s)) - s*x i g| ≤ 1-v) ∧
      (∀ g i, x i g = 1 → 2*v ≤ B (F g (σ i 1 - σ i (-1)))) := by
  let J := I × {s : ℝ // s*s=1}
  obtain ⟨F,hf,pa,m,bound,_,_⟩ := detectorReduction rot act dense A compact conv physical
    (fun j : J => ρ j.1 j.2.val) B (fun j g => j.2.val * x j.1 g)
    (fun j => continuous_const.mul (target j.1)) (1-v)
    (fun w j => ok w j.1 _ j.2.property)
  have est := sameError a F ρ m B x sign (1-v)
    (fun g i s hs => bound g (i,⟨s,hs⟩))
  refine ⟨F,forget a F,twirl a F ρ,hf,pa,forgetPhysical a F A conv pa,?_,m,
    common a F ρ,equivariant a F ρ m,est,?_⟩
  · intro i s hs
    unfold twirl
    rw [Finset.smul_sum]
    apply cv.sum_mem (fun _ _ => by positivity) _ (fun h _ => pos _ (pa _) _
      (load _ _ (by rw [mul_mul_mul_comm, hs, a.square, one_mul])))
    simp [Fintype.card_ne_zero]
  intro g i hi
  rw [map_sub,map_sub]
  have e1 := (abs_le.mp (est g i 1 (by norm_num))).1
  have e2 := (abs_le.mp (est g i (-1) (by norm_num))).2
  rw [hi] at e1 e2
  linarith
end Rotation
end 
end

/- Channel -/
section
noncomputable section
namespace Rotation
open scoped MatrixOrder ComplexOrder Matrix.Norms.Operator
open Module
variable {n : Type} [Fintype n] [DecidableEq n]

abbrev Mat (n : Type) := Matrix n n ℂ

def Admissible (T : Op (Mat n)) : Prop :=
  (∀ (c : ℂ) x, T (c • x) = c • T x) ∧
  T 1 = 1 ∧ (∀ x, T (star x) = star (T x)) ∧
  (∀ x y, x ≤ y → T x ≤ T y) ∧
  (∀ x y, star (T x) * y + star y * T x ≤ T (star x*x) + star y*y)

set_option maxHeartbeats 650000
theorem toSchwarz (T : Op (Mat n)) (h : Admissible T) (x : Mat n) :
    star (T x) * T x ≤ T (star x*x) :=
  by have r := h.2.2.2.2 x (T x); rwa [add_le_add_iff_right] at r

theorem fromSchwarz (T : Op (Mat n))
    (h : ∀ x, star (T x) * T x ≤ T (star x*x)) (x y : Mat n) :
    star (T x) * y + star y * T x ≤ T (star x*x) + star y*y := by
  have sq : 0 ≤ star (T x-y) * (T x-y) := star_mul_self_nonneg _
  apply le_trans _ (add_le_add_left (h x) (star y*y))
  apply sub_nonneg.mp
  convert sq using 1
  rw [star_sub]
  noncomm_ring

theorem closedChannels : IsClosed {T : Op (Mat n) | Admissible T} := by
  unfold Admissible
  simp only [Set.ofPred_and,Set.ofPred_forall]
  refine IsClosed.inter (isClosed_iInter fun c => isClosed_iInter fun x => isClosed_eq ?_ ?_)
    (IsClosed.inter (isClosed_eq ?_ ?_) (IsClosed.inter
      (isClosed_iInter fun x => isClosed_eq ?_ ?_) (IsClosed.inter
      (isClosed_iInter fun x => isClosed_iInter fun y => ?_)
      (isClosed_iInter fun x => isClosed_iInter fun y => isClosed_le ?_ ?_))))
  all_goals try fun_prop
  exact isClosed_iInter fun _ => isClosed_le (f:=fun T : Op (Mat n) => T x) (g:=fun T : Op (Mat n) => T y) (by fun_prop) (by fun_prop)

theorem mixedChannels : Convex ℝ {T : Op (Mat n) | Admissible T} := by
  intro T h U k a b ha hb ab
  change Admissible T at h
  change Admissible U at k
  have scale (x : Mat n) : a • x + b • x = x := by rw [← add_smul,ab,one_smul]
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro c x
    simp only [add_apply,smul_apply,h.1,k.1,smul_add,smul_comm c]
  · simp only [add_apply,smul_apply,h.2.1,k.2.1,scale]
  · intro x
    simp only [add_apply,smul_apply,h.2.2.1,k.2.2.1,star_add,star_smul,star_trivial]
  · intro x y xy
    simp only [add_apply,smul_apply]
    exact add_le_add (smul_le_smul_of_nonneg_left (h.2.2.2.1 x y xy) ha)
      (smul_le_smul_of_nonneg_left (k.2.2.2.1 x y xy) hb)
  · intro x y
    have t := add_le_add (smul_le_smul_of_nonneg_left (h.2.2.2.2 x y) ha)
      (smul_le_smul_of_nonneg_left (k.2.2.2.2 x y) hb)
    simp only [add_apply,smul_apply,star_add,star_smul,star_trivial,add_mul,mul_add,
      smul_mul_assoc,mul_smul_comm]
    simp only [smul_add] at t
    rw [add_add_add_comm] at t
    apply t.trans
    rw [add_add_add_comm,scale]
end Rotation
end 
end

/- Physical -/
section
noncomputable section
namespace Rotation
open scoped MatrixOrder ComplexOrder Matrix.Norms.Operator
open Module
variable {n : Type} [Fintype n] [DecidableEq n]
variable {G : Type} [Group G] [TopologicalSpace G] [CompactSpace G] [T2Space G] [ContinuousMul G]

def complexify (T : Op (Mat n)) (h : Admissible T) : End ℂ (Mat n) where
  toFun := T
  map_add' := map_add T
  map_smul' := h.1

/-- Heisenberg order. Use the opposite word monoid or the inverse target
rotation when the laboratory writes earlier commands on the right.
Every admissibility and error hypothesis below concerns original words. -/
theorem physicalReduction {W I : Type} [Monoid W] (π : W →* G)
    (T : W →* Op (Mat n)) (dense : DenseRange π)
    (radius : ℝ) (bounded : ∀ w, ‖T w‖ ≤ radius)
    (lin : ∀ w (c : ℂ) x, T w (c • x) = c • T w x)
    (unit : ∀ w, T w 1 = 1) (starT : ∀ w x, T w (star x) = star (T w x))
    (mono : ∀ w, Monotone (T w))
    (schwarz : ∀ w x, star (T w x) * T w x ≤ T w (star x*x))
    (B : Mat n) (ρ : I → Mat n →L[ℝ] ℝ) (ideal : I → G → ℝ)
    (target : ∀ i, Continuous (ideal i)) (δ : ℝ)
    (word : ∀ w i, |ρ i (T w B) - ideal i (π w)| ≤ δ) :
    ∃ F : G → Op (Mat n), Continuous F ∧ (∀ g, Admissible (F g)) ∧
      (∀ g i, |ρ i (F g B) - ideal i g| ≤ δ) ∧
      (∀ g h x, F g (F h x) = F (g*h) x) ∧
      (∀ x y z, F 1 x = x → F 1 z = z →
        F 1 (F 1 (x*y)*z) = F 1 (x*F 1 (y*z))) ∧
      ∀ g x y, F 1 x = x → F 1 y = y → F 1 (F g x * F g y) = F g (F 1 (x*y)) := by
  let A := Metric.closedBall (0 : Op (Mat n)) radius ∩ {T | Admissible T}
  have cp : IsCompact A := (isCompact_closedBall _ _).inter_right closedChannels
  have cv : Convex ℝ A := (convex_closedBall _ _).inter mixedChannels
  have ph (w : W) : T w ∈ A := by
    refine ⟨?_,lin w,unit w,starT w,fun _ _ h => mono w h,fromSchwarz _ (schwarz w)⟩
    simpa [Metric.mem_closedBall] using bounded w
  let P := fun g (f : Op (Mat n)) => ∀ i, |ρ i (f B) - ideal i g| ≤ δ
  have cl : IsClosed {p : G × Op (Mat n) | P p.1 p.2} := by
    unfold P
    rw [Set.ofPred_forall]
    apply isClosed_iInter
    intro i
    have h := target i
    apply isClosed_le _ continuous_const
    fun_prop
  have cm (g : G) : Convex ℝ {f | P g f} := by
    intro f hf k hk a b ha hb hab i
    change |ρ i ((a • f + b • k) B) - ideal i g| ≤ δ
    simp only [add_apply,smul_apply,map_add,map_smul,smul_eq_mul]
    obtain ⟨u,v⟩ := abs_le.mp (hf i)
    obtain ⟨r,s⟩ := abs_le.mp (hk i)
    apply abs_le.mpr
    constructor
    · linarith only [congrArg (fun t => t*(ideal i g-δ)) hab,
        mul_le_mul_of_nonneg_left u ha,mul_le_mul_of_nonneg_left r hb]
    · linarith only [congrArg (fun t => t*(ideal i g+δ)) hab,
        mul_le_mul_of_nonneg_left v ha,mul_le_mul_of_nonneg_left s hb]
  obtain ⟨F,hc,ok,m⟩ := wordReduction π T dense A cp cv ph P cl cm word
  have good (g : G) : Admissible (F g) := (ok g).1.2
  have mul (g h : G) (x : Mat n) : F g (F h x) = F (g*h) x :=
    DFunLike.congr_fun (m g h) x
  refine ⟨F,hc,good,fun g => (ok g).2,mul,?_⟩
  exact observableAction (fun g => complexify (F g) (good g)) mul
    (fun g _ _ => (good g).2.2.2.1 _ _) (fun g => (good g).2.2.1)
    (fun g => toSchwarz _ (good g))
end Rotation
end 
end

/- Kraus -/
section
noncomputable section
namespace Rotation
open scoped MatrixOrder ComplexOrder Matrix.Norms.Operator
variable {n : Type} [Fintype n] [DecidableEq n]
set_option maxHeartbeats 850000
theorem krausAdmissible {κ : Type} [Fintype κ] (K : κ → Mat n)
    (T : Op (Mat n)) (h : ∀ x, T x = ∑ i, star (K i) * x * K i)
    (u : ∑ i, star (K i) * K i = 1) : Admissible T := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro c x
    simp [h, Finset.smul_sum]
  · simpa [h] using u
  · intro x
    simp [h,star_sum,mul_assoc]
  · intro x y le
    rw [h,h]
    exact Finset.sum_le_sum fun i _ => star_left_conjugate_le_conjugate le _
  · intro x y
    have term (k : Mat n) :
        star (star k*x*k)*y + star y*(star k*x*k) ≤
        star k*(star x*x)*k + star y*(star k*k)*y := by
      apply sub_nonneg.mp
      convert star_mul_self_nonneg (x*k-k*y) using 1
      simp only [star_sub,star_mul,star_star]
      noncomm_ring
    have b := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => term (K i))
    simp only [Finset.sum_add_distrib,← Finset.sum_mul,← Finset.mul_sum,← star_sum,u,mul_one] at b
    simpa only [h] using b

open Finset
theorem rowBound (A : Mat n) (r : ℝ) (hr : 0 ≤ r) (le : ∀ i j, ‖A i j‖ ≤ r) :
    ‖A‖ ≤ (Fintype.card n : ℝ)*r := by
  rw [Matrix.linfty_opNorm_def]
  change _ ≤ ((⟨(Fintype.card n : ℝ)*r,by positivity⟩ : NNReal) : ℝ)
  apply NNReal.coe_le_coe.mpr
  apply Finset.sup_le
  intro i _
  apply NNReal.coe_le_coe.mp
  simp only [NNReal.coe_sum,coe_nnNorm]
  change _ ≤ (Fintype.card n : ℝ)*r
  simpa using sum_le_sum (s:=univ) (fun j _ => le i j)

theorem krausBound {κ : Type} [Fintype κ] (K : κ → Mat n)
    (T : Op (Mat n)) (h : ∀ x, T x = ∑ i, star (K i) * x * K i)
    (u : ∑ i, star (K i) * K i = 1) : ‖T‖ ≤ (Fintype.card n : ℝ)^3 := by
  let e := fun i => ∑ b, ∑ a, ‖K i a b‖^2
  have total : ∑ i, e i = (Fintype.card n : ℝ) := by
    unfold e
    rw [sum_comm]
    have one (b : n) : ∑ i, ∑ a, ‖K i a b‖^2 = 1 := by
      have d := congrArg (fun A : Mat n => (A b b).re) u
      simp only [Matrix.sum_apply,Matrix.mul_apply,Matrix.star_apply,Complex.star_def,
        Complex.re_sum,Complex.conj_mul',← Complex.ofReal_pow,Complex.ofReal_re,
        Matrix.one_apply_eq,Complex.one_re] at d
      exact d
    simp [one]
  apply T.opNorm_le_bound (by positivity)
  intro x
  rw [h]
  apply (norm_sum_le _ _).trans
  let m := (Fintype.card n : ℝ)
  calc
    _ ≤ ∑ i, m^2*e i*‖x‖ := by
      apply sum_le_sum
      intro i _
      have ep : 0 ≤ e i := by unfold e; positivity
      have le (a b : n) : ‖K i a b‖ ≤ Real.sqrt (e i) := by
        apply Real.le_sqrt_of_sq_le
        exact (single_le_sum (f:=fun a => ‖K i a b‖^2) (fun a _ => sq_nonneg _) (mem_univ a)).trans
          (single_le_sum (f:=fun b => ∑ a, ‖K i a b‖^2) (fun b _ => by positivity) (mem_univ b))
      have L := rowBound (K i) _ (Real.sqrt_nonneg _) le
      have R := rowBound (star (K i)) (Real.sqrt (e i)) (Real.sqrt_nonneg _)
        (fun a b => by simpa [Matrix.star_apply] using le b a)
      refine (norm_mul_le _ _).trans ((mul_le_mul
        ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right R (norm_nonneg _)))
        L (norm_nonneg _) (by positivity)).trans ?_)
      unfold m
      apply le_of_eq
      rw [show (Fintype.card n:ℝ)^2*e i*‖x‖ =
        (Fintype.card n:ℝ)^2*(Real.sqrt (e i))^2*‖x‖ by rw [Real.sq_sqrt ep]]
      ring
    _ = _ := by rw [← sum_mul, ← mul_sum,total]; unfold m; ring
variable {G : Type} [Group G] [TopologicalSpace G] [CompactSpace G] [T2Space G] [ContinuousMul G]

def HasKraus (T : Op (Mat n)) : Prop :=
  ∃ κ : Type, ∃ _ : Fintype κ, ∃ K : κ → Mat n,
    (∀ x, T x = ∑ i, star (K i) * x * K i) ∧ ∑ i, star (K i) * K i = 1

theorem krausProduct {S T : Op (Mat n)} (a : HasKraus S) (b : HasKraus T) :
    HasKraus (S*T) := by
  obtain ⟨ι,_,K,h,u⟩ := a
  obtain ⟨κ,_,L,g,v⟩ := b
  have eq (x : Mat n) : (S*T) x =
      ∑ p : ι × κ, star (L p.2 * K p.1) * x * (L p.2 * K p.1) := by
    change S (T x) = _
    rw [h,g,Fintype.sum_prod_type]
    simp only [Finset.mul_sum,Finset.sum_mul,star_mul,mul_assoc]
  refine ⟨ι × κ,inferInstance,fun p => L p.2 * K p.1,eq,?_⟩
  have z := eq 1
  change S (T 1) = _ at z
  rw [(krausAdmissible L T g v).2.1,(krausAdmissible K S h u).2.1] at z
  simpa using z.symm

theorem krausWords {W : Type} [Monoid W] (T : W →* Op (Mat n)) (letters : Set W)
    (gen : Submonoid.closure letters = ⊤) (a : ∀ w ∈ letters, HasKraus (T w))
    (w : W) : HasKraus (T w) := by
  have h : w ∈ Submonoid.closure letters := by rw [gen]; trivial
  induction h using Submonoid.closure_induction with
  | mem w hw => exact a w hw
  | one =>
    rw [map_one]
    exact ⟨Unit,inferInstance,fun _ => 1,by simp,by simp⟩
  | mul x y _ _ hx hy => rw [map_mul]; exact krausProduct hx hy

theorem krausReduction {W I : Type} [Monoid W] (π : W →* G)
    (T : W →* Op (Mat n)) (dense : DenseRange π)
    (letters : Set W) (gen : Submonoid.closure letters = ⊤)
    (channels : ∀ w ∈ letters, HasKraus (T w))
    (B : Mat n) (ρ : I → Mat n →L[ℝ] ℝ) (ideal : I → G → ℝ)
    (target : ∀ i, Continuous (ideal i)) (δ : ℝ)
    (word : ∀ w i, |ρ i (T w B) - ideal i (π w)| ≤ δ) :
    ∃ F : G → Op (Mat n), Continuous F ∧ (∀ g, Admissible (F g)) ∧
      (∀ g i, |ρ i (F g B) - ideal i g| ≤ δ) ∧
      (∀ g h x, F g (F h x) = F (g*h) x) ∧
      (∀ x y z, F 1 x = x → F 1 z = z →
        F 1 (F 1 (x*y)*z) = F 1 (x*F 1 (y*z))) ∧
      ∀ g x y, F 1 x = x → F 1 y = y → F 1 (F g x * F g y) = F g (F 1 (x*y)) := by
  have good (w : W) : Admissible (T w) := by
    obtain ⟨_,_,K,h,u⟩ := krausWords T letters gen channels w
    exact krausAdmissible K _ h u
  have bound (w : W) : ‖T w‖ ≤ (Fintype.card n : ℝ)^3 := by
    obtain ⟨_,_,K,h,u⟩ := krausWords T letters gen channels w
    exact krausBound K _ h u
  exact physicalReduction π T dense _ bound (fun w => (good w).1)
    (fun w => (good w).2.1) (fun w => (good w).2.2.1)
    (fun w _ _ => (good w).2.2.2.1 _ _) (fun w => toSchwarz _ (good w))
    B ρ ideal target δ word
end Rotation
end 
end

/- Walsh -/
section
namespace SignMemory
open Finset
noncomputable section
variable {m : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
abbrev Bits (m : ℕ) := Fin m → Bool
def sg (x : Bits m) (i : Fin m) : ℝ := if x i then 1 else -1
def ch (x : Bits m) (S : Finset (Fin m)) := ∏ i ∈ S, sg x i
def change (S : Finset (Fin m)) (i : Fin m) :=
  if i ∈ S then S.erase i else insert i S

theorem charStep (x : Bits m) (S : Finset (Fin m)) (i : Fin m) :
    ch x (change S i) = ch x S * sg x i := by
  unfold change ch
  split
  · rename_i h
    have k : sg x i * sg x i = 1 := by unfold sg; split <;> norm_num
    conv_rhs => lhs; rw [← prod_erase_mul _ _ h]
    rw [mul_assoc,k,mul_one]
  · rename_i h
    rw [prod_insert h,mul_comm]

theorem balanced (S : Finset (Fin m)) (h : S.Nonempty) :
    ∑ x : Bits m, ch x S = 0 := by
  obtain ⟨i,hi⟩ := h
  let f := fun x : Bits m => fun j => if j=i then !(x j) else x j
  have inv : Function.Involutive f := by
    intro x; funext j; by_cases e : j=i <;> simp [f,e]
  have neg (x : Bits m) : ch (f x) S = -ch x S := by
    unfold ch
    rw [← prod_erase_mul _ _ hi,← prod_erase_mul S (sg x) hi]
    have e : ∏ j ∈ S.erase i, sg (f x) j = ∏ j ∈ S.erase i, sg x j :=
      prod_congr rfl (fun j hj => by simp [f,sg,(mem_erase.mp hj).1])
    rw [e,show sg (f x) i = -sg x i by unfold sg; simp [f]; cases x i <;> norm_num,mul_neg]
  have eq := Equiv.sum_comp (inv.toPerm) (fun x => ch x S)
  change ∑ x, ch (f x) S = _ at eq
  simp_rw [neg,sum_neg_distrib] at eq
  linarith

def pencil (A : Fin m → E →ₗ[ℝ] E) (x : Bits m) : E →ₗ[ℝ] E :=
  ∑ i, sg x i • A i

def coeff (A : Fin m → E →ₗ[ℝ] E) (u : E) (k : ℕ) (S : Finset (Fin m)) :=
  ∑ x : Bits m, ch x S • ((pencil A x)^k) u

theorem recurrence (A : Fin m → E →ₗ[ℝ] E) (u : E) (k : ℕ) (S : Finset (Fin m)) :
    coeff A u (k+1) S = ∑ i, A i (coeff A u k (change S i)) := by
  unfold coeff
  simp only [pow_succ',mul_apply_eq_comp,map_sum,map_smul,charStep]
  rw [sum_comm (f:=fun i x => (ch x S * sg x i) • A i ((pencil A x ^ k) u))]
  apply sum_congr rfl
  intro x _
  simp only [pencil,LinearMap.sum_apply,LinearMap.smul_apply,Finset.smul_sum,smul_smul]

theorem vanishes (A : Fin m → E →ₗ[ℝ] E) (u : E) (k : ℕ) (S : Finset (Fin m))
    (h : k < S.card) : coeff A u k S = 0 := by
  induction k generalizing S with
  | zero =>
    unfold coeff
    simp only [pow_zero,one_apply_eq_self,← Finset.sum_smul,balanced S (card_pos.mp h),zero_smul]
  | succ k ih =>
    rw [recurrence]
    apply sum_eq_zero
    intro i _
    have c : k < (change S i).card := by
      unfold change
      split
      · rename_i hi; rw [card_erase_of_mem hi]; omega
      · rename_i hi; rw [card_insert_of_notMem hi]; omega
    rw [ih _ c,map_zero]

theorem weighted (A : Fin m → E →ₗ[ℝ] E) (hc : ∀ i v, ‖A i v‖ ≤ ‖v‖)
    (u : E) (hu : ‖u‖ = 1) (t : ℝ) (ht : 0 < t)
    (K k : ℕ) (hk : k ≤ K) (S : Finset (Fin m)) :
    ‖coeff A u k S‖ ≤ (Fintype.card (Bits m):ℝ) * (m*t+K/t)^k * t^S.card := by
  let c := (m:ℝ)*t+K/t
  induction k generalizing S with
  | zero =>
    by_cases h : S = ∅
    · subst S
      simp [coeff,ch,← Nat.cast_smul_eq_nsmul ℝ,norm_smul,hu]
    rw [vanishes A u 0 S (card_pos.mpr (nonempty_iff_ne_empty.mpr h)),norm_zero]
    positivity
  | succ k ih =>
    by_cases hs : k+1 < S.card
    · rw [vanishes A u _ _ hs,norm_zero]; positivity
    let d := (Fintype.card (Bits m):ℝ)*c^k*t^S.card
    have dc : 0 ≤ d := by unfold d c; positivity
    rw [recurrence]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ i : Fin m, (d*t + if i ∈ S then d/t else 0) := by
        apply sum_le_sum
        intro i _
        apply (hc i _).trans
        apply (ih (by omega) (change S i)).trans
        unfold change
        split
        · rename_i hi
          refine le_trans ?_ (le_add_of_nonneg_left (mul_nonneg dc ht.le))
          apply le_of_eq
          rw [eq_div_iff ht.ne',mul_assoc,← pow_succ,card_erase_add_one hi]
        · rename_i hi
          rw [card_insert_of_notMem hi,add_zero,pow_succ,← mul_assoc]
      _ ≤ d*c := by
        rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
          ← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul]
        have h := mul_le_mul_of_nonneg_right
          (show (S.card:ℝ) ≤ K by exact_mod_cast (show S.card ≤ K by omega))
          (div_nonneg dc ht.le)
        unfold c
        rw [div_eq_mul_inv] at h ⊢; simp only [div_eq_mul_inv]; linarith
      _ = _ := by unfold d c; ring
end
end SignMemory
end

/- Moment -/
section
namespace SignMemory
open Finset
variable {m : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem squareMoment (T : E →ₗ[ℝ] E) (sym : T.IsSymmetric) (u : E) (k : ℕ) :
    inner ℝ u ((T^(2*k)) u) = ‖(T^k) u‖^2 := by
  rw [two_mul,pow_add,mul_apply_eq_comp,← sym.pow k,real_inner_self_eq_norm_sq]

theorem dyadic (T : E →ₗ[ℝ] E) (sym : T.IsSymmetric) (u : E) (unit : ‖u‖ = 1)
    (a : ℝ) (ha : 0 ≤ a) (lower : a ≤ inner ℝ u (T u)) (k : ℕ) :
    a^(2^k) ≤ inner ℝ u ((T^(2^k)) u) := by
  induction k with
  | zero => simpa
  | succ k ih =>
    have p := (abs_le.mp (abs_real_inner_le_norm u ((T^(2^k)) u))).2
    rw [unit,one_mul] at p
    rw [pow_succ' 2 k,squareMoment T sym, mul_comm (2:ℕ),pow_mul]
    exact pow_le_pow_left₀ (by positivity) (ih.trans p) 2

variable [FiniteDimensional ℝ E]
omit [FiniteDimensional ℝ E] in
theorem traceLower (T : E →ₗ[ℝ] E) (sym : T.IsSymmetric) (u : E) (unit : ‖u‖ = 1)
    (k : ℕ) (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E) :
    inner ℝ u ((T^(2*k)) u) ≤ ∑ i, inner ℝ (b i) ((T^(2*k)) (b i)) := by
  simp_rw [squareMoment T sym]
  rw [← b.sum_sq_norm_inner_right]
  apply sum_le_sum
  intro i _
  rw [← sym.pow k]
  apply pow_le_pow_left₀ (norm_nonneg _)
  rw [Real.norm_eq_abs]
  simpa [unit] using abs_real_inner_le_norm ((T^k) (b i)) u

theorem moment (A : Fin m → E →ₗ[ℝ] E) (hc : ∀ i v, ‖A i v‖ ≤ ‖v‖)
    (sym : ∀ i, (A i).IsSymmetric)
    (u : Bits m → E) (unit : ∀ x, ‖u x‖ = 1)
    (a : ℝ) (ha : 0 ≤ a) (readout : ∀ x, a ≤ inner ℝ (u x) (pencil A x (u x)))
    (t : ℝ) (ht : 0 < t) (r : ℕ) :
    let K : ℕ := 2^(r+1)
    a^K ≤ (Module.finrank ℝ E:ℝ) * (m*t+(K:ℝ)/t)^K := by
  let K : ℕ := 2^(r+1)
  let b := stdOrthonormalBasis ℝ E
  have s (x) : (pencil A x).IsSymmetric := by
    intro y z
    simp only [pencil,LinearMap.sum_apply,LinearMap.smul_apply,sum_inner,inner_sum,
      real_inner_smul_left,real_inner_smul_right]
    exact sum_congr rfl fun i _ => by rw [sym i y z]
  let N := (Fintype.card (Bits m):ℝ)
  have np : 0 < N := by unfold N; positivity
  apply le_of_mul_le_mul_left _ np
  change N * a^K ≤ N * ((Module.finrank ℝ E:ℝ) * (m*t+(K:ℝ)/t)^K)
  calc
    _ = ∑ _x : Bits m, a^K := by simp [N]
    _ ≤ ∑ x : Bits m, ∑ i, inner ℝ (b i) ((pencil A x ^ K) (b i)) := by
      apply sum_le_sum
      intro x _
      apply (dyadic _ (s x) _ (unit x) _ ha (readout x) (r+1)).trans
      unfold K
      rw [pow_succ' 2 r]
      exact traceLower _ (s x) _ (unit x) (2^r) b
    _ ≤ _ := by
      rw [sum_comm]
      have lim := fun i => weighted A hc (b i) (b.orthonormal.norm_eq_one i) t ht K K le_rfl ∅
      let z := N * (m*t+(K:ℝ)/t)^K
      have eq : N * ((Module.finrank ℝ E:ℝ) * (m*t+(K:ℝ)/t)^K) =
          ∑ _i : Fin (Module.finrank ℝ E), z := by simp [z]; ring
      rw [eq]
      apply sum_le_sum
      intro i _
      rw [← inner_sum]
      apply (abs_le.mp (abs_real_inner_le_norm _ _)).2.trans
      rw [b.orthonormal.norm_eq_one,one_mul]
      simpa [coeff,ch,z,N] using lim i

/-- Dimension lower bound from constant bias, without entropy or a
matrix exponential. The letter count is m and the bias is d. -/
theorem exponential (A : Fin m → E →ₗ[ℝ] E) (hc : ∀ i v, ‖A i v‖ ≤ ‖v‖)
    (sym : ∀ i, (A i).IsSymmetric)
    (u : Bits m → E) (unit : ∀ x, ‖u x‖ = 1)
    (d : ℝ) (hd : 0 < d) (readout : ∀ x, m*d ≤ inner ℝ (u x) (pencil A x (u x)))
    (size : 32 ≤ m*d^2) :
    m*d^2/32 ≤ Real.log (Module.finrank ℝ E) / Real.log 2 := by
  have mp : 0 < (m:ℝ) := by
    by_contra! bad
    nlinarith [mul_nonpos_of_nonpos_of_nonneg bad (sq_nonneg d)]
  obtain ⟨r,hk,big⟩ := exists_nat_pow_near (by linarith : 1 ≤ m*d^2/32)
    (by norm_num : (1:ℝ) < 2)
  let K : ℕ := 2^(r+1)
  have k : (K:ℝ) ≤ m*d^2/16 := by
    unfold K; push_cast; rw [pow_succ]; linarith
  have low : m*d^2/32 < (K:ℝ) := by unfold K; push_cast; exact big
  have h : m*(d/4)+(K:ℝ)/(d/4) ≤ m*d/2 := by
    rw [← le_sub_iff_add_le',div_le_iff₀ (by positivity : (0:ℝ)<d/4)]
    linarith
  have b := moment A hc sym u unit _ (by positivity : 0 ≤ m*d) readout _ (by positivity : 0 < d/4) r
  have pow : (2:ℝ)^K ≤ Module.finrank ℝ E := by
    apply le_of_mul_le_mul_right _ (by positivity : 0 < (m*d/2)^K)
    rw [← mul_pow,show 2*(m*d/2)=m*d by ring]
    exact b.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h K) (by positivity))
  have l := Real.log_le_log (by positivity) pow
  rw [Real.log_pow] at l
  exact low.le.trans ((le_div_iff₀ (Real.log_pos (by norm_num : (1:ℝ)<2))).mpr l)

/- Sum the bit scores before choosing the branch. The chosen branch
may depend on the prefix but is the same for every bit of that prefix. -/
omit [FiniteDimensional ℝ E] in
theorem branch {J : Type} [Fintype J] (T : E →ₗ[ℝ] E) (u : J → E)
    (norm : ∑ j, ‖u j‖^2 = 1) (a : ℝ)
    (score : a ≤ ∑ j, inner ℝ (u j) (T (u j))) :
    ∃ x, ‖x‖ = 1 ∧ a ≤ inner ℝ x (T x) := by
  have z : ∃ j, u j ≠ 0 := by
    by_contra! h
    simp [h] at norm
  obtain ⟨j,hj⟩ := z
  by_contra! bad
  have strict (k : J) (ne : u k ≠ 0) : inner ℝ (u k) (T (u k)) < a*‖u k‖^2 := by
    have p := norm_pos_iff.mpr ne
    have e := bad (‖u k‖⁻¹ • u k) (by rw [norm_smul,Real.norm_eq_abs,abs_of_pos
      (by positivity : 0 < ‖u k‖⁻¹),inv_mul_cancel₀ p.ne'])
    rw [map_smul,real_inner_smul_left,real_inner_smul_right,← mul_assoc,← mul_inv,
      inv_mul_lt_iff₀ (by positivity)] at e
    linarith
  have cmp : (∑ k, inner ℝ (u k) (T (u k))) < ∑ k, a*‖u k‖^2 := by
    refine sum_lt_sum ?_ ⟨j,mem_univ j,strict j hj⟩
    intro k _
    by_cases h : u k = 0
    · simp [h]
    exact (strict k h).le
  rw [← mul_sum,norm,mul_one] at cmp
  exact (not_lt.mpr score) cmp

theorem signBound {J : Type} [Fintype J] (A : Fin m → E →ₗ[ℝ] E)
    (hc : ∀ i v, ‖A i v‖ ≤ ‖v‖) (sym : ∀ i, (A i).IsSymmetric)
    (u : Bits m → J → E) (unit : ∀ x, ∑ j, ‖u x j‖^2 = 1)
    (d : ℝ) (hd : 0 < d)
    (readout : ∀ x i, d ≤ ∑ j, sg x i * inner ℝ (u x j) (A i (u x j)))
    (D : ℕ) (dim : Module.finrank ℝ E ≤ 2*D^2) (two : 2 ≤ D) :
    m*d^2 ≤ 96*(Real.log D / Real.log 2) := by
  have l := Real.log_pos (by norm_num : (1:ℝ)<2)
  have dp : 0 < (D:ℝ) := by exact_mod_cast (by omega : 0 < D)
  have high := Real.log_le_log (by norm_num : (0:ℝ)<2)
    (show (2:ℝ) ≤ D by exact_mod_cast two)
  rw [← mul_div_assoc,le_div_iff₀ l]
  by_cases size : 32 ≤ m*d^2
  · have get (x : Bits m) : ∃ v, ‖v‖ = 1 ∧ m*d ≤ inner ℝ v (pencil A x v) := by
      apply branch _ (u x) (unit x)
      have h := sum_le_sum (s:=univ) (fun i _ => readout x i)
      rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,sum_comm] at h
      simpa only [pencil,LinearMap.sum_apply,LinearMap.smul_apply,inner_sum,
        real_inner_smul_right] using h
    choose v hv he using get
    have a := (le_div_iff₀ l).mp (exponential A hc sym v hv d hd he size)
    have nt : Nontrivial E := by
      let x : Bits m := fun _ => false
      exact ⟨v x,0,fun eq => by have := hv x; simp [eq] at this⟩
    have fp : 0 < (Module.finrank ℝ E:ℝ) := by exact_mod_cast Module.finrank_pos
    have c := Real.log_le_log fp (show (Module.finrank ℝ E:ℝ) ≤ 2*(D:ℝ)^2 by exact_mod_cast dim)
    rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow] at c
    push_cast at c
    linarith
  · nlinarith
end SignMemory
end

/- Support -/
section
namespace RotationMemory
open Matrix Finset
open scoped MatrixOrder ComplexOrder Matrix.Norms.Operator
noncomputable section
variable {α : Type} [Fintype α] [DecidableEq α]

omit [Fintype α] [DecidableEq α] in
theorem adjPos {X : CMat α} (h : 0 ≤ X) : star X = X :=
  (nonneg_iff_posSemidef.mp h).isHermitian.star_eq

theorem innerInverse (X : CMat α) (h : 0 ≤ X) :
    ∃ P : CMat α, X*P*X=X ∧ P*X*star (P*X) ≤ 1 := by
  let a := (nonneg_iff_posSemidef.mp h).isHermitian
  let U : CMat α := a.eigenvectorUnitary.val
  have l : star U*U=1 := a.eigenvectorUnitary.property.1
  have r : U*star U=1 := a.eigenvectorUnitary.property.2
  let d : α → ℂ := RCLike.ofReal ∘ a.eigenvalues
  let b : α → ℂ := fun i => (d i)⁻¹
  let e : α → ℂ := fun i => b i * d i
  have rep : X=U*diagonal d * star U := a.spectral_theorem
  have q : diagonal b*diagonal d = diagonal e := diagonal_mul_diagonal _ _
  have g : diagonal d*diagonal e = diagonal d := by
    rw [diagonal_mul_diagonal]
    congr 1; funext i; simp [e,b,← mul_assoc]
  have t : diagonal e * star (diagonal e) ≤ (1:CMat α) := by
    have self : star (diagonal e) = diagonal e := by
      ext i j
      by_cases w : i=j <;> by_cases z : d j=0 <;> simp [Matrix.star_apply,w,e,b,z,Ne.symm]
    rw [self,diagonal_mul_diagonal]
    apply sub_nonneg.mp
    rw [← diagonal_one,diagonal_sub]
    apply nonneg_iff_posSemidef.mpr
    apply PosSemidef.diagonal
    intro i
    by_cases z : d i=0 <;> simp [e,b,z]
  let P := U * (diagonal b * star U)
  have f : P*X = U*diagonal e*star U := by
    unfold P
    rw [mul_assoc,rep,← mul_assoc (diagonal b * star U),mul_assoc (diagonal b),
        ← mul_assoc (star U),l,one_mul,q,mul_assoc]
  refine ⟨P,?_,?_⟩
  · rw [mul_assoc,f,rep,← mul_assoc,← mul_assoc,mul_assoc (U*diagonal d),l,
      mul_one,mul_assoc U,g]
  · rw [f,star_mul,star_star,mul_assoc,← mul_assoc (star U),l,one_mul,star_mul,
      ← mul_assoc, mul_assoc U (diagonal e)]
    exact le_trans (star_right_conjugate_le_conjugate t U) (by rw [mul_one,r])
end
end RotationMemory
end

/- Steer -/
section
namespace RotationMemory
open Matrix Finset
open scoped MatrixOrder ComplexOrder Matrix.Norms.Operator
noncomputable section
variable {α : Type} [Fintype α] [DecidableEq α]

theorem killLeft (Q A : CMat α) (ha : 0 ≤ A) (h : Q*A*star Q=0) : Q*A=0 := by
  let X := CFC.sqrt A
  have xx : X*X=A := CFC.sqrt_mul_sqrt_self A ha
  have s : star X=X := adjPos (CFC.sqrt_nonneg A)
  have z : X*star Q = 0 := by
    apply star_mul_self_eq_zero.mp
    rw [star_mul,star_star,s,mul_assoc,← mul_assoc X,xx,← mul_assoc,h]
  have k := congrArg star z
  rw [star_mul,star_star,s,star_zero] at k
  rw [← xx,← mul_assoc,k,zero_mul]

theorem blockSandwich (S P Δ : CMat α) (sp : S*P*S=S)
    (lo : 0 ≤ S*star S+Δ) (hi : 0 ≤ S*star S-Δ) :
    S*(P*Δ*star P)*star S = Δ := by
  let Q := 1-S*P
  have z : Q*S=0 := by unfold Q; rw [sub_mul,one_mul,sp,sub_self]
  have t := star_right_conjugate_nonneg lo Q
  have u := star_right_conjugate_nonneg hi Q
  rw [mul_add,← mul_assoc Q S,z,zero_mul,zero_add] at t
  rw [mul_sub,← mul_assoc Q S,z,zero_mul,zero_sub,neg_mul,neg_nonneg] at u
  have k := killLeft Q _ lo (by rw [mul_add,← mul_assoc Q S,z,zero_mul,zero_add,le_antisymm u t])
  rw [mul_add,← mul_assoc Q S,z,zero_mul,zero_add] at k
  unfold Q at k
  rw [sub_mul,one_mul,sub_eq_zero] at k
  have a := adjPos lo
  rw [star_add,star_mul,star_star,add_right_inj] at a
  have f := congrArg star k
  rw [star_mul,star_mul,a] at f
  rw [← mul_assoc,← mul_assoc,← k,mul_assoc,← f]

theorem contractionSquare (B : CMat α) (lo : -1 ≤ B) (hi : B ≤ 1) :
    star B=B ∧ B*B ≤ 1 := by
  have l : 0 ≤ 1+B := by simpa [add_comm] using sub_nonneg.mpr lo
  have h := adjPos l
  rw [star_add,star_one,add_right_inj] at h
  have t := Commute.mul_nonneg l (sub_nonneg.mpr hi)
    (show Commute (1+B) (1-B) by unfold Commute SemiconjBy; noncomm_ring)
  rw [add_mul,one_mul,mul_sub,mul_one,sub_add,sub_sub_cancel] at t
  exact ⟨h,sub_nonneg.mp t⟩

theorem steer {I : Type} (τ : CMat α) (ht : 0 ≤ τ) (Δ : I → CMat α)
    (lo : ∀ i, 0 ≤ τ+Δ i) (hi : ∀ i, 0 ≤ τ-Δ i) :
    ∃ (S : CMat α) (A : I → CMat α), S*star S=τ ∧
      ∀ i, star (A i)=A i ∧ A i*A i ≤ 1 ∧ S*A i*star S=Δ i := by
  let S := CFC.sqrt τ
  have pos : 0 ≤ S := CFC.sqrt_nonneg τ
  have eq : S*star S=τ := by rw [adjPos pos]; exact CFC.sqrt_mul_sqrt_self τ ht
  obtain ⟨P,sp,hp⟩ := innerInverse S pos
  refine ⟨S,fun i => P*Δ i*star P,eq,?_⟩
  intro i
  rw [star_mul,mul_assoc,← mul_assoc S,eq,← mul_assoc] at hp
  have l := star_right_conjugate_nonneg (lo i) P
  have h := star_right_conjugate_nonneg (hi i) P
  rw [mul_add,add_mul] at l
  rw [mul_sub,sub_mul] at h
  have f := contractionSquare (P*Δ i*star P)
    (by exact (neg_le_iff_add_nonneg'.mpr l).trans' (neg_le_neg hp))
    ((sub_nonneg.mp h).trans hp)
  exact ⟨f.1,f.2,blockSandwich S P _ sp (by rw [eq]; exact lo i) (by rw [eq]; exact hi i)⟩
end
end RotationMemory
end

/- HS -/
section
namespace RotationMemory
open Matrix Finset
open scoped MatrixOrder ComplexOrder Matrix.Norms.Operator
noncomputable section
variable {α : Type} [Fintype α] [DecidableEq α]
abbrev HS (α : Type) := EuclideanSpace ℂ (α × α)
omit [Fintype α] [DecidableEq α] in
def vecM (α : Type) [Fintype α] : CMat α ≃ₗ[ℝ] HS α where
  toFun X := WithLp.toLp 2 fun p => X p.1 p.2
  invFun x := Matrix.of fun i j => x (i,j)
  left_inv := by intro X; rfl
  right_inv := by intro x; rfl
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

omit [DecidableEq α] in
theorem hsPair (X Y : CMat α) :
    inner ℝ (vecM α X) (vecM α Y) = (trace (star X*Y)).re := by
  rw [PiLp.inner_apply,Fintype.sum_prod_type]
  unfold trace
  simp only [diag_apply,Matrix.mul_apply,Matrix.star_apply]
  rw [sum_comm]
  simp [Complex.re_sum,mul_comm]
  rfl

omit [DecidableEq α] in
theorem hsNorm (X : CMat α) : ‖vecM α X‖^2 = (trace (star X*X)).re := by
  rw [← real_inner_self_eq_norm_sq,hsPair]

omit [DecidableEq α] in
theorem hsMono (X Y : CMat α) (h : star X*X ≤ star Y*Y) :
    ‖vecM α X‖ ≤ ‖vecM α Y‖ := by
  have k := (Complex.nonneg_iff.mp (nonneg_iff_posSemidef.mp (sub_nonneg.mpr h)).trace_nonneg).1
  rw [trace_sub,Complex.sub_re,sub_nonneg,← hsNorm,← hsNorm] at k
  exact le_of_sq_le_sq k (norm_nonneg _)

theorem hsLeft (A : CMat α) (adj : star A=A) (h : A*A ≤ 1) (X : CMat α) :
    ‖vecM α (A*X)‖ ≤ ‖vecM α X‖ := by
  apply hsMono
  rw [star_mul,adj,mul_assoc,← mul_assoc A]
  simpa [mul_assoc] using star_left_conjugate_le_conjugate h X

omit [DecidableEq α] in
theorem hsStar (X : CMat α) : ‖vecM α (star X)‖ = ‖vecM α X‖ := by
  apply le_antisymm
  · apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [hsNorm,hsNorm,star_star,trace_mul_comm]
  · apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [hsNorm,hsNorm,star_star,trace_mul_comm]

theorem hsRight (A : CMat α) (adj : star A=A) (h : A*A ≤ 1) (X : CMat α) :
    ‖vecM α (X*A)‖ ≤ ‖vecM α X‖ := by
  rw [← hsStar,star_mul,adj,← hsStar X]
  exact hsLeft A adj h _

def both (A B : CMat α) : HS α →ₗ[ℝ] HS α :=
  (vecM α).toLinearMap.comp ((LinearMap.mulRight ℝ A).comp
    ((LinearMap.mulLeft ℝ B).comp (vecM α).symm.toLinearMap))

theorem bothApply (A B X : CMat α) :
    both A B (vecM α X) = vecM α (B*X*A) := by simp [both]

theorem bothSym (A B : CMat α) (a : star A=A) (b : star B=B) :
    (both A B).IsSymmetric := by
  intro x y
  obtain ⟨X,rfl⟩ := (vecM α).surjective x
  obtain ⟨Y,rfl⟩ := (vecM α).surjective y
  rw [bothApply,bothApply,hsPair,hsPair,star_mul,star_mul,a,b,mul_assoc,trace_mul_comm A]
  simp only [mul_assoc]

theorem hsDim (α : Type) [Fintype α] : Module.finrank ℝ (HS α) = 2*(Fintype.card α)^2 := by
  rw [← Module.finrank_mul_finrank ℝ ℂ (HS α)]
  simp [HS,sq]
end
end RotationMemory
end

/- Prefix -/
section
namespace RotationMemory
open Matrix Finset SignMemory
open scoped MatrixOrder ComplexOrder Matrix.Norms.Operator
noncomputable section
variable {α J : Type} [Fintype α] [DecidableEq α] [Fintype J] {m : ℕ}

theorem prefixNorm (K : J → CMat α) (tp : ∑ j, star (K j)*K j=1)
    (S : CMat α) (u : trace (S*star S)=1) :
    ∑ j, ‖vecM α (K j*S)‖^2 = 1 := by
  have e (j) : star (K j*S)*(K j*S) = star S*(star (K j)*K j)*S := by
    rw [star_mul]; simp only [mul_assoc]
  simp_rw [hsNorm,e]
  rw [← Complex.re_sum,← trace_sum,← Finset.sum_mul,← Finset.mul_sum,tp,mul_one,
    trace_mul_comm,u,Complex.one_re]

omit [DecidableEq α] in
theorem prefixScore (K S A B : CMat α) :
    inner ℝ (vecM α (K*S)) (vecM α (B*(K*S)*A)) =
    (trace (B*(K*(S*A*star S)*star K))).re := by
  rw [hsPair,star_mul,trace_mul_comm (star S * star K)]
  simp only [mul_assoc]

theorem signChannels (τ : CMat α) (ht : 0 ≤ τ) (unit : trace τ=1)
    (Δ : Fin m → CMat α) (lo : ∀ i, 0 ≤ τ+Δ i) (hi : ∀ i, 0 ≤ τ-Δ i)
    (K : Bits m → J → CMat α) (tp : ∀ x, ∑ j, star (K x j)*K x j=1)
    (B : Fin m → CMat α) (lower : ∀ i, -1 ≤ B i) (upper : ∀ i, B i ≤ 1)
    (d : ℝ) (hd : 0 < d)
    (dec : ∀ x i, d ≤ sg x i * (trace (B i * ∑ j, K x j*Δ i*star (K x j))).re)
    (two : 2 ≤ Fintype.card α) :
    m*d^2 ≤ 96*(Real.log (Fintype.card α)/Real.log 2) := by
  obtain ⟨S,A,ss,a⟩ := steer τ ht Δ lo hi
  have b i := contractionSquare _ (lower i) (upper i)
  refine signBound (fun i => both (A i) (B i)) ?_ (fun i => bothSym _ _ (a i).1 (b i).1)
    (fun x j => vecM α (K x j*S)) (fun x => prefixNorm _ (tp x) S (ss ▸ unit)) d hd ?_
    _ (hsDim α).le two
  · intro i y
    obtain ⟨X,rfl⟩ := (vecM α).surjective y
    rw [bothApply]
    exact (hsRight _ (a i).1 (a i).2.1 _).trans (hsLeft _ (b i).1 (b i).2 X)
  · intro x i
    simp_rw [bothApply,prefixScore,(a i).2.2]
    rw [← Finset.mul_sum,← Complex.re_sum,← trace_sum,← Finset.mul_sum]
    exact dec x i
end
end RotationMemory
end

/- Readout -/
section
namespace RotationMemory
open Finset
open scoped MatrixOrder ComplexOrder

theorem unionBudget {R B : Type} [Fintype R] [DecidableEq B]
    (labels : R → Finset B) (cost : R → ℕ) (D : ℕ)
    (localCost : ∀ r, (labels r).card ≤ cost r) (budget : ∑ r, cost r ≤ D) :
    (univ.biUnion labels).card ≤ D :=
  card_biUnion_le.trans ((sum_le_sum fun r _ => localCost r).trans budget)

variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq β]
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
noncomputable def deltaTerm (B : E → E) (x y : α → E) (a b : α) :=
  inner ℝ (x a) (B (x b)) - inner ℝ (y a) (B (y b))

/-- A sign witness in each forbidden matrix entry suffices. No ordering
of the different blocks and no common choice of character origin. -/
theorem selectedGain {H : Type} (p : α → ℝ) (hp : ∀ a, 0 ≤ p a)
    (t : α ≃ α) (s : α → Prop) [DecidablePred s]
    (B : E → E) (hc : ∀ x, ‖B x‖ ≤ ‖x‖) (x y : α → E)
    (mass : ∀ a, ‖x a‖^2 + ‖y a‖^2 = 2*p a)
    (χ : H → ℝ) (label : α → H → ℝ)
    (cov : ∀ a b h, χ h * deltaTerm B x y a b =
      label a h * label b h * deltaTerm B x y a b)
    (sep : ∀ a b, (s a ∧ b = t a) ∨ deltaTerm B x y a b = 0 ∨
      ∃ h, χ h ≠ label a h * label b h)
    (v : ℝ) (resp : 2*v ≤ ∑ a, ∑ b, deltaTerm B x y a b) :
    v ≤ ∑ a, if s a then Real.sqrt (p a) * Real.sqrt (p (t a)) else 0 := by
  classical
  have off (a b : α) (no : ¬(s a ∧ b = t a)) : deltaTerm B x y a b = 0 := by
    rcases sep a b with q | q | ⟨h,ne⟩
    · contradiction
    · exact q
    exact Classical.byContradiction fun nz => ne (mul_right_cancel₀ nz (cov a b h))
  apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ)<2)
  rw [mul_sum]
  apply resp.trans
  apply sum_le_sum
  intro a _
  rw [sum_eq_single (t a)]
  · split
    · rw [← mul_assoc]
      apply blockEstimate B hc _ _ _ _ _ _ (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      · rw [Real.sq_sqrt (hp a),mass]
      · rw [Real.sq_sqrt (hp _),mass]
    · rename_i no; rw [off a _ (fun h => no h.1),mul_zero]
  · exact fun b _ ne => off a b (fun h => ne h.2)
  · simp

variable {d e : Type} [DecidableEq d] [DecidableEq e]
theorem commonMeasurement {H I : Type} (f : α → β) (P : α → Obs d)
    (pos : ∀ a, 0 ≤ P a) (res : ∑ a, P a = 1)
    (pull : Obs d →ₗ[ℝ] Obs e) (unital : pull 1 = 1) (mono : Monotone pull)
    (ρ : I → Obs e →ₗ[ℝ] ℝ) (positive : ∀ i x, 0 ≤ x → 0 ≤ ρ i x)
    (unit : ∀ i, ρ i 1 = 1)
    (t : I → α ≃ α) (u : I → β → β) (s : I → α → Prop) [∀ i, DecidablePred (s i)]
    (good : ∀ i a, s i a → f (t i a) = u i (f a))
    (B : I → E → E) (hc : ∀ i x, ‖B i x‖ ≤ ‖x‖) (x y : I → α → E)
    (mass : ∀ i a, ‖x i a‖^2 + ‖y i a‖^2 = 2*ρ i (pull (P a)))
    (χ : I → H → ℝ) (label : α → H → ℝ)
    (cov : ∀ i a b h, χ i h * deltaTerm (B i) (x i) (y i) a b =
      label a h * label b h * deltaTerm (B i) (x i) (y i) a b)
    (sep : ∀ i a b, (s i a ∧ b = t i a) ∨ deltaTerm (B i) (x i) (y i) a b = 0 ∨
      ∃ h, χ i h ≠ label a h * label b h)
    (v : ℝ) (resp : ∀ i, 2*v ≤ ∑ a, ∑ b, deltaTerm (B i) (x i) (y i) a b) :
    ∃ M : β → Obs e, (∀ b, 0 ≤ M b) ∧ ∑ b, M b = 1 ∧
      ∀ i, (∑ b, ρ i (M b)) = 1 ∧
      v ≤ ∑ b, Real.sqrt (ρ i (M b)) * Real.sqrt (ρ i (M (u i b))) := by
  obtain ⟨M,mp,mt,law⟩ := assemblePOVM f P pos res pull unital mono ρ positive unit t u s good
  refine ⟨M,mp,mt,fun i => ⟨(law i).1,?_⟩⟩
  exact (selectedGain _ (fun a => positive i (pull (P a)) (by simpa using mono (pos a)))
    (t i) (s i) (B i) (hc i) (x i) (y i) (mass i) (χ i) label (cov i) (sep i) v (resp i)).trans
    (law i).2.2
end RotationMemory
end

/- Parity -/
section
namespace RotationMemory
open Finset
variable {n : ℕ}
def pairSign (S : Finset (Fin n)) (h : Fin n × Fin n) : ℝ :=
  (if h.1 ∈ S then -1 else 1) * (if h.2 ∈ S then -1 else 1)

def switches (i : Fin n) (S T : Finset (Fin n)) : Prop :=
  ∀ k, k ∈ T ↔ if k=i then k ∉ S else k ∈ S

theorem detectToggle (i : Fin n) (S T : Finset (Fin n)) (hs : 4*S.card < n)
    (ht : 4*T.card < n) (hn : 3 ≤ n)
    (same : ∀ h, pairSign {i} h = pairSign S h * pairSign T h) :
    switches i S T := by
  have small : (insert i (S ∪ T)).card < Fintype.card (Fin n) := by
    rw [Fintype.card_fin]
    have := card_insert_le i (S ∪ T)
    have := card_union_le S T
    omega
  obtain ⟨j,hj⟩ := exists_mem_notMem_of_card_lt_card
    (show (insert i (S ∪ T)).card < (univ : Finset (Fin n)).card by simpa using small)
  simp only [mem_insert,mem_union,not_or] at hj
  intro k
  have q := same (k,j)
  simp only [pairSign,mem_singleton,hj.2.1,hj.2.2.1,hj.2.2.2,ite_false,mul_one] at q
  split_ifs at q <;> norm_num at q <;> grind

theorem shiftedPair (x y c : Fin n → Bool) (i j : Fin n) :
    ((x i ^^ c i) ^^ (x j ^^ c j)) ^^ ((y i ^^ c i) ^^ (y j ^^ c j)) =
      (x i ^^ x j) ^^ (y i ^^ y j) := by
  cases x i <;> cases x j <;> cases y i <;> cases y j <;> cases c i <;> cases c j <;> rfl

theorem forcedEntry (i : Fin n) (S T : Finset (Fin n)) (hs : 4*S.card < n)
    (ht : 4*T.card < n) (hn : 3 ≤ n) (d : ℝ)
    (cov : ∀ h, pairSign {i} h * d = pairSign S h * pairSign T h * d)
    (ne : ¬ switches i S T) : d = 0 := by
  by_contra nz
  exact ne (detectToggle i S T hs ht hn fun h => mul_right_cancel₀ nz (cov h))

open scoped MatrixOrder ComplexOrder
variable {α β d e E : Type} [Fintype α] [Fintype β] [DecidableEq β]
    [DecidableEq d] [DecidableEq e] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A separate block origin is allowed. The local indexing condition is purely
combinatorial. The covariance equation concerns every pair of sign flips. -/
theorem characterMeasurement (hn : 3 ≤ n) (f : α → β) (P : α → Obs d)
    (pos : ∀ a, 0 ≤ P a) (res : ∑ a, P a = 1)
    (pull : Obs d →ₗ[ℝ] Obs e) (unital : pull 1 = 1) (mono : Monotone pull)
    (ρ : Fin n → Obs e →ₗ[ℝ] ℝ) (positive : ∀ i x, 0 ≤ x → 0 ≤ ρ i x)
    (unit : ∀ i, ρ i 1 = 1)
    (t : Fin n → α ≃ α) (u : Fin n → β → β)
    (B : Fin n → E → E) (hc : ∀ i x, ‖B i x‖ ≤ ‖x‖) (x y : Fin n → α → E)
    (mass : ∀ i a, ‖x i a‖^2 + ‖y i a‖^2 = 2*ρ i (pull (P a)))
    (S : α → Finset (Fin n)) (short : ∀ a, 4*(S a).card < n)
    (block : α → ℕ)
    (index : ∀ i a b, block a = block b → switches i (S a) (S b) →
      b = t i a ∧ f b = u i (f a))
    (cross : ∀ i a b, block a ≠ block b → deltaTerm (B i) (x i) (y i) a b = 0)
    (cov : ∀ i a b h, pairSign {i} h * deltaTerm (B i) (x i) (y i) a b =
      pairSign (S a) h * pairSign (S b) h * deltaTerm (B i) (x i) (y i) a b)
    (v : ℝ) (resp : ∀ i, 2*v ≤ ∑ a, ∑ b, deltaTerm (B i) (x i) (y i) a b) :
    ∃ M : β → Obs e, (∀ b, 0 ≤ M b) ∧ ∑ b, M b = 1 ∧
      ∀ i, (∑ b, ρ i (M b)) = 1 ∧
      v ≤ ∑ b, Real.sqrt (ρ i (M b)) * Real.sqrt (ρ i (M (u i b))) := by
  refine commonMeasurement f P pos res pull unital mono ρ positive unit t u
    (fun i a => f (t i a) = u i (f a)) (fun _ _ h => h)
    B hc x y mass (fun i => pairSign {i}) (fun a => pairSign (S a)) cov ?_ v resp
  intro i a b
  by_cases eq : block a = block b
  · by_cases sw : switches i (S a) (S b)
    · obtain ⟨rfl',q⟩ := index i a b eq sw
      exact Or.inl ⟨rfl' ▸ q,rfl'⟩
    · exact Or.inr (Or.inl (forcedEntry i _ _ (short a) (short b) hn _ (cov i a b) sw))
  · exact Or.inr (Or.inl (cross i a b eq))
end RotationMemory
end

/- Clifford -/
section
namespace Rotation
open Module LinearMap
variable {V : Type} [AddCommGroup V] [Module ℂ V]

structure Anti (A : ℕ → End ℂ V) (n : ℕ) : Prop where
  square : ∀ i, i < n → ∀ x, A i (A i x) = x
  cross : ∀ i, i < n → ∀ j, j < n → i ≠ j → ∀ x, A i (A j x) = -A j (A i x)

def Cost (m d : ℕ) : Prop :=
  ∀ {E : Type} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E] [Nontrivial E]
    (A : ℕ → End ℂ E), Anti A m → d ≤ finrank ℂ E

variable [FiniteDimensional ℂ V]

theorem restrictCost {m d : ℕ} (c : Cost m d) (A : ℕ → End ℂ V) (h : Anti A m)
    (S : Submodule ℂ V) (ne : S ≠ ⊥) (st : ∀ i, i < m → ∀ x ∈ S, A i x ∈ S) :
    d ≤ finrank ℂ S := by
  have : Nontrivial S := Submodule.nontrivial_iff_ne_bot.mpr ne
  let B := fun i => if hi : i < m then (A i).restrict (st i hi) else (0 : End ℂ S)
  apply c B
  constructor
  · intro i hi x
    apply Subtype.ext
    simp [B,hi,h.square i hi]
  · intro i hi j hj nij x
    apply Subtype.ext
    simp [B,hi,hj,h.cross i hi j hj nij]

variable [Nontrivial V]

/-- Rank-nullity in place of a simultaneous spectral decomposition. -/
theorem doubleCost {m d : ℕ} (c : Cost m d) (A : ℕ → End ℂ V) (h : Anti A m)
    (X : End ℂ V) (comm : ∀ i, i < m → ∀ v, X (A i v) = A i (X v))
    (ns : ∀ z : ℂ, X ≠ z • (1 : End ℂ V)) : 2*d ≤ finrank ℂ V := by
  have deg : X.charpoly.degree ≠ 0 := by
    intro hz
    have hp : 0 < X.charpoly.natDegree := by rw [charpoly_natDegree]; exact finrank_pos
    simp [Polynomial.natDegree, hz] at hp
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_root X.charpoly deg
  let B := X - z • (1 : End ℂ V)
  have hk : ker B ≠ ⊥ := by
    have he := (End.hasEigenvalue_iff_isRoot_charpoly X z).mpr hz
    have ee : ker B = End.eigenspace X z := by
      ext v
      rw [mem_ker, End.mem_eigenspace_iff]
      simp [B, sub_eq_zero]
    rw [ee]
    exact End.hasEigenvalue_iff.mp he
  have hr : LinearMap.range B ≠ ⊥ := by
    rw [Ne,range_eq_bot]
    exact sub_ne_zero.mpr (ns z)
  have eq (i : ℕ) (hi : i < m) (x : V) : B (A i x) = A i (B x) := by
    simp [B,comm i hi]
  have k := restrictCost c A h _ hk (by
    intro i hi x hx
    rw [mem_ker,eq i hi,mem_ker.mp hx,map_zero])
  have r := restrictCost c A h _ hr (by
    rintro i hi _ ⟨x,rfl⟩
    exact ⟨A i x,eq i hi x⟩)
  have t := B.finrank_range_add_finrank_ker
  omega

omit [FiniteDimensional ℂ V] [Nontrivial V] in
theorem nonscalar (X Y : End ℂ V) (flip : ∀ x, X (Y x) = -Y (X x))
    (inv : ∀ x, Y (Y x) = x) (ne : X ≠ 0) : ∀ z : ℂ, X ≠ z • (1 : End ℂ V) := by
  intro z h
  apply ne
  ext x
  have e : X (Y (Y x)) = Y (X (Y x)) := by simp [h]
  rw [flip x, map_neg, inv, inv] at e
  have tw : (2:ℂ) • X x = 0 := by rw [two_smul]; exact add_eq_zero_iff_eq_neg.mpr e
  exact (smul_eq_zero.mp tw).resolve_left (by norm_num)

theorem clifford (r : ℕ) : Cost (2*r) (2^r) := by
  induction r with
  | zero =>
    intro E _ _ _ _ _ _
    exact Module.finrank_pos
  | succ r ih =>
    intro E _ _ _ _ A h
    let i := 2*r
    let j := 2*r+1
    have hi : i < 2*(r+1) := by unfold i; omega
    have hj : j < 2*(r+1) := by unfold j; omega
    have hij : i ≠ j := by unfold i j; omega
    let X := A i * A j
    rw [pow_succ, Nat.mul_comm]
    refine doubleCost ih A ⟨fun k hk => h.square k (by omega),
      fun k hk l hl => h.cross k (by omega) l (by omega)⟩ X ?_ ?_
    · intro k hk x
      change A i (A j (A k x)) = A k (A i (A j x))
      have jk : j ≠ k := by unfold j; omega
      have ik : i ≠ k := by unfold i; omega
      rw [h.cross j hj k (by omega) jk, map_neg,h.cross i hi k (by omega) ik,neg_neg]
    · apply nonscalar X (A i) _ (h.square i hi)
      · intro hz
        obtain ⟨x,hx⟩ := exists_ne (0:E)
        have e : X (A j (A i x)) = 0 := by rw [hz]; rfl
        change A i (A j (A j (A i x))) = 0 at e
        rw [h.square j hj,h.square i hi] at e
        exact hx e
      · intro x
        change A i (A j (A i x)) = -A i (A i (A j x))
        rw [h.cross j hj i hi hij.symm,map_neg]

/-- Reindex the first n-2 half-turns to avoid the selected input axis.
For even n a surviving signed difference doubles the cost again. -/
theorem spinCost (n : ℕ) (hn : 3 ≤ n) (A : ℕ → End ℂ V)
    (h : Anti A (n-1)) (X : End ℂ V) (ne : X ≠ 0)
    (comm : ∀ i, i < n-2 → ∀ v, X (A i v) = A i (X v))
    (flip : ∀ v, X (A (n-2) v) = -A (n-2) (X v)) :
    2^(n/2) ≤ finrank ℂ V := by
  by_cases ev : n%2 = 0
  · let r := n/2 - 1
    have eq : 2*r = n-2 := by unfold r; omega
    have c : Cost (2*r) (2^r) := @clifford r
    rw [eq] at c
    have t := doubleCost c A ⟨fun i hi => h.square i (by omega),
      fun i hi j hj => h.cross i (by omega) j (by omega)⟩ X comm
      (nonscalar X _ flip (h.square _ (by omega)) ne)
    rwa [show n/2=r+1 by unfold r; omega, pow_succ, Nat.mul_comm]
  · have c : Cost (2*(n/2)) (2^(n/2)) := @clifford (n/2)
    rw [show 2*(n/2)=n-1 by omega] at c
    exact c A h
end Rotation
end

/- Gram -/
section
namespace HorizonProof
open Finset
noncomputable section
theorem rowUnit (m : ℕ) (w : List ℕ) (hw : w.length < m) : test m (run w) (run w) = 1 := by
  induction w using List.reverseRecOn with
  | nil =>
    have hm : 0 < m := hw
    unfold test
    simp [run,start,hm]
  | append_singleton w k ih =>
    simp only [List.length_append,List.length_cons,List.length_nil] at hw
    rw [append,← ih (by omega)]
    by_cases h : k+1 < m
    · unfold test
      apply sub_eq_zero.mp
      rw [← sum_sub_distrib]
      let f := fun i => turn k (run w) i * turn k (run w) i - run w i * run w i
      change ∑ i ∈ range m, f i = 0
      rw [← sum_subset (show ({k,k+1} : Finset ℕ) ⊆ range m by
        intro i hi; simp at hi ⊢; omega)]
      · rw [sum_pair (by omega : k ≠ k+1)]
        simp [f,turn]
        ring
      · intro i _ hi
        simp only [mem_insert,mem_singleton,not_or] at hi
        simp [f,turn,hi.1,hi.2]
    · have e : turn k (run w) = run w := by
        funext i
        unfold turn
        split_ifs <;> simp_all only [cone w (i:=k) (by omega),cone w (i:=k+1) (by omega)] <;>
          norm_num
      rw [e]

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
def comb (m : ℕ) (x : Row) (u : ℕ → E) := ∑ i ∈ range m, x i • u i
def defect (u : ℕ → E) (i j : ℕ) : ℝ :=
  (if i=j then 1 else 0) - inner ℝ (u i) (u j)

theorem errorRow (m : ℕ) (x : Row) (u : ℕ → E) (i : ℕ) (hi : i < m) :
    test m x (defect u i) = x i - inner ℝ (u i) (comb m x u) := by
  simp [test,defect,mul_sub,sum_sub_distrib,comb,inner_sum,real_inner_smul_right,hi]

theorem errorSum (m : ℕ) (x : Row) (u : ℕ → E) (unit : test m x x = 1) :
    test m x (fun i => test m x (defect u i)) = 1 - ‖comb m x u‖^2 := by
  change ∑ i ∈ range m, x i * test m x (defect u i) = _
  rw [sum_congr (g:=fun i => x i * (x i - inner ℝ (u i) (comb m x u))) rfl
    (fun i hi => by rw [errorRow m x u i (mem_range.mp hi)])]
  simp only [mul_sub,sum_sub_distrib]
  unfold test at unit
  rw [unit,← real_inner_self_eq_norm_sq]
  congr 1
  simp only [comb,sum_inner,real_inner_smul_left]

theorem recover (m : ℕ) (x : Row) (u : ℕ → E) (z : E) (unit : test m x x = 1)
    (short : ‖z‖ ≤ 1) (readout : ∀ i, i < m → inner ℝ (u i) z = x i) :
    0 ≤ ‖comb m x u‖^2 - 1 ∧ (‖comb m x u‖^2 = 1 → comb m x u = z ∧ ‖z‖ = 1) := by
  have p : inner ℝ (comb m x u) z = 1 := by
    rw [comb,sum_inner,← unit]
    exact sum_congr rfl fun i hi => by rw [real_inner_smul_left,readout _ (mem_range.mp hi)]
  have q := norm_sub_sq_real (comb m x u) z
  rw [p] at q
  have h : ‖z‖^2 ≤ 1 := by nlinarith [norm_nonneg z]
  constructor
  · nlinarith [sq_nonneg ‖comb m x u-z‖]
  intro he
  have e : ‖comb m x u-z‖ = 0 := by nlinarith
  have f := sub_eq_zero.mp (norm_eq_zero.mp e)
  rw [f] at he
  exact ⟨f,by nlinarith [norm_nonneg z]⟩

theorem rowRigidity (m : ℕ) (u : ℕ → E) (z : List ℕ → E)
    (load : ∀ i, i < m → ‖u i‖ ≤ 1)
    (short : ∀ w : List ℕ, w.length < m → ‖z w‖ ≤ 1)
    (answers : ∀ w : List ℕ, w.length < m → ∀ i, i < m →
      inner ℝ (u i) (z w) = run w i) :
    (∀ i, i < m → ∀ j, j < m → inner ℝ (u i) (u j) = if i=j then 1 else 0) ∧
    (∀ w : List ℕ, w.length < m → comb m (run w) u = z w ∧ ‖z w‖ = 1) := by
  have sat (w : List ℕ) (h : w.length < m) :=
    recover m (run w) u (z w) (rowUnit m w h) (short w h) (answers w h)
  have time' (j) (hj : j < m) : (sweep j j).length < m := by simpa [time] using hj
  have g : ∀ j, j < m → ∀ i, i < m → defect u i j = 0 := by
    apply gram
    · intro i j
      unfold defect
      rw [real_inner_comm]; simp only [eq_comm]
    · intro i hi
      simp only [defect,ite_true,real_inner_self_eq_norm_sq]
      nlinarith [load i hi,norm_nonneg (u i)]
    · intro j hj
      unfold row
      rw [errorSum _ _ _ (rowUnit m _ (time' j hj))]
      linarith [(sat _ (time' j hj)).1]
    · intro j hj e i hi
      unfold row at e ⊢
      rw [errorSum _ _ _ (rowUnit m _ (time' j hj))] at e
      rw [errorRow _ _ _ _ hi,((sat _ (time' j hj)).2 (by linarith)).1,
        answers _ (time' j hj) i hi,sub_self]
  refine ⟨fun i hi j hj => (sub_eq_zero.mp (g j hj i hi)).symm,?_⟩
  intro w h
  apply (sat w h).2
  have e := errorSum m (run w) u (rowUnit m w h)
  have zero (i) (hi : i < m) : test m (run w) (defect u i) = 0 := by
    exact sum_eq_zero fun j hj => by rw [g j (mem_range.mp hj) i hi,mul_zero]
  have eq : test m (run w) (fun i => test m (run w) (defect u i)) = 0 :=
    sum_eq_zero fun i hi => by simp only [zero i (mem_range.mp hi),mul_zero]
  linarith
end
end HorizonProof
end

/- Rigid -/
section
namespace RotationMemory
open Matrix Finset HorizonProof
open scoped MatrixOrder ComplexOrder Matrix.Norms.Operator
noncomputable section
variable {α : Type} [Fintype α] [DecidableEq α]

def pencilM (m : ℕ) (x : Row) (A : ℕ → CMat α) := ∑ i ∈ range m, x i • A i

theorem sharpLeft (S A : CMat α) (a : star A=A) (le : A*A ≤ 1)
    (h : ‖vecM α (A*S)‖ = ‖vecM α S‖) : A*A*S = S := by
  have pos := sub_nonneg.mpr le
  have q := star_left_conjugate_nonneg pos S
  have e : star S * (1-A*A) * S = star S*S-star (A*S)*(A*S) := by
    rw [star_mul,a,mul_sub,sub_mul,mul_one]; simp only [mul_assoc]
  have z : star S * (1-A*A) * S = 0 := by
    apply (nonneg_iff_posSemidef.mp q).trace_eq_zero_iff.mp
    apply Complex.ext
    · rw [e,trace_sub,Complex.sub_re,← hsNorm,← hsNorm,h,sub_self,Complex.zero_re]
    · exact (Complex.nonneg_iff.mp (nonneg_iff_posSemidef.mp q).trace_nonneg).2.symm
  have t := killLeft (star S) _ pos (by rw [star_star,z])
  have k := congrArg star t
  rw [star_mul,star_star,adjPos pos,star_zero,sub_mul,one_mul,sub_eq_zero] at k
  exact k.symm

omit [Fintype α] [DecidableEq α] in
theorem pencilAdj (m : ℕ) (x : Row) (A : ℕ → CMat α) (a : ∀ i, star (A i)=A i) :
    star (pencilM m x A)=pencilM m x A := by simp [pencilM,star_sum,a]

theorem saturation (m : ℕ) (τ : CMat α) (ht : 0 ≤ τ) (unit : trace τ=1)
    (Δ : ℕ → CMat α) (lo : ∀ i, 0 ≤ τ+Δ i) (hi : ∀ i, 0 ≤ τ-Δ i)
    (B : List ℕ → CMat α)
    (bd : ∀ w : List ℕ, w.length < m → -1 ≤ B w ∧ B w ≤ 1)
    (resp : ∀ w : List ℕ, w.length < m → ∀ i, i < m →
      (trace (B w*Δ i)).re = run w i) :
    ∃ (S : CMat α) (A : ℕ → CMat α), trace (S*star S)=1 ∧
    (∀ i, star (A i)=A i) ∧ (∀ i, i < m → A i*A i*star S = star S) ∧
    ∀ w : List ℕ, w.length < m → B w*S = S*pencilM m (run w) A ∧
      star S*B w = pencilM m (run w) A*star S ∧
      pencilM m (run w) A*pencilM m (run w) A*star S = star S := by
  obtain ⟨S,A,ss,a⟩ := steer τ ht Δ lo hi
  have t : trace (S*star S)=1 := (congrArg trace ss) |>.trans unit
  have one : ‖vecM α S‖=1 := by
    have eq : ‖vecM α S‖^2=1 := by rw [hsNorm,trace_mul_comm,t,Complex.one_re]
    nlinarith [norm_nonneg (vecM α S)]
  have b w h := contractionSquare _ (bd w h).1 (bd w h).2
  have h (w : List ℕ) (hw : w.length<m) (i) (hi : i<m) :
      inner ℝ (vecM α (S*A i)) (vecM α (B w*S)) = run w i := by
    rw [hsPair,star_mul,(a i).1,trace_mul_comm,← resp w hw i hi,← (a i).2.2]
    simp only [mul_assoc]
  obtain ⟨g,r⟩ := rowRigidity m (fun i => vecM α (S*A i)) (fun w => vecM α (B w*S))
    (fun i _ => (hsRight _ (a i).1 (a i).2.1 S).trans_eq one)
    (fun w hw => (hsLeft _ (b w hw).1 (b w hw).2 S).trans_eq one) h
  refine ⟨S,A,t,fun i => (a i).1,?_,?_⟩
  · intro i hi
    apply sharpLeft _ _ (a i).1 (a i).2.1
    have e := g i hi i hi
    rw [real_inner_self_eq_norm_sq,ite_eq_left rfl] at e
    rw [hsStar,one,← hsStar (A i*star S),star_mul,star_star,(a i).1]
    nlinarith [norm_nonneg (vecM α (S*A i))]
  intro w hw
  have eq : B w*S = S*pencilM m (run w) A := by
    apply (vecM α).injective
    simp only [pencilM,Finset.mul_sum,mul_smul_comm,map_sum,map_smul]
    exact (r w hw).1.symm
  have back := congrArg star eq
  rw [star_mul,star_mul,(b w hw).1,pencilAdj _ _ _ (fun i => (a i).1)] at back
  have f := sharpLeft S _ (b w hw).1 (b w hw).2 ((r w hw).2.trans one.symm)
  have e := congrArg star f
  rw [star_mul,star_mul,(b w hw).1,← mul_assoc,back,mul_assoc,back,← mul_assoc] at e
  exact ⟨eq,back,e⟩
end
end RotationMemory
end

/- Cross -/
section
namespace RotationMemory
open Matrix Finset HorizonProof
noncomputable section
variable {α : Type} [Fintype α]
def crossM (A : ℕ → CMat α) (P : CMat α) (j i : ℕ) :=
  (A j*A i + A i*A j)*P

theorem squareExpansion (A : ℕ → CMat α) (P : CMat α) (x : Row) (m : ℕ)
    (s : ∀ i, i<m → A i*A i*P=P) :
    pencilM m x A*pencilM m x A*P = test m x x • P +
      ∑ j ∈ range m, x j • ∑ i ∈ range j, x i • crossM A P j i := by
  induction m with
  | zero => simp [pencilM,test]
  | succ m ih =>
    have h : pencilM (m+1) x A = pencilM m x A + x m • A m :=
      sum_range_succ _ _
    have t : test (m+1) x x = test m x x + x m*x m := sum_range_succ _ _
    have u : (A m*pencilM m x A+pencilM m x A*A m)*P =
        ∑ i ∈ range m, x i • crossM A P m i := by
      simp only [pencilM,crossM,Finset.mul_sum,Finset.sum_mul,mul_smul_comm,
        smul_mul_assoc,add_mul,smul_add,sum_add_distrib]
    rw [h,t,sum_range_succ,← u,add_mul,mul_add,mul_add,add_mul,add_mul,add_mul,
      ih (fun i hi => s i (by omega)),add_mul,smul_mul_assoc,mul_smul_comm,
      smul_mul_assoc,smul_mul_assoc,smul_mul_assoc,mul_smul_comm,smul_mul_assoc,
      smul_mul_assoc,s m (by omega)]
    module

theorem crossZero (A : ℕ → CMat α) (P : CMat α) (m : ℕ)
    (s : ∀ i, i<m → A i*A i*P=P)
    (t : ∀ w : List ℕ, w.length<m → pencilM m (run w) A*pencilM m (run w) A*P=P)
    (j : ℕ) (hj : j+1<m) (i : ℕ) (hi : i<j) :
    crossM A P j i = 0 := by
  let u := vecM α (crossM A P j i)
  let c := fun a b => inner ℝ u (vecM α (crossM A P a b))
  have z : ∀ w : List ℕ, w.length<m → (∀ k ∈ w, k+1<m) → mixed m (run w) c = 0 := by
    intro w hw _
    have e := t w hw
    rw [squareExpansion _ _ _ _ s,rowUnit m w hw,one_smul,add_eq_left] at e
    have a := congrArg (fun X => inner ℝ u (vecM α X)) e
    simpa only [mixed,test,c,map_sum,map_smul,inner_sum,real_inner_smul_right,map_zero,
      inner_zero_right] using a
  have e : inner ℝ u u=0 := HorizonProof.anti m c z j hj i hi
  exact (vecM α).injective (by rw [map_zero]; exact inner_self_eq_zero.mp e)
end
end RotationMemory
end

/- Interpolate -/
section
namespace RotationMemory
open Finset HorizonProof
noncomputable section
def spike (i : ℕ) : Row := fun j => if j=i then 1 else 0
theorem spikeSpan (m : ℕ) (V : Submodule ℝ Row)
    (tests : ∀ w : List ℕ, w.length<m → run w ∈ V) (i : ℕ) (hi : i<m) :
    spike i ∈ V := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    have base : row i i ∈ V := tests _ (by simpa [time] using hi)
    have below : (∑ j ∈ range i, row i i j • spike j) ∈ V :=
      V.sum_mem (fun j hj => V.smul_mem _ (ih j (mem_range.mp hj) (by have := mem_range.mp hj; omega)))
    have eq : row i i - (∑ j ∈ range i, row i i j • spike j) = row i i i • spike i := by
      funext k
      rw [Pi.sub_apply, Finset.sum_apply]
      simp only [Pi.smul_apply,smul_eq_mul,spike,mul_ite,mul_one,mul_zero,sum_ite_eq,mem_range]
      rcases lt_trichotomy k i with l|l|l
      · simp [l,l.ne]
      · subst k; simp
      · simp [l.ne',not_lt_of_ge l.le,(tip i i).2 _ l]
    have a := V.sub_mem base below
    rw [eq] at a
    simpa [smul_smul,(tip i i).1] using V.smul_mem (row i i i)⁻¹ a

variable {α : Type} [Fintype α]
omit [Fintype α] in
theorem spikePencil (m i : ℕ) (hi : i<m) (A : ℕ → CMat α) :
    pencilM m (spike i) A = A i := by simp [pencilM,spike,ite_smul,hi]

def pairSpan (m : ℕ) (P K : CMat α) (A Y : ℕ → CMat α) : Submodule ℝ Row where
  carrier := {x | ∃ B : CMat α, P*B=pencilM m x A*P ∧ B*K=K*pencilM m x Y}
  zero_mem' := ⟨0,by simp [pencilM],by simp [pencilM]⟩
  add_mem' := by
    rintro x y ⟨B,b,c⟩ ⟨D,d,e⟩
    refine ⟨B+D,?_,?_⟩
    · rw [mul_add,b,d,← add_mul]; simp [pencilM,add_smul,sum_add_distrib]
    · rw [add_mul,c,e,← mul_add]; simp [pencilM,add_smul,sum_add_distrib]
  smul_mem' := by
    rintro r x ⟨B,b,c⟩
    refine ⟨r • B,?_,?_⟩
    · rw [mul_smul_comm,b,← smul_mul_assoc]; simp [pencilM,Finset.smul_sum,mul_smul]
    · rw [smul_mul_assoc,c,← mul_smul_comm]; simp [pencilM,Finset.smul_sum,mul_smul]

theorem resolvePair (m : ℕ) (P K : CMat α) (A Y : ℕ → CMat α)
    (h : ∀ w : List ℕ, w.length<m → ∃ B : CMat α,
      P*B=pencilM m (run w) A*P ∧ B*K=K*pencilM m (run w) Y)
    (i : ℕ) (hi : i<m) :
    ∃ F : CMat α, P*F=A i*P ∧ F*K=K*Y i := by
  obtain ⟨B,b,c⟩ := spikeSpan m (pairSpan m P K A Y) h i hi
  rw [spikePencil m i hi] at b c
  exact ⟨B,b,c⟩
end
end RotationMemory
end

/- Equality -/
section
namespace RotationMemory
open Finset Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.Operator
noncomputable section
variable {α J : Type} [Fintype α] [DecidableEq α] [Fintype J]

theorem branchMatrix (K : J → CMat α) (tp : ∑ j, star (K j)*K j=1)
    (B D S : CMat α) (b : star B=B) (le : B*B ≤ 1) (d : star D=D)
    (pull : ∑ j, star (K j)*B*K j=D) (sat : D*D*S=S) (j : J) :
    B*(K j*S)=K j*(D*S) := by
  let E := fun k => B*K k-K k*D
  have term (k) : star (E k)*E k =
      star (K k)*(B*B)*K k - (star (K k)*B*K k)*D -
      D*(star (K k)*B*K k) + D*(star (K k)*K k)*D := by
    unfold E
    rw [star_sub,star_mul,star_mul,b,d]
    noncomm_ring
  have up : (∑ k, star (K k)*(B*B)*K k) ≤ 1 := by
    rw [← tp]
    exact sum_le_sum fun k _ => by simpa using star_left_conjugate_le_conjugate le (K k)
  have eq : ∑ k, star (E k)*E k ≤ 1-D*D := by
    simp_rw [term]
    rw [sum_add_distrib,sum_sub_distrib,sum_sub_distrib,
      ← Finset.sum_mul,← Finset.mul_sum,← Finset.sum_mul,← Finset.mul_sum,tp,pull,
      mul_one,sub_add_cancel]
    exact sub_le_sub up le_rfl
  have low : star (E j)*E j ≤ 1-D*D :=
    (single_le_sum (f:=fun k => star (E k)*E k) (fun k _ => star_mul_self_nonneg _)
      (mem_univ j)).trans eq
  have zero := star_left_conjugate_le_conjugate low S
  rw [mul_assoc (star S) (1-D*D),sub_mul,one_mul,sat,sub_self,mul_zero] at zero
  have a : E j*S=0 := star_mul_self_eq_zero.mp (le_antisymm
    (by rw [star_mul]; simpa only [mul_assoc] using zero) (star_mul_self_nonneg _))
  unfold E at a
  rw [sub_mul,mul_assoc,mul_assoc,sub_eq_zero] at a
  exact a

theorem branchNonzero (K : J → CMat α) (tp : ∑ j, star (K j)*K j=1)
    (S : CMat α) (unit : trace (S*star S)=1) :
    ∃ j, K j*S*star S ≠ 0 := by
  by_contra! h
  have z : (∑ j, star (K j)*K j)*(S*star S)=0 := by
    rw [Finset.sum_mul]
    exact sum_eq_zero fun j _ => by rw [mul_assoc,← mul_assoc (K j),h,mul_zero]
  rw [tp,one_mul] at z
  rw [z,trace_zero] at unit
  exact zero_ne_one unit
end
end RotationMemory
end

/- Edge -/
section
namespace Rotation
open Module LinearMap
variable {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
variable [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]

omit [FiniteDimensional ℂ W] in
theorem transmittedRank (r : ℕ) (A : ℕ → End ℂ V) (F : ℕ → End ℂ W)
    (K : V →ₗ[ℂ] W) (nz : K ≠ 0) (h : Anti A (2*r))
    (trans : ∀ i, i < 2*r → ∀ x, F i (K x) = K (A i x)) :
    2^r ≤ finrank ℂ (LinearMap.range K) := by
  let S := LinearMap.range K
  have nt : Nontrivial S := Submodule.nontrivial_iff_ne_bot.mpr
    (fun e => nz (range_eq_bot.mp e))
  have inv (i : ℕ) (hi : i < 2*r) : ∀ x ∈ S, F i x ∈ S := by
    rintro _ ⟨x,rfl⟩
    exact ⟨A i x,(trans i hi x).symm⟩
  let B := fun i => if hi : i < 2*r then (F i).restrict (inv i hi) else (0 : End ℂ S)
  apply clifford r B
  constructor
  · rintro i hi ⟨_,x,rfl⟩
    apply Subtype.ext
    simp [B,hi,trans i hi,h.square i hi]
  · rintro i hi j hj ne ⟨_,x,rfl⟩
    apply Subtype.ext
    simp [B,hi,hj,trans i hi,trans j hj,h.cross i hi j hj ne]

theorem evenEdge (r : ℕ) (A : ℕ → End ℂ V) (F : ℕ → End ℂ W)
    (K : V →ₗ[ℂ] W) (P : W →ₗ[ℂ] V) (onto : Function.Surjective P)
    (nz : K ≠ 0) (h : Anti A (2*r))
    (trans : ∀ i, i < 2*r → ∀ x, F i (K x) = K (A i x))
    (reduce : ∀ i, i < 2*r → ∀ y, P (F i y) = A i (P y))
    (X Y : End ℂ V) (xx : ∀ x, X (X x) = x) (yy : ∀ x, Y (Y x) = x)
    (last : ∀ x, X (P (K x)) = P (K ((3/5:ℂ) • X x - (4/5:ℂ) • Y x))) :
    2^(r+1) ≤ finrank ℂ W := by
  have nt : Nontrivial V := by
    by_contra! z
    exact nz (by ext x; rw [Subsingleton.elim x 0]; simp)
  have a := transmittedRank r A F K nz h trans
  have b := clifford r A h
  have c := P.finrank_range_add_finrank_ker
  rw [range_eq_top.mpr onto,finrank_top] at c
  rw [pow_succ]
  let L := P.comp K
  by_cases zero : L = 0
  · have sub : LinearMap.range K ≤ ker P := by
      rintro _ ⟨x,rfl⟩
      exact show L x = 0 by rw [zero]; rfl
    have := Submodule.finrank_mono sub
    omega
  have comm (i : ℕ) (hi : i < 2*r) (x : V) : L (A i x) = A i (L x) := by
    simp only [L,comp_apply,← trans i hi,reduce i hi]
  have ns (z : ℂ) : L ≠ z • (1 : End ℂ V) := by
    intro eq
    have hz : z ≠ 0 := by intro e; apply zero; rw [eq,e,zero_smul]
    have rel (x : V) : X x = (-2:ℂ) • Y x := by
      have q : X (L x) = L ((3/5:ℂ) • X x - (4/5:ℂ) • Y x) := last x
      rw [eq] at q
      change X (z • x) = z • ((3/5:ℂ) • X x - (4/5:ℂ) • Y x) at q
      rw [map_smul] at q
      have t := (smul_right_injective V hz) q
      calc
        _ = (5/2:ℂ) • (X x - ((3/5:ℂ) • X x - (4/5:ℂ) • Y x)) + (-2:ℂ) • Y x := by module
        _ = _ := by rw [sub_eq_zero.mpr t,smul_zero,zero_add]
    obtain ⟨x,hx⟩ := exists_ne (0:V)
    have d := xx x
    rw [rel,rel,map_smul,yy] at d
    have e : (3:ℂ) • x = 0 := by
      calc
        _ = (-2:ℂ) • (-2:ℂ) • x - x := by module
        _ = 0 := sub_eq_zero.mpr d
    exact hx ((smul_eq_zero.mp e).resolve_left (by norm_num))
  have := doubleCost (clifford r) A h L comm ns
  omega
end Rotation
end

/- Rank -/
section
namespace RotationMemory
open Matrix Module Rotation
noncomputable section
variable {α : Type} [Fintype α] [DecidableEq α]

theorem rankLower (m r : ℕ) (h : m=2*r+1 ∨ m=2*r+2) (P : CMat α) (nz : P ≠ 0)
    (A : ℕ → CMat α) (sq : ∀ i, i<m → A i*A i*P=P)
    (anti : ∀ i, i<2*r → ∀ j, j<2*r → i ≠ j → (A i*A j)*P= -((A j*A i)*P))
    (res : ∀ i, i<m → ∃ F, P*F=A i*P)
    (edge : m=2*r+2 → ∃ (K : CMat α) (F : ℕ → CMat α), K*P ≠ 0 ∧
       (∀ i, i<2*r → F i*K=K*A i) ∧ (∀ i, i<2*r → P*F i=A i*P) ∧
       A (2*r)*P*K = P*K*((3/5:ℂ) • A (2*r) - (4/5:ℂ) • A (2*r+1))) :
    2^(m/2) ≤ Fintype.card α := by
  let V := LinearMap.range (toLin' P)
  have non : Nontrivial V := Submodule.nontrivial_iff_ne_bot.mpr
    (fun he => nz (toLin'.injective ((LinearMap.range_eq_bot.mp he).trans (map_zero _).symm)))
  have inv (i : ℕ) (hi : i<m) : ∀ x ∈ V, toLin' (A i) x ∈ V := by
    rintro _ ⟨x,rfl⟩
    obtain ⟨F,e⟩ := res i hi
    exact ⟨toLin' F x,by simp only [toLin'_apply,mulVec_mulVec,e]⟩
  let a := fun i => if hi : i<m then (toLin' (A i)).restrict (inv i hi) else (0 : Module.End ℂ V)
  have act (i) (hi : i<m) (x : V) : (a i x).val=A i *ᵥ x.val := by simp [a,hi]
  have s (i) (hi : i<m) (x : V) : a i (a i x) = x := by
    apply Subtype.ext
    rw [act i hi,act i hi]
    obtain ⟨y,e⟩ := x.property
    rw [← e,toLin'_apply,mulVec_mulVec,mulVec_mulVec,sq i hi]
  have c : Anti a (2*r) := by
    refine ⟨fun i hi => s i (by omega),?_⟩
    intro i hi j hj ne x
    apply Subtype.ext
    simp only [Submodule.coe_neg,act i (by omega),act j (by omega)]
    obtain ⟨y,e⟩ := x.property
    rw [← e,toLin'_apply,mulVec_mulVec,mulVec_mulVec,anti i hi j hj ne,
      neg_mulVec,mulVec_mulVec,mulVec_mulVec]
  rw [← Module.finrank_pi ℂ]
  rcases h with odd|even
  · rw [show m/2=r by omega]
    exact (clifford r a c).trans (Submodule.finrank_le V)
  rw [show m/2=r+1 by omega]
  obtain ⟨K,F,k,t,p,l⟩ := edge even
  let f := fun i => toLin' (F i)
  let b := (toLin' K).comp V.subtype
  let q : (α → ℂ) →ₗ[ℂ] V := (toLin' P).rangeRestrict
  have onto : Function.Surjective q := by
    rintro ⟨_,x,rfl⟩
    exact ⟨x,rfl⟩
  have bn : b ≠ 0 := by
    intro z
    apply k
    apply toLin'.injective
    rw [map_zero,toLin'_mul]
    exact show b.comp q = 0 by rw [z]; rfl
  refine evenEdge r a f b q onto bn c ?_ ?_ (a (2*r)) (a (2*r+1))
    (s _ (by omega)) (s _ (by omega)) ?_
  · intro i hi x
    change F i *ᵥ K *ᵥ x.val = K *ᵥ (a i x).val
    rw [act i (by omega),mulVec_mulVec,mulVec_mulVec,t i hi]
  · intro i hi y
    apply Subtype.ext
    rw [act i (by omega)]
    change P *ᵥ F i *ᵥ y = A i *ᵥ P *ᵥ y
    rw [mulVec_mulVec,mulVec_mulVec,p i hi]
  · intro x
    apply Subtype.ext
    rw [act _ (by omega)]
    change A (2*r) *ᵥ P *ᵥ K *ᵥ x.val = P *ᵥ K *ᵥ
      ((3/5:ℂ) • (a (2*r) x).val - (4/5:ℂ) • (a (2*r+1) x).val)
    rw [act _ (by omega),act _ (by omega),mulVec_mulVec,mulVec_mulVec,l,mulVec_mulVec,
      ← mulVec_mulVec,sub_mulVec,smul_mulVec,smul_mulVec]
end
end RotationMemory
end

/- Suffix -/
section
namespace RotationMemory
open Matrix Finset HorizonProof
open scoped MatrixOrder ComplexOrder Matrix.Norms.Operator
noncomputable section
variable {α J : Type} [Fintype α] [DecidableEq α] [Fintype J]
def lastTurn (A : ℕ → CMat α) (k j : ℕ) :=
  if j=k then (3/5:ℝ) • A k - (4/5:ℝ) • A (k+1) else A j

omit [Fintype α] [DecidableEq α] in
theorem pencilShort (k : ℕ) (x : Row) (A : ℕ → CMat α) (z : x (k+1)=0) :
    pencilM (k+2) x A = pencilM (k+1) x A := by
  rw [pencilM,sum_range_succ,z,zero_smul,add_zero]; rfl

omit [Fintype α] [DecidableEq α] in
theorem pencilTurn (k : ℕ) (x : Row) (A : ℕ → CMat α) (z : x (k+1)=0) :
    pencilM (k+2) (turn k x) A = pencilM (k+1) x (lastTurn A k) := by
  unfold pencilM
  rw [sum_range_succ,sum_range_succ,sum_range_succ,add_assoc]
  congr 1
  · apply sum_congr rfl
    intro i hi
    have h := mem_range.mp hi
    simp [turn,lastTurn,h.ne,show i ≠ k+1 by omega]
  · simp [turn,lastTurn,z]
    module

theorem suffixPair (k : ℕ) (A : ℕ → CMat α) (a : ∀ i, star (A i)=A i)
    (K : J → CMat α) (tp : ∑ j, star (K j)*K j=1)
    (B : List ℕ → CMat α) (S : CMat α)
    (bd : ∀ w : List ℕ, w.length < k+2 → -1 ≤ B w ∧ B w ≤ 1)
    (pull : ∀ w : List ℕ, w.length < k+1 → ∑ j, star (K j)*B w*K j=B (w++[k]))
    (rigid : ∀ w : List ℕ, w.length < k+2 → B w*S = S*pencilM (k+2) (run w) A ∧
      star S*B w = pencilM (k+2) (run w) A*star S ∧
      pencilM (k+2) (run w) A*pencilM (k+2) (run w) A*star S = star S)
    (j : J) (i : ℕ) (hi : i<k+1) :
    ∃ F, star S*F=A i*star S ∧ F*(K j*S)=K j*S*lastTurn A k i := by
  apply resolvePair (k+1) _ _ _ _ _ i hi
  intro w hw
  have short : w.length<k+2 := by omega
  have z := cone w (i:=k+1) hw
  have len : (w++[k]).length<k+2 := by simp; omega
  obtain ⟨l,_,e⟩ := rigid (w++[k]) len
  have sat : B (w++[k])*B (w++[k])*S=S := by
    have q := congrArg star e
    rw [star_mul,star_mul,star_star,pencilAdj _ _ _ a] at q
    rw [mul_assoc,l,← mul_assoc,l,mul_assoc,q]
  have b := contractionSquare _ (bd w short).1 (bd w short).2
  have d := contractionSquare _ (bd _ len).1 (bd _ len).2
  refine ⟨B w,?_,?_⟩
  · rw [(rigid w short).2.1,pencilShort k _ _ z]
  · rw [branchMatrix K tp _ _ _ b.1 b.2 d.1 (pull w hw) sat,l,HorizonProof.append,
        pencilTurn _ _ _ z,mul_assoc]
end
end RotationMemory
end

/- Barrier -/
section
namespace RotationMemory
open Matrix Finset HorizonProof
open scoped MatrixOrder ComplexOrder Matrix.Norms.Operator
noncomputable section
variable {α J : Type} [Fintype α] [DecidableEq α] [Fintype J]

theorem exactLower (m : ℕ) (hm : 2 ≤ m) (τ : CMat α) (ht : 0 ≤ τ) (unit : trace τ=1)
    (Δ : ℕ → CMat α) (lo : ∀ i, 0 ≤ τ+Δ i) (hi : ∀ i, 0 ≤ τ-Δ i)
    (B : List ℕ → CMat α)
    (bd : ∀ w : List ℕ, w.length < m → -1 ≤ B w ∧ B w ≤ 1)
    (resp : ∀ w : List ℕ, w.length < m → ∀ i, i < m →
      (trace (B w*Δ i)).re = run w i)
    (K : J → CMat α) (tp : ∑ j, star (K j)*K j=1)
    (pull : ∀ w : List ℕ, w.length+1<m → ∑ j, star (K j)*B w*K j=B (w++[m-2])) :
    2^(m/2) ≤ Fintype.card α := by
  obtain ⟨S,A,t,a,s,h⟩ := saturation m τ ht unit Δ lo hi B bd resp
  have nz : star S ≠ 0 := by intro z; rw [z,mul_zero,trace_zero] at t; exact zero_ne_one t
  let r := (m-1)/2
  have len : m=2*r+1 ∨ m=2*r+2 := by unfold r; omega
  refine rankLower m r len (star S) nz A s ?_ ?_ ?_
  · intro i hi j hj ne
    have z (i j : ℕ) (l : i<j) (b : j<2*r) :=
      crossZero A (star S) m s (fun w hw => (h w hw).2.2) j (by omega) i l
    rcases lt_or_gt_of_ne ne with l|l
    · have e := z i j l hj
      rw [crossM,add_mul,add_comm] at e
      exact eq_neg_of_add_eq_zero_left e
    · have e := z j i l hi
      rw [crossM,add_mul] at e
      exact eq_neg_of_add_eq_zero_left e
  · intro i hi
    obtain ⟨F,u,_⟩ := resolvePair m (star S) 0 A A
      (fun w hw => ⟨B w,(h w hw).2.1,by simp⟩) i hi
    exact ⟨F,u⟩
  · intro even
    obtain ⟨j,jne⟩ := branchNonzero K tp S t
    have f := suffixPair (2*r) A a K tp B S (by rwa [← even])
      (fun w hw => by simpa [even] using pull w (by omega)) (by rwa [← even]) j
    have allF (i : ℕ) : ∃ F, i<2*r+1 →
        star S*F=A i*star S ∧ F*(K j*S)=K j*S*lastTurn A (2*r) i := by
      by_cases u : i<2*r+1
      · obtain ⟨F,b⟩ := f i u
        exact ⟨F,fun _ => b⟩
      · exact ⟨0,by simp [u]⟩
    choose F g using allF
    refine ⟨K j*S,F,jne,fun i hi => ?_,fun i hi => (g i (by omega)).1,?_⟩
    · simpa [lastTurn,hi.ne] using (g i (by omega)).2
    · obtain ⟨u,v⟩ := g (2*r) (by omega)
      rw [← u,mul_assoc,v,← mul_assoc]
      simp [lastTurn,← Complex.coe_smul]
end
end RotationMemory
end

/- Device -/
section
namespace RotationMemory
open Matrix Finset HorizonProof
open scoped MatrixOrder ComplexOrder Matrix.Norms.Operator
noncomputable section

def ValidWord (n : ℕ) (w : List ℕ) := ∀ k ∈ w, k+1<n
variable {α J : Type} [Fintype α] [DecidableEq α] [Fintype J]
def back (K : ℕ → J → CMat α) (B : CMat α) (w : List ℕ) :=
  w.foldl (fun X k => ∑ j, star (K k j)*X*K k j) B

omit [DecidableEq α] in
theorem backAppend (K : ℕ → J → CMat α) (B : CMat α) (w : List ℕ) (k : ℕ) :
    back K B (w++[k]) = ∑ j, star (K k j)*back K B w*K k j := by simp [back]

theorem backBound (K : ℕ → J → CMat α) (tp : ∀ k, ∑ j, star (K k j)*K k j=1)
    (B : CMat α) (bd : -1 ≤ B ∧ B ≤ 1) (w : List ℕ) :
    -1 ≤ back K B w ∧ back K B w ≤ 1 := by
  induction w using List.reverseRecOn with
  | nil => exact bd
  | append_singleton w k ih =>
    rw [backAppend]
    constructor
    · calc
        _ = ∑ j, star (K k j)*(-1)*K k j := by simp [sum_neg_distrib,tp]
        _ ≤ _ := sum_le_sum fun j _ => star_left_conjugate_le_conjugate ih.1 _
    · calc
        _ ≤ ∑ j, star (K k j)*1*K k j :=
          sum_le_sum fun j _ => star_left_conjugate_le_conjugate ih.2 _
        _ = _ := by simp [tp]

theorem backUnit (U : ℕ → CMat α) (B : CMat α) (w : List ℕ) :
    back (fun k (_ : Unit) => U k) B w = star (runU U w)*B*runU U w := by
  induction w using List.reverseRecOn with
  | nil => simp [back,runU]
  | append_singleton w k ih => simp [backAppend,ih,appendU,star_mul,mul_assoc]

structure Device (n T : ℕ) (e : ℝ) (α J : Type) [Fintype α] [DecidableEq α] [Fintype J] where
  K : ℕ → J → CMat α
  B : CMat α
  τ : CMat α
  ρ : ℕ → ℝ → CMat α
  tp : ∀ k, ∑ j, star (K k j)*K k j=1
  bd : -1 ≤ B ∧ B ≤ 1
  hidden : ∀ i, i<n → ρ i 1+ρ i (-1)=(2:ℂ) • τ
  tests : ∀ i, i<n → ∀ s, |s|=1 → 0 ≤ ρ i s ∧ trace (ρ i s)=1 ∧
    ∀ w : List ℕ, w.length ≤ T → ValidWord n w →
      |(trace (back K B w*ρ i s)).re-s*run w i| ≤ 2*e

def Fits (n T : ℕ) (e : ℝ) (D : ℕ) :=
  ∃ (α J : Type) (_ : Fintype α) (_ : DecidableEq α) (_ : Fintype J),
    Fintype.card α = D ∧ Nonempty (Device n T e α J)

variable {n T : ℕ} {e : ℝ}
def Device.diff (M : Device n T e α J) (i : ℕ) := if i<n then M.ρ i 1-M.τ else 0

theorem Device.law (M : Device n T e α J) (hn : 0<n) :
    0 ≤ M.τ ∧ trace M.τ=1 ∧ (∀ i, 0 ≤ M.τ+M.diff i) ∧ (∀ i, 0 ≤ M.τ-M.diff i) := by
  have a := M.tests 0 hn 1 (by norm_num)
  have b := M.tests 0 hn (-1) (by norm_num)
  have h := M.hidden 0 hn
  have p : 0 ≤ M.τ := by
    have q := add_nonneg a.1 b.1
    rw [h,← Complex.ofReal_ofNat,Complex.coe_smul] at q
    have y := smul_nonneg (by norm_num : (0:ℝ) ≤ 1/2) q
    simpa [smul_smul] using y
  have t := congrArg trace h
  rw [trace_add,a.2.1,b.2.1,trace_smul,smul_eq_mul] at t
  refine ⟨p,by linear_combination -t/2,?_,?_⟩
  · intro i
    unfold diff
    split
    · rename_i hi
      rw [add_sub_cancel]
      exact (M.tests i hi 1 (by norm_num)).1
    · simpa using p
  · intro i
    unfold diff
    split
    · rename_i hi
      have k := M.hidden i hi
      rw [two_smul] at k
      rw [show M.τ-(M.ρ i 1-M.τ) = M.ρ i (-1) by rw [← add_sub_cancel_left (M.ρ i 1) (M.ρ i (-1)),k]; abel]
      exact (M.tests i hi (-1) (by norm_num)).1
    · simpa using p

theorem Device.score (M : Device n T e α J) (i : ℕ) (hi : i<n) (w : List ℕ)
    (t : w.length ≤ T) (valid : ValidWord n w) :
    |(trace (back M.K M.B w*M.diff i)).re - run w i| ≤ 2*e := by
  have a := abs_le.mp ((M.tests i hi 1 (by norm_num)).2.2 w t valid)
  have b := abs_le.mp ((M.tests i hi (-1) (by norm_num)).2.2 w t valid)
  have u := M.hidden i hi
  rw [two_smul] at u
  have r := congrArg (fun Y => (trace (back M.K M.B w*Y)).re) u
  simp only [mul_add,trace_add,Complex.add_re] at r
  rw [diff,ite_eq_left hi,mul_sub,trace_sub,Complex.sub_re]
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem Device.two (M : Device n T e α J) (hn : 0<n) (he : e < 1/2) :
    2 ≤ Fintype.card α := by
  by_contra! bad
  have sub : Subsingleton α := Fintype.card_le_one_iff_subsingleton.mp (by omega)
  have z : M.diff 0 = 0 := by
    have t : trace (M.diff 0)=0 := by
      rw [diff,ite_eq_left hn,trace_sub,(M.tests 0 hn 1 (by norm_num)).2.1,
        (M.law hn).2.1,sub_self]
    ext i j
    rw [Subsingleton.elim j i,Matrix.zero_apply]
    rw [trace,sum_eq_single_of_mem i (mem_univ i)] at t
    · exact t
    · intro k _ ne; exact (ne (Subsingleton.elim _ _)).elim
  have b := M.score 0 hn [] (by simp) (by simp [ValidWord])
  simp [z,run,start] at b
  linarith
end
end RotationMemory
end

/- ExactTime -/
section
namespace RotationMemory
open Matrix Finset HorizonProof
open scoped MatrixOrder ComplexOrder Matrix.Norms.Operator
noncomputable section
variable {n T : ℕ}

theorem exactDevice (hn : 3 ≤ n) (T : ℕ) : Fits n T 0 (deadlineLevels n T) := by
  obtain ⟨r,U,B,τ,ρ,d,u,b,mid,h⟩ := theoremFourUpper n T hn
  refine ⟨Lab r,Unit,inferInstance,inferInstance,inferInstance,d,
    ⟨⟨fun k _ => U k,B,τ,ρ,?_,b,fun i _ => mid i,?_⟩⟩⟩
  · intro k
    simpa [runU] using u [k]
  intro i hi s hs
  obtain ⟨pos,tr,eq⟩ := h i hi s hs
  refine ⟨pos,tr,fun w t valid => ?_⟩
  rw [backUnit,mul_assoc,trace_mul_comm,← mul_assoc,eq w t valid]
  simp

theorem exactNecessity {D : ℕ} (hn : 3 ≤ n) (fit : Fits n T 0 D) :
    deadlineLevels n T ≤ D := by
  obtain ⟨α,J,f,d,j,rfl,⟨M⟩⟩ := fit
  rw [deadlineLevels]
  split
  · exact M.two (by omega) (by norm_num)
  let m := min n (T+1)
  let cut := fun w : List ℕ => w.filter fun k => decide (k+1<m)
  have bound : m ≤ n := min_le_left _ _
  obtain ⟨p,u,l,h⟩ := M.law (by omega)
  refine exactLower m (by unfold m; omega) M.τ p u M.diff l h
    (fun w => back M.K M.B (cut w)) (fun w _ => backBound M.K M.tp M.B M.bd (cut w))
    ?_ (M.K (m-2)) (M.tp _) ?_
  · intro w hw i hi
    have len : (cut w).length ≤ T := by
      have a : (cut w).length ≤ w.length := List.length_filter_le _ _
      unfold m at hw; omega
    have v : ValidWord n (cut w) := fun k hk =>
      (of_decide_eq_true (List.mem_filter.mp hk).2 : k+1<m).trans_le bound
    have a := M.score i (by omega) (cut w) len v
    rw [mul_zero,abs_nonpos_iff,sub_eq_zero] at a
    exact a.trans (congrFun (HorizonProof.truncate w m hw) i)
  intro w hw
  have e : m-2+1<m := by omega
  simp [cut,e,backAppend]

theorem theoremFourExact (n T : ℕ) (hn : 3 ≤ n) :
    IsLeast {D | Fits n T 0 D} (deadlineLevels n T) :=
  ⟨exactDevice hn T,fun _ h => exactNecessity hn h⟩
end
end RotationMemory
end

/- Paths -/
section
namespace RotationMemory
open Matrix Finset HorizonProof
open scoped MatrixOrder ComplexOrder Matrix.Norms.Operator
noncomputable section
variable {α J : Type} [Fintype α] [DecidableEq α] [Fintype J]
theorem wordKraus (K : ℕ → J → CMat α) (tp : ∀ k, ∑ j, star (K k j)*K k j=1)
    (T : ℕ) : ∃ (I : Type) (_ : Fintype I), ∀ w : List ℕ, w.length ≤ T →
      ∃ L : I → CMat α, (∑ j, star (L j)*L j)=1 ∧
        ∀ X, back K X w = ∑ j, star (L j)*X*L j := by
  induction T with
  | zero =>
    refine ⟨Unit,inferInstance,?_⟩
    intro w h
    have t := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero h)
    subst w
    exact ⟨fun _ => 1,by simp,by intro X; simp [back]⟩
  | succ T ih =>
    obtain ⟨I,f,a⟩ := ih
    refine ⟨Unit ⊕ (I × J),inferInstance,?_⟩
    rintro (_|⟨k,w⟩) h
    · exact ⟨Sum.elim (fun _ => 1) (fun _ => 0),by simp [Fintype.sum_sum_type],
        by intro X; simp [Fintype.sum_sum_type,back]⟩
    obtain ⟨L,u,e⟩ := a w (Nat.le_of_succ_le_succ h)
    let R := Sum.elim (fun _ : Unit => (0:CMat α)) (fun p : I × J => K k p.2 * L p.1)
    have eq (X : CMat α) : (∑ j, star (R j)*X*R j) =
        ∑ i, star (L i)*(∑ j, star (K k j)*X*K k j)*L i := by
      simp [R,Fintype.sum_sum_type,Fintype.sum_prod_type,Finset.mul_sum,Finset.sum_mul,mul_assoc]
    refine ⟨R,?_,fun X => ?_⟩
    · simpa [tp,u] using eq 1
    rw [eq,← e]
    rfl

omit [DecidableEq α] in
theorem cyclicAverage (L : J → CMat α) (X Y : CMat α) :
    trace (X * ∑ j, L j*Y*star (L j)) = trace ((∑ j, star (L j)*X*L j)*Y) := by
  rw [Finset.mul_sum,Finset.sum_mul,trace_sum,trace_sum]
  apply sum_congr rfl
  intro i _
  rw [← mul_assoc,trace_mul_cycle]
  simp only [mul_assoc]
end
end RotationMemory
end

/- Encoding -/
section
namespace RotationMemory
open Matrix Finset SignMemory HorizonProof
open scoped MatrixOrder ComplexOrder Matrix.Norms.Operator
noncomputable section
def SignWords (n T m : ℕ) (a : ℝ) :=
  ∃ (write : Bits m → List ℕ) (read : Fin m → List ℕ) (site : Fin m → ℕ),
    (∀ x, (write x).length ≤ T) ∧ (∀ i, site i < n) ∧
    ∀ x i, (read i ++ write x).length ≤ T ∧ ValidWord n (read i ++ write x) ∧
      a ≤ sg x i * run (read i ++ write x) (site i)

theorem signLower {n T m D : ℕ} {e a : ℝ} (hn : 0<n) (he : e < 1/2)
    (ha : 2*e < a) (fit : Fits n T e D) (encoding : SignWords n T m a) :
    m*(a-2*e)^2 ≤ 96*(Real.log D/Real.log 2) := by
  obtain ⟨α,J,f,h,j,rfl,⟨M⟩⟩ := fit
  obtain ⟨write,read,site,t,b,w⟩ := encoding
  obtain ⟨I,g,u⟩ := wordKraus M.K M.tp T
  choose L tp expansion using fun x => u (write x) (t x)
  obtain ⟨p,q,l,r⟩ := M.law hn
  have bd i := backBound M.K M.tp M.B M.bd (read i)
  refine signChannels M.τ p q (fun i => M.diff (site i)) (fun i => l _) (fun i => r _) L tp
    (fun i => back M.K M.B (read i)) (fun i => (bd i).1) (fun i => (bd i).2) _
    (sub_pos.mpr ha) ?_ (M.two hn he)
  intro x i
  obtain ⟨len,val,d⟩ := w x i
  have s := abs_le.mp (M.score (site i) (b i) _ len val)
  have eq : back M.K (back M.K M.B (read i)) (write x) =
      back M.K M.B (read i ++ write x) := by simp [back]
  rw [cyclicAverage,← expansion,eq]
  unfold sg at d ⊢
  split <;> split_ifs at d <;> linarith

def CloseRows (n T m : ℕ) (e : ℝ) := ∀ w : List ℕ, w.length ≤ T → ValidWord n w →
  ∀ i, i<n → |run (w.filter fun k => decide (k+1<m)) i-run w i| ≤ 2*e

theorem closeDevice {n T m : ℕ} {e : ℝ} (hm : 2 ≤ m) (h : CloseRows n T m e) :
    Fits n T e (2^(m/2)) := by
  refine ⟨Lab (m/2),Unit,inferInstance,inferInstance,inferInstance,by simp [Lab],
    ⟨⟨fun k _ => pulse m k,gamma (m/2) 0,_,spinLoad m,fun k => by simpa using pulseUnit m k,
      spinDetector _,fun i _ => spinMid m i,?_⟩⟩⟩
  intro i hi s hs
  refine ⟨spinPos _ _ _ hs,spinTrace hm i s,fun w t v => ?_⟩
  let z := w.filter fun k => decide (k+1<m)
  have away (a : ¬i<m) : run z i = 0 := by
    have zero (l : List ℕ) (u : ∀ k ∈ l, k+1<m) : run l i = 0 := by
      induction l using List.reverseRecOn with
      | nil => simp [run,start,show i≠0 by omega]
      | append_singleton l k ih =>
        have b := u k (by simp)
        rw [HorizonProof.append]
        simp [turn,show i ≠ k by omega,show i ≠ k+1 by omega,ih (fun j hj => u j (by simp [hj]))]
    exact zero z (fun k hk => of_decide_eq_true (List.mem_filter.mp hk).2)
  rw [backUnit,pullSweep m (by omega),trace_mul_comm,spinMean hm]
  have eq : (if i<m then ((s*run z i:ℝ):ℂ) else 0) = ((s*run z i:ℝ):ℂ) := by
    split
    · rfl
    · rename_i a; rw [away a,mul_zero,Complex.ofReal_zero]
  rw [eq,Complex.ofReal_re,← mul_sub,abs_mul,hs,one_mul]
  exact h w t v i hi
end
end RotationMemory
end

/- Comparison -/
section
namespace RotationMemory
open Real HorizonProof
noncomputable section
def levels (n T : ℕ) (e : ℝ) := sInf {D : ℕ | Fits n T e D}
theorem closeAll (n T : ℕ) (e : ℝ) (he : 0 ≤ e) : CloseRows n T n e := by
  intro w _ v i _
  rw [List.filter_eq_self.mpr (fun k h => decide_eq_true (v k h)),sub_self,abs_zero]
  positivity

theorem levelSpec (n T : ℕ) (hn : 3 ≤ n) (e : ℝ) (he : 0 ≤ e) :
    IsLeast {D : ℕ | Fits n T e D} (levels n T e) := by
  have f := closeDevice (show 2 ≤ n by omega) (closeAll n T e he)
  exact ⟨Nat.sInf_mem ⟨_,f⟩,fun _ h => Nat.sInf_le h⟩

theorem sandwich {n T m k : ℕ} {e a : ℝ} (hn : 3 ≤ n) (he : 0 ≤ e) (small : e<1/2)
    (gap : 2*e<a) (signs : SignWords n T k a) (hm : 2 ≤ m) (close : CloseRows n T m e) :
    k*(a-2*e)^2/96 ≤ log (levels n T e)/log 2 ∧
    log (levels n T e)/log 2 ≤ (↑(m/2:ℕ):ℝ) := by
  obtain ⟨fit,least⟩ := levelSpec n T hn e he
  change Fits n T e (levels n T e) at fit
  constructor
  · linarith [signLower (by omega) small gap fit signs]
  · have le := least (closeDevice hm close)
    have pos : 0 < levels n T e := by
      obtain ⟨α,J,f,d,j,c,⟨M⟩⟩ := fit
      have := M.two (by omega) small
      omega
    have h := log_le_log (by exact_mod_cast pos : (0:ℝ)<levels n T e)
      (show (levels n T e : ℝ) ≤ 2^(m/2) by exact_mod_cast le)
    rw [log_pow] at h
    exact (div_le_iff₀ (log_pos (by norm_num : (1:ℝ)<2))).mpr h

theorem fromWords {n T R C J : ℕ} {e a : ℝ} (hn : 3 ≤ n) (he : 0 ≤ e) (small : e<1/2)
    (gap : 2*e<a) (c : 1 ≤ C) (j : 1 ≤ J) (endpt : J ≤ R)
    (signs : SignWords n T (J-1) a)
    (window : ∀ m, m ≤ n → (m ≤ R ∨ ¬CloseRows n T m e) → m ≤ C*J) :
    (min n R:ℝ) ≤ C*(96/(a-2*e)^2+1)*(log (levels n T e)/log 2) ∧
    log (levels n T e)/log 2 ≤ C*(min n R:ℝ) := by
  let m := min n (C*R+1)
  have cr : 1 ≤ C*R := Nat.mul_pos c (j.trans endpt)
  have hm : 2 ≤ m := by unfold m; omega
  have close : CloseRows n T m e := by
    by_cases h : n ≤ C*R+1
    · simpa [m,h] using closeAll n T e he
    by_contra bad
    have b := window m (min_le_left _ _) (.inr bad)
    have := b.trans (Nat.mul_le_mul_left _ endpt)
    unfold m at this; omega
  obtain ⟨l,u⟩ := sandwich hn he small gap signs hm close
  have dd : 2 ≤ levels n T e := by
    have fit : Fits n T e (levels n T e) := (levelSpec n T hn e he).1
    obtain ⟨α,I,f,d,i,c,⟨M⟩⟩ := fit
    rw [← c]; exact M.two (by omega) small
  have one : 1 ≤ log (levels n T e)/log 2 :=
    (one_le_div (log_pos (by norm_num : (1:ℝ)<2))).mpr
      (log_le_log (by norm_num) (by exact_mod_cast dd))
  have cover := window (min n R) (min_le_left _ _) (.inl (min_le_right _ _))
  constructor
  · have p : 0 < (a-2*e)^2 := pow_pos (sub_pos.mpr gap) _
    rw [Nat.cast_sub j,Nat.cast_one] at l
    have b : (J:ℝ)-1 ≤ 96/(a-2*e)^2*(log (levels n T e)/log 2) := by
      rw [div_mul_eq_mul_div,le_div_iff₀ p]; linarith
    rw [mul_assoc]
    apply le_trans (show min (n:ℝ) (R:ℝ) ≤ C*(J:ℝ) by exact_mod_cast cover)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [add_mul,one_mul]; linarith
  · apply u.trans
    have x : m/2 ≤ C*min n R := by
      rcases le_total n R with h|h
      · rw [min_eq_left h]; have := Nat.mul_le_mul_right n c; unfold m; omega
      · rw [min_eq_right h]; unfold m; omega
    exact_mod_cast x
end
end RotationMemory
end

/- Transport -/
section
namespace Transport
noncomputable section

variable {ι : Type} [Fintype ι]

def energy (a : ι → ℝ) : ℝ := ∑ i, (a i)^2
def mid (a b : ι → ℝ) (i : ι) : ℝ := (a i + b i)/2

theorem nonneg (a : ι → ℝ) : 0 ≤ energy a :=
  Finset.sum_nonneg (fun i _ => sq_nonneg (a i))

theorem parallelogram (a b : ι → ℝ) :
    energy (mid a b) + energy (fun i => (a i - b i)/2) =
      (energy a + energy b)/2 := by
  unfold energy mid
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  conv_rhs => rw [div_eq_mul_inv, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem coordinate (a : ι → ℝ) (i : ι) : (a i)^2 ≤ energy a :=
  Finset.single_le_sum (f := fun j => (a j)^2) (fun j _ => sq_nonneg (a j))
    (Finset.mem_univ i)

structure Pair (ι : Type) [Fintype ι] where
  a : ι → ℝ
  b : ι → ℝ
  ha : energy a = 1
  hb : energy b = 1

def center (p : Pair ι) := mid p.a p.b

theorem residual (p : Pair ι) :
    1 - energy (center p) = energy (fun i => (p.a i - p.b i)/2) := by
  unfold center
  linarith [parallelogram p.a p.b, p.ha, p.hb]

theorem detection (p : Pair ι) (i : ι) {e : ℝ} (he : 0 ≤ e)
    (h : 2*e ≤ |p.a i - p.b i|) :
    e^2 ≤ 1 - energy (center p) := by
  rw [residual]
  apply le_trans _ (coordinate _ i)
  have ht := mul_self_le_mul_self (by linarith : 0 ≤ 2*e) h
  rw [← sq, ← sq, sq_abs] at ht
  nlinarith

structure Window (ι : Type) [Fintype ι] where
  left : (ι → ℝ) → ℝ
  inside : (ι → ℝ) → ℝ
  hl : ∀ x, 0 ≤ left x
  hi : ∀ x, 0 ≤ inside x
  sub : ∀ x, left x + inside x ≤ energy x

def right (w : Window ι) (p : Pair ι) :=
  1 - w.left (center p) - w.inside (center p)

theorem collected (w : Window ι) (p : Pair ι) (i : ι) {e : ℝ} (he : 0 ≤ e)
    (h : 2*e ≤ |p.a i - p.b i|) : e^2 ≤ right w p := by
  unfold right
  linarith [detection p i he h, w.sub (center p)]

theorem admissible (w : Window ι) (p : Pair ι) :
    0 ≤ w.left (center p) ∧ 0 ≤ w.inside (center p) ∧ 0 ≤ right w p := by
  refine ⟨w.hl _, w.hi _, ?_⟩
  unfold right
  linarith [w.sub (center p), residual p, nonneg (fun i => (p.a i - p.b i)/2)]

/-- Outside coordinates in this vector are masked to zero. -/
structure Strip (ι : Type) [Fintype ι] extends Window ι where
  view : (ι → ℝ) → ι → ℝ
  norm : ∀ x, inside x = energy (view x)

structure Frame (ι : Type) where
  l : ℝ
  x : ι → ℝ
  r : ℝ

def project (w : Strip ι) (p : Pair ι) : Frame ι :=
  ⟨w.left (center p), w.view (center p), right w.toWindow p⟩

def Valid (f : Frame ι) : Prop :=
  0 ≤ f.l ∧ 0 ≤ f.r ∧ f.l + energy f.x + f.r = 1

theorem valid (w : Strip ι) (p : Pair ι) : Valid (project w p) := by
  obtain ⟨a, _, b⟩ := admissible w.toWindow p
  refine ⟨a, b, ?_⟩
  simp only [project, right, w.norm]
  ring

def Other (x y : ι → ℝ) (i : ι) := ∀ j, j ≠ i → x j = y j

theorem change (x y : ι → ℝ) (i : ι) (h : Other x y i) :
    energy x - energy y = x i ^ 2 - y i ^ 2 := by
  classical
  unfold energy
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_eq_single i
  · intro j _ ne
    rw [h j ne, sub_self]
  · simp

/-- Unchanged interior path letters and two energy reservoirs. The boundary
    update relation is the orbit relation on a three-dimensional sphere. -/
inductive Move (g : (ι → ℝ) → (ι → ℝ) → Prop) (a b : Frame ι) : Prop
  | stay (h : a = b)
  | gate (hg : g a.x b.x) (hl : a.l = b.l) (hr : a.r = b.r)
  | left (i : ι) (ho : Other a.x b.x i) (hr : a.r = b.r)
      (hl : a.l + a.x i ^ 2 = b.l + b.x i ^ 2)
  | right (i : ι) (ho : Other a.x b.x i) (hl : a.l = b.l)
      (hr : a.r + a.x i ^ 2 = b.r + b.x i ^ 2)

inductive Local (g : (ι → ℝ) → (ι → ℝ) → Prop) (a b : Frame ι) : Prop
  | far (hx : a.x = b.x) (hl : a.l = b.l)
  | gate (hg : g a.x b.x) (hl : a.l = b.l) (hn : energy a.x = energy b.x)
  | left (i : ι) (ho : Other a.x b.x i) (h : a.l + energy a.x = b.l + energy b.x)
  | right (i : ι) (ho : Other a.x b.x i) (hl : a.l = b.l)

variable {g : (ι → ℝ) → (ι → ℝ) → Prop}

theorem compressStep (a b : Frame ι) (va : Valid a) (vb : Valid b)
    (h : Local g a b) : Move g a b := by
  have ha := va.2.2
  have hb := vb.2.2
  cases h with
  | far hx hl =>
    have hr : a.r = b.r := by rw [hx, hl] at ha; linarith
    apply Move.stay
    cases a
    cases b
    simp_all
  | gate hg hl hn => exact .gate hg hl (by linarith)
  | left i ho h =>
    exact .left i ho (by linarith) (by linarith [change _ _ i ho])
  | right i ho hl =>
    exact .right i ho hl (by linarith [change _ _ i ho])

theorem trajectory (w : Strip ι) (p : ℕ → Pair ι) (T : ℕ)
    (steps : ∀ t < T, Local g (project w (p t)) (project w (p (t+1))))
    (start : w.left (center (p 0)) = 1)
    (i : ι) {e : ℝ} (he : 0 ≤ e)
    (gap : 2*e ≤ |(p T).a i - (p T).b i|) :
    ∃ f : ℕ → Frame ι, (f 0).l = 1 ∧ (∀ t, Valid (f t)) ∧
      (∀ t < T, Move g (f t) (f (t+1))) ∧ e^2 ≤ (f T).r := by
  exact ⟨fun t => project w (p t), start, fun _ => valid _ _,
    fun t ht => compressStep _ _ (valid _ _) (valid _ _) (steps t ht),
    collected w.toWindow _ i he gap⟩


/-- Disjoint subintervals have a cheap member. -/
theorem cheap {α : Type} [Fintype α] [Nonempty α] (work : α → ℕ) (T : ℕ)
    (budget : ∑ i, work i ≤ T) :
    ∃ i, Fintype.card α * work i ≤ T := by
  by_contra! h
  have hs := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
    (fun i _ => h i)
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul,
    ← Finset.mul_sum] at hs
  exact (not_lt_of_ge (Nat.mul_le_mul_left _ budget)) hs

/-- Many light cuts even after losing all heavy positions and their translates. -/
theorem manyPairs (candidates heavy good : ℕ)
    (cover : candidates ≤ good + heavy + heavy)
    (small : 4*heavy ≤ candidates) : candidates ≤ 2*good := by omega


/-- Fixed-deadline comparison through one routing capacity J. The hypotheses
    separate the compilation and information-theoretic steps from this proof.
    Q is the rounded bit cost. C and K are positive integer loss factors. -/
theorem profileLaw (n R Q J C K : ℕ) (cpos : 0 < C)
    (witness : ℕ → Prop)
    (truncate : ∀ m, 1 ≤ m → m ≤ n → ¬witness m → Q ≤ m)
    (full : Q ≤ n)
    (compile : ∀ m, m ≤ n → witness m → m ≤ C*J)
    (endpoint : J ≤ R)
    (source : ∀ m, m ≤ n → m ≤ R → witness m)
    (information : J ≤ K*Q) :
    min n R ≤ (C*K)*Q ∧ Q ≤ C*min n R + 1 := by
  constructor
  · rw [Nat.mul_assoc]
    exact le_trans (compile _ (min_le_left _ _) (source _ (min_le_left _ _) (min_le_right _ _)))
      (Nat.mul_le_mul_left _ information)
  rcases le_total n R with hn | hr
  · rw [min_eq_left hn]
    have h := Nat.mul_le_mul_right n cpos
    rw [Nat.one_mul] at h
    omega
  rw [min_eq_right hr]
  by_cases h : C*R+1 ≤ n
  · have hw : ¬witness (C*R+1) := fun hw => by
      have := le_trans (compile _ h hw) (Nat.mul_le_mul_left C endpoint)
      omega
    exact truncate _ (by omega) h hw
  omega


theorem lightPair (a : ℕ → ℕ) (b d : ℕ) (hd : d < b) :
    ∃ i, i + d < b ∧ (b - d) * (a i + a (i+d)) ≤
      2 * ∑ j ∈ Finset.range b, a j := by
  have h₁ : ∑ j ∈ Finset.range (b-d), a j ≤ ∑ j ∈ Finset.range b, a j :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.sub_le b d))
      (fun _ _ _ => Nat.zero_le _)
  have h₂ : ∑ i ∈ Finset.range (b-d), a (i+d) ≤ ∑ j ∈ Finset.range b, a j := by
    have ht := Finset.sum_range_add a d (b-d)
    rw [Nat.add_sub_of_le hd.le] at ht
    simp_rw [Nat.add_comm _ d]
    omega
  by_contra! bad
  have lt := Finset.sum_lt_sum_of_nonempty
    (Finset.nonempty_range_iff.mpr (by omega : b-d ≠ 0))
    (fun i hi => bad i (by have := Finset.mem_range.mp hi; omega))
  rw [Finset.sum_const, Finset.card_range, smul_eq_mul, ← Finset.mul_sum,
      Finset.sum_add_distrib] at lt
  exact (not_lt_of_ge (Nat.mul_le_mul_left (b-d) (by omega))) lt

/-- Every desired spacing simultaneously, in one cheap block. -/
theorem windowSelection {α : Type} [Fintype α] [Nonempty α]
    (hit : α → ℕ → ℕ) (b T : ℕ)
    (budget : (∑ i, ∑ j ∈ Finset.range b, hit i j) ≤ T) :
    ∃ i, Fintype.card α * (∑ j ∈ Finset.range b, hit i j) ≤ T ∧
      ∀ d, d < b → ∃ j, j + d < b ∧
        Fintype.card α * ((b-d) * (hit i j + hit i (j+d))) ≤ 2*T := by
  obtain ⟨i, hi⟩ := cheap _ T budget
  refine ⟨i, hi, ?_⟩
  intro d hd
  obtain ⟨j, hj, h⟩ := lightPair (hit i) b d hd
  refine ⟨j, hj, le_trans (Nat.mul_le_mul_left _ h) ?_⟩
  rw [Nat.mul_left_comm]
  exact Nat.mul_le_mul_left 2 hi

end
end Transport
end

/- PulseProof -/
section
/-! Exact positive-letter projection and ideal boundary rotations. -/
namespace Transport.Pulse
noncomputable section

variable {N : ℕ}

abbrev Vec (N : ℕ) := Fin N → ℝ

def mask (P : Fin N → Prop) [DecidablePred P] (x : Vec N) : Vec N :=
  fun i => if P i then x i else 0

def L (p : Fin N) (x : Vec N) := mask (fun i => i ≤ p) x

def M (p q : Fin N) (x : Vec N) := mask (fun i => p < i ∧ i ≤ q) x

theorem split (p q : Fin N) (hpq : p < q) (x : Vec N) :
    energy (L p x) + energy (M p q x) = energy (L q x) := by
  unfold energy
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i ≤ p
  · simp [L, M, mask, hi, hi.trans hpq.le, not_lt_of_ge hi]
  · simp [L, M, mask, hi, lt_of_not_ge hi]

theorem bounded (p : Fin N) (x : Vec N) : energy (L p x) ≤ energy x := by
  apply Finset.sum_le_sum
  intro i _
  by_cases hi : i ≤ p
  · simp [L, mask, hi]
  · simpa [L, mask, hi] using sq_nonneg (x i)

def strip (p q : Fin N) (h : p < q) : Strip (Fin N) where
  left x := energy (L p x)
  inside x := energy (M p q x)
  hl _ := nonneg _
  hi _ := nonneg _
  sub x := (split p q h x).le.trans (bounded _ _)
  view := M p q
  norm _ := rfl

structure Gate (u v : Fin N) (a b : Vec N) : Prop where
  fst : b u = (3 * a u - 4 * a v) / 5
  snd : b v = (4 * a u + 3 * a v) / 5
  away : ∀ i, i ≠ u → i ≠ v → a i = b i

variable {u v p q : Fin N} {a b : Vec N}

theorem Gate.preserve (g : Gate u v a b) (hn : u ≠ v) :
    energy a = energy b := by
  let c : Vec N := fun i => if i = u then b i else a i
  have h₁ : Other a c u := by
    intro j hj
    simp [c, hj]
  have h₂ : Other c b v := by
    intro j hj
    by_cases hu : j = u
    · simp [c, hu]
    · simp [c, hu, g.away j hu hj]
  have h := change _ _ _ h₁
  have k := change _ _ _ h₂
  simp only [c, ite_eq_left rfl, ite_eq_right (Ne.symm hn), g.fst, g.snd] at h k
  linarith

theorem Gate.masked (g : Gate u v a b) (P : Fin N → Prop) [DecidablePred P]
    (hu : P u) (hv : P v) : Gate u v (mask P a) (mask P b) where
  fst := by simp [mask, hu, hv, g.fst]
  snd := by simp [mask, hu, hv, g.snd]
  away i x y := by simp [mask, g.away i x y]

theorem unchanged (P : Fin N → Prop) [DecidablePred P]
    (hu : ¬ P u) (hv : ¬ P v)
    (away : ∀ i, i ≠ u → i ≠ v → a i = b i) :
    mask P a = mask P b := by
  funext i
  by_cases h : P i
  · simp [mask, h, away i (by rintro rfl; contradiction) (by rintro rfl; contradiction)]
  · simp [mask, h]

/-- Full row and a second row that may omit the current letter only
outside the shared prefix. Indices refer to sites, starting at zero. -/
def Step (q u v : Fin N) (s t : Pair (Fin N)) : Prop :=
  v.val = u.val + 1 ∧ Gate u v s.a t.a ∧
  (Gate u v s.b t.b ∨ (q < v ∧ s.b = t.b))

variable {s t : Pair (Fin N)}

theorem Step.common (h : Step q u v s t) (hv : v ≤ q) :
    Gate u v (center s) (center t) := by
  rcases h with ⟨_, x, y | ⟨hy, _⟩⟩
  · constructor
    · simp only [center, mid, x.fst, y.fst]
      ring
    · simp only [center, mid, x.snd, y.snd]
      ring
    · intro i h₁ h₂
      simp [center, mid, x.away i h₁ h₂, y.away i h₁ h₂]
  · exact (not_lt_of_ge hv hy).elim

theorem Step.away (h : Step q u v s t) (i : Fin N) (hu : i ≠ u) (hv : i ≠ v) :
    center s i = center t i := by
  rcases h with ⟨_, x, y | ⟨_, y⟩⟩
  · simp [center, mid, x.away i hu hv, y.away i hu hv]
  · simp [center, mid, x.away i hu hv, y]

/-- Exact classification by cut, including the affected boundary index.
Energy stored in the left and right reservoirs is encoded by f.l and f.r. -/
def Realizes (p q u v : Fin N) (f g : Frame (Fin N)) : Prop :=
  (v ≤ p ∨ q < u) ∧ f = g ∨
  (p < u ∧ v ≤ q) ∧ Gate u v f.x g.x ∧ f.l = g.l ∧ f.r = g.r ∨
  u = p ∧ Other f.x g.x v ∧ f.r = g.r ∧ f.l + f.x v ^ 2 = g.l + g.x v ^ 2 ∨
  u = q ∧ Other f.x g.x u ∧ f.l = g.l ∧ f.r + f.x u ^ 2 = g.r + g.x u ^ 2

theorem Step.exact (h : Step q u v s t) (hp : p < q) :
    Realizes p q u v (project (strip p q hp) s) (project (strip p q hp) t) := by
  have adj := h.1
  have huv : u ≠ v := by omega
  let f := project (strip p q hp) s
  let g := project (strip p q hp) t
  have vf : f.l + energy f.x + f.r = 1 := (valid _ _).2.2
  have vg : g.l + energy g.x + g.r = 1 := (valid _ _).2.2
  have rightEq (hv : v ≤ q) : f.r = g.r := by
    change 1 - energy (L p (center s)) - energy (M p q (center s)) =
      1 - energy (L p (center t)) - energy (M p q (center t))
    rw [sub_sub, sub_sub, split p q hp, split p q hp]
    congr 1
    exact ((h.common hv).masked (fun i => i ≤ q) (by omega) hv).preserve huv
  have leftEq (hu : p < u) : f.l = g.l := by
    exact congrArg energy (unchanged (fun i => i ≤ p) (by omega) (by omega) h.away)
  change Realizes p q u v f g
  by_cases ext : v ≤ p ∨ q < u
  · have hx : f.x = g.x :=
      unchanged (fun i => p < i ∧ i ≤ q) (by omega) (by omega) h.away
    have hl : f.l = g.l := by
      rcases ext with hv | hu
      · exact ((h.common (hv.trans hp.le)).masked (fun i => i ≤ p)
          (by omega) hv).preserve huv
      · exact leftEq (hp.trans hu)
    have hr : f.r = g.r := by rw [hx, hl] at vf; linarith
    left
    refine ⟨ext, ?_⟩
    have eq : ∀ a b : Frame (Fin N), a.l = b.l → a.x = b.x → a.r = b.r → a = b := by
      rintro ⟨a,x,b⟩ ⟨c,y,d⟩
      simp only; exact fun e₁ e₂ e₃ => by rw [e₁,e₂,e₃]
    exact eq f g hl hx hr
  right
  by_cases int : p < u ∧ v ≤ q
  · left
    refine ⟨int, ?_, leftEq int.1, rightEq int.2⟩
    exact (h.common int.2).masked (fun i => p < i ∧ i ≤ q) (by omega) (by omega)
  right
  by_cases cut : u = p
  · have ho : Other f.x g.x v := by
      intro i hi
      change M p q (center s) i = M p q (center t) i
      by_cases he : i = u
      · simp [M, mask, he, cut]
      · simp [M, mask, h.away i he hi]
    have hr := rightEq (by omega)
    exact .inl ⟨cut, ho, hr, by linarith [change _ _ _ ho]⟩
  have ho : Other f.x g.x u := by
    intro i hi
    change M p q (center s) i = M p q (center t) i
    by_cases he : i = v
    · simp [M, mask, he, show ¬ v ≤ q by omega]
    · simp [M, mask, h.away i hi he]
  have hl := leftEq (by omega)
  exact .inr ⟨by omega, ho, hl, by linarith [change _ _ _ ho]⟩

/-- A pulse in the discarded tail certifies the same lower bound as
a discrepancy. This also covers a longer chain than the machine. -/
theorem tail (hp : p < q) (i : Fin N) (hi : q < i) :
    center s i ^ 2 ≤ (project (strip p q hp) s).r := by
  change center s i ^ 2 ≤ 1 - energy (L p (center s)) - energy (M p q (center s))
  rw [sub_sub, split p q hp]
  have h : center s i ^ 2 - (L q (center s) i) ^ 2 ≤ energy (center s) -
      energy (L q (center s)) := by
    unfold energy
    rw [← Finset.sum_sub_distrib]
    apply Finset.single_le_sum (f := fun j => center s j ^ 2 - L q (center s) j ^ 2)
      _ (Finset.mem_univ i)
    intro j _
    by_cases hj : j ≤ q
    · simp [L, mask, hj]
    · simpa [L, mask, hj] using sq_nonneg (center s j)
  unfold L
  simp only [L, mask, ite_eq_right (not_le.mpr hi), zero_pow (by decide : 2 ≠ 0), sub_zero] at h
  linarith [residual s, nonneg (fun j => (s.a j - s.b j)/2)]

/-- Coordinates (x,y) are ordered reservoir first, middle endpoint second.
Extend the rotation by identity on the other reservoir site. -/
theorem plane (x y u v : ℝ) (h : x^2 + y^2 = u^2 + v^2) :
    ∃ c d : ℝ, c^2+d^2 = 1 ∧ c*x-d*y = u ∧ d*x+c*y = v := by
  by_cases hz : x^2 + y^2 = 0
  · have hx : x = 0 := by nlinarith [sq_nonneg y]
    have hy : y = 0 := by nlinarith [sq_nonneg x]
    have hu : u = 0 := by nlinarith [sq_nonneg v]
    have hv : v = 0 := by nlinarith [sq_nonneg u]
    exact ⟨1,0, by simp [hx,hy,hu,hv]⟩
  refine ⟨(x*u+y*v)/(x^2+y^2), (x*v-y*u)/(x^2+y^2), ?_, ?_, ?_⟩
  · field_simp
    nlinarith only [congrArg (fun z : ℝ => (x^2+y^2)*z) h]
  · field_simp
    ring
  · field_simp
    ring

/-- Nonnegative amplitudes from reservoir energies in the unit interval. -/
theorem root (r : ℝ) (hr : 0 ≤ r) (hr' : r ≤ 1) :
    ∃ t : ℝ, 0 ≤ t ∧ t^2 = r := by
  let S : Set ℝ := {x | 0 ≤ x ∧ x^2 ≤ r}
  have h0 : (0:ℝ) ∈ S := ⟨le_rfl, by simpa using hr⟩
  have B : ∀ x ∈ S, x ≤ (1 : ℝ) := by
    intro x hx
    nlinarith [hx.2]
  have bd : BddAbove S := ⟨1, fun _ => B _⟩
  let t := sSup S
  have ht : 0 ≤ t := le_csSup bd h0
  have ht' : t ≤ 1 := csSup_le ⟨0,h0⟩ B
  refine ⟨t,ht,le_antisymm ?_ ?_⟩
  · by_contra! big
    let d := (t^2-r)/4
    have hd : 0 < d := by unfold d; linarith
    have hu : t ≤ t - d := by
      apply csSup_le ⟨0,h0⟩
      intro x hx
      have htd : d ≤ t := by unfold d; nlinarith
      have low : r < (t-d)^2 := by
        have h : 4*d = t^2-r := by unfold d; ring
        nlinarith [sq_nonneg d, mul_nonneg (sub_nonneg.mpr ht') hd.le]
      nlinarith [hx.2]
    linarith
  · by_contra! small
    let d := (r-t^2)/4
    have hd : 0 < d := by unfold d; linarith
    have hd' : d ≤ 1 := by unfold d; nlinarith [sq_nonneg t]
    have high : (t+d)^2 ≤ r := by
      have h : 4*d = r-t^2 := by unfold d; ring
      nlinarith [mul_nonneg (sub_nonneg.mpr ht') hd.le,
        mul_nonneg (sub_nonneg.mpr hd') hd.le]
    have hu : t+d ≤ t := le_csSup bd (show t+d ∈ S from ⟨by linarith, high⟩)
    linarith

structure Lift (f : Frame (Fin N)) where
  l : ℝ
  r : ℝ
  left : 0 ≤ l
  right : 0 ≤ r
  lsq : l ^ 2 = f.l
  rsq : r ^ 2 = f.r

def lift (f : Frame (Fin N)) (h : Valid f) : Lift f :=
  let L := root f.l h.1 (by linarith [h.2.1,h.2.2,nonneg f.x])
  let R := root f.r h.2.1 (by linarith [h.1,h.2.2,nonneg f.x])
  ⟨L.choose,R.choose,L.choose_spec.1,R.choose_spec.1,L.choose_spec.2,R.choose_spec.2⟩

def Turn (x y u v : ℝ) :=
  ∃ c d : ℝ, c^2+d^2 = 1 ∧ c*x-d*y = u ∧ d*x+c*y = v

/-- Outside the window nothing changes. Interior letters remain literal
positive gates. Only the two boundary letters use arbitrary plane turns. -/
def Ideal (p q u v : Fin N) {f g : Frame (Fin N)} (a : Lift f) (b : Lift g) :=
  (v ≤ p ∨ q < u) ∧ f.x = g.x ∧ a.l = b.l ∧ a.r = b.r ∨
  (p < u ∧ v ≤ q) ∧ Gate u v f.x g.x ∧ a.l = b.l ∧ a.r = b.r ∨
  u = p ∧ Other f.x g.x v ∧ a.r = b.r ∧ Turn a.l (f.x v) b.l (g.x v) ∨
  u = q ∧ Other f.x g.x u ∧ a.l = b.l ∧ Turn a.r (f.x u) b.r (g.x u)

theorem ideal {f g : Frame (Fin N)} (a : Lift f) (b : Lift g)
    (h : Realizes p q u v f g) : Ideal p q u v a b := by
  have left (hl : f.l = g.l) : a.l = b.l := by
    nlinarith [a.left, b.left, a.lsq, b.lsq]
  have right (hr : f.r = g.r) : a.r = b.r := by
    nlinarith [a.right, b.right, a.rsq, b.rsq]
  rcases h with ⟨h,rfl⟩|⟨h,k,m,n⟩|⟨h,k,m,n⟩|⟨h,k,m,n⟩
  · exact .inl ⟨h,rfl,left rfl,right rfl⟩
  · exact .inr (.inl ⟨h,k,left m,right n⟩)
  · exact .inr (.inr (.inl ⟨h,k,right m,plane _ _ _ _ (by rw [a.lsq,b.lsq,n])⟩))
  · exact .inr (.inr (.inr ⟨h,k,left m,plane _ _ _ _ (by rw [a.rsq,b.rsq,n])⟩))

/-- Whole ideal pulse, including the tail-only and deleted-row cases. -/
theorem transfer (hp : p < q) (path : ℕ → Pair (Fin N)) (T : ℕ)
    (i j : ℕ → Fin N) (steps : ∀ k < T, Step q (i k) (j k) (path k) (path (k+1)))
    (start : energy (L p (center (path 0))) = 1) (e : ℝ) (he : 0 ≤ e)
    (witness : (∃ k, 2*e ≤ |(path T).a k - (path T).b k|) ∨
      (∃ k, q < k ∧ e^2 ≤ center (path T) k ^ 2)) :
    ∃ (f : ℕ → Frame (Fin N)) (A : ∀ k, Lift (f k)),
      (A 0).l = 1 ∧ (A 0).r = 0 ∧ (∀ k, (f 0).x k = 0) ∧
      (∀ k, (f k).x = M p q (center (path k))) ∧ (∀ k, Valid (f k)) ∧
      (∀ k < T, Ideal p q (i k) (j k) (A k) (A (k+1))) ∧ e ≤ (A T).r := by
  let f := fun k => project (strip p q hp) (path k)
  have H (k) : Valid (f k) := valid _ _
  let A := fun k => lift (f k) (H k)
  have one : (f 0).l = 1 := start
  have zero : energy (f 0).x = 0 := by
    linarith [(H 0).2.2,(H 0).2.1,nonneg (f 0).x]
  refine ⟨f,A,?_,?_,?_,fun _ => rfl,H,?_,?_⟩
  · nlinarith [(A 0).lsq,(A 0).left]
  · nlinarith [(A 0).rsq,(H 0).2.2]
  · intro k
    nlinarith [coordinate (f 0).x k]
  · exact fun k hk => ideal _ _ ((steps k hk).exact hp)
  · have hend : e^2 ≤ (f T).r := by
      rcases witness with ⟨k,hk⟩ | ⟨k,hk,h⟩
      · exact collected (strip p q hp).toWindow (path T) k he hk
      · exact h.trans (tail hp k hk)
    nlinarith [(A T).rsq, (A T).right]

/-- B equal blocks of b cuts. L is an integer per-hit overhead bound.
A uniform C accounts for compilation, amplification and linear costs. -/
theorem halfTime (B b m T C d hits interior L : ℕ)
    (capacity : 12*C ≤ B) (blocks : B*b ≤ T) (size : 6 ≤ b)
    (cover : m ≤ 2*B*b) (cheapBlock : B*interior ≤ T)
    (distance : 2*d ≤ b) (light : B*((b-d)*hits) ≤ 2*T)
    (large : 40*C*L ≤ m) (positive : 0 < m) :
    2*(C*(interior + (hits+1)*L + (b+6))) ≤ T := by
  have count : m*hits ≤ 8*T := by
    have a := Nat.mul_le_mul_right hits cover
    have t : b ≤ 2*(b-d) := by omega
    have f := Nat.mul_le_mul_right hits (Nat.mul_le_mul_left B t)
    nlinarith only [a,f,light]
  have h₁ : 12*C*interior ≤ T :=
    le_trans (Nat.mul_le_mul_right _ capacity) cheapBlock
  have h₂ : 12*C*b ≤ T :=
    le_trans (Nat.mul_le_mul_right _ capacity) blocks
  have h₃ : 4*C*((hits+1)*L) ≤ T := by
    apply le_of_mul_le_mul_left _ positive
    apply le_of_mul_le_mul_left _ (by decide : 0 < (10 : ℕ))
    have a := Nat.mul_le_mul_right (m*(hits+1)) large
    have f := Nat.mul_le_mul_left m count
    have g : m ≤ 2*T := by nlinarith only [cover,blocks]
    have j := Nat.mul_le_mul_left m g
    nlinarith only [a,f,j]
  have h₄ := Nat.mul_le_mul_left C size
  nlinarith only [h₁,h₂,h₃,h₄]

/-- The same block works at every distance up to half its width.
Bounds refer to the total number of hits in the whole block, so strict
interior hits need no separate estimate. -/
theorem simultaneous {α : Type} [Fintype α] [Nonempty α]
    (hit : α → ℕ → ℕ) (b m T C L : ℕ)
    (budget : (∑ i, ∑ j ∈ Finset.range b, hit i j) ≤ T)
    (capacity : 12*C ≤ Fintype.card α) (blocks : Fintype.card α*b ≤ T)
    (size : 6 ≤ b) (cover : m ≤ 2*Fintype.card α*b)
    (large : 40*C*L ≤ m) (positive : 0 < m) :
    ∃ i, ∀ d, 2*d ≤ b → ∃ j, j+d < b ∧
      2*(C*((∑ k ∈ Finset.range b, hit i k) +
        (hit i j + hit i (j+d) + 1)*L + (b+6))) ≤ T := by
  obtain ⟨i,cheapBlock,h⟩ := windowSelection hit b T budget
  refine ⟨i,?_⟩
  intro d hd
  obtain ⟨j,hj,light⟩ := h d (by omega)
  exact ⟨j,hj,halfTime _ _ _ _ _ _ _ _ _ capacity blocks size cover
    cheapBlock hd light large positive⟩

end
end Transport.Pulse
end

/- Boost -/
section
namespace PulseGain
open Real Filter Topology
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def pair (p y x : E) :=
  let z := x - (2 * inner ℝ y x) • y
  (2 * inner ℝ p z) • p - z

def point (u y : E) (θ : ℝ) := cos θ • u + sin θ • y

theorem rotate (u y : E) (h : inner ℝ u y = 0) (a : ‖u‖ = 1) (b : ‖y‖ = 1)
    (θ t : ℝ) :
    pair (point u y θ) y (point u y t) = point u y (t+2*θ) := by
  have k : inner ℝ y u = 0 := (real_inner_comm _ _).trans h
  have z : point u y t - (2 * inner ℝ y (point u y t)) • y =
      cos t • u - sin t • y := by
    simp only [point,inner_add_right,real_inner_smul_right,k,real_inner_self_eq_norm_sq,b]
    module
  unfold pair
  rw [z]
  simp only [point,inner_add_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right,
    real_inner_self_eq_norm_sq,k,h,a,b,cos_add,sin_add,cos_two_mul,sin_two_mul]
  have v : sin θ ^ 2 = 1 - cos θ ^ 2 := by linarith [sin_sq_add_cos_sq θ]
  match_scalars
  · ring
  · linear_combination (-2*sin t)*v

theorem amplify (u y : E) (h : inner ℝ u y = 0) (a : ‖u‖ = 1) (b : ‖y‖ = 1)
    (θ : ℝ) (r : ℕ) (ang : (4*r+2:ℝ)*θ = π) :
    (pair (point u y θ) y)^[r] (point u y θ) = y := by
  have atK (k : ℕ) : (pair (point u y θ) y)^[k] (point u y θ) =
      point u y ((2*k+1:ℝ)*θ) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply',ih,rotate u y h a b]
      congr 1
      push_cast
      ring
  rw [atK,show (2*r+1:ℝ)*θ = π/2 by linarith]
  simp [point]

theorem tune (a : ℝ) (ha : 0 < a) :
    ∃ r : ℕ, 1 ≤ r ∧ ∃ θ : ℝ, (4*r+2:ℝ)*θ = π ∧ 0 < θ ∧ θ < π/2 ∧ 0 < sin θ ∧ sin θ ≤ a := by
  obtain ⟨δ,d,h⟩ := Metric.continuousAt_iff.mp (continuous_sin.continuousAt (x:=0)) a ha
  obtain ⟨r,k⟩ := exists_nat_gt (max 1 (π/δ))
  have rr : (1:ℝ) < r := (le_max_left _ _).trans_lt k
  have rd : π < (r:ℝ)*δ := (div_lt_iff₀ d).mp ((le_max_right _ _).trans_lt k)
  have pos : 0 < (4*r+2:ℝ) := by positivity
  let θ := π/(4*r+2:ℝ)
  have t : 0 < θ := div_pos pi_pos pos
  have small : θ < π/2 := (div_lt_iff₀ pos).mpr (by nlinarith [pi_pos])
  have near : θ < δ := (div_lt_iff₀ pos).mpr (by nlinarith)
  have s := h (show dist θ 0 < δ by simpa [Real.dist_eq,abs_of_pos t] using near)
  rw [Real.dist_eq,sin_zero,sub_zero] at s
  exact ⟨r,by exact_mod_cast rr.le,θ,mul_div_cancel₀ _ pos.ne',t,small,
    sin_pos_of_pos_of_lt_pi t (by linarith), (le_abs_self _).trans s.le⟩

def walk (U V : E → E) (x : E) := (3:ℝ)⁻¹ • (x+U x+V x)

theorem variance (x y z : E) :
    ‖x+y+z‖^2 + ‖x-y‖^2 + ‖x-z‖^2 + ‖y-z‖^2 =
    3 * (‖x‖^2 + ‖y‖^2 + ‖z‖^2) := by
  simp only [norm_add_sq_real,norm_sub_sq_real,inner_add_left]
  ring

theorem positivePower (U V : E → E) (presU : ∀ x, ‖U x‖ = ‖x‖) (presV : ∀ x, ‖V x‖ = ‖x‖)
    (g : ℝ) (_g0 : 0 < g) (g1 : g ≤ 9)
    (gap : ∀ x, g * ‖x‖^2 ≤ ‖x-U x‖^2 + ‖x-V x‖^2)
    (x : E) (k : ℕ) : ‖(walk U V)^[k] x‖^2 ≤ (1-g/9)^k * ‖x‖^2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    let y := (walk U V)^[k] x
    have h := variance y (U y) (V y)
    rw [presU,presV] at h
    rw [Function.iterate_succ_apply',pow_succ' (1-g/9) k,mul_assoc]
    apply le_trans _ (mul_le_mul_of_nonneg_left ih (by linarith))
    change ‖walk U V y‖^2 ≤ (1-g/9)*‖y‖^2
    rw [walk,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<3⁻¹)]
    linarith only [h,gap y,sq_nonneg ‖U y-V y‖]

theorem positiveMixing (U V : E → E) (presU : ∀ x, ‖U x‖ = ‖x‖)
    (presV : ∀ x, ‖V x‖ = ‖x‖) (g : ℝ) (g0 : 0 < g) (g1 : g ≤ 9)
    (gap : ∀ x, g * ‖x‖^2 ≤ ‖x-U x‖^2 + ‖x-V x‖^2) (x : E) :
    Tendsto (fun k => ‖(walk U V)^[k] x‖^2) atTop (𝓝 0) := by
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith : 0 ≤ 1-g/9)
    (by linarith)).mul_const (‖x‖^2)
  rw [zero_mul] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun k => sq_nonneg _) (positivePower U V presU presV g g0 g1 gap x)
end
end PulseGain
end

/- Cutoff -/
section
namespace Rotation
open Module LinearMap
variable {V I L : Type} [AddCommGroup V] [Module ℝ V]

def run (T : L → End ℝ V) (x : V) : List L → V
  | [] => x
  | l :: w => T l (run T x w)

noncomputable def reach (T : L → End ℝ V) (p : I → V) (k : ℕ) :=
  Submodule.span ℝ {x | ∃ i w, w.length ≤ k ∧ run T (p i) w = x}

theorem start (T : L → End ℝ V) (p : I → V) (k : ℕ) (i : I) :
    p i ∈ reach T p k := Submodule.subset_span ⟨i,[],Nat.zero_le _,rfl⟩

theorem reachStep (T : L → End ℝ V) (p : I → V) (k : ℕ) (l : L) :
    reach T p k ≤ (reach T p (k+1)).comap (T l) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i,w,h,rfl⟩
  exact Submodule.subset_span ⟨i,l::w,Nat.succ_le_succ h,rfl⟩

theorem stable (T : L → End ℝ V) (p : I → V) (k : ℕ)
    (h : reach T p (k+1) ≤ reach T p k) (i : I) (w : List L) :
    run T (p i) w ∈ reach T p k := by
  induction w with
  | nil => exact start T p k i
  | cons l w ih => exact h (reachStep T p k l ih)

variable [FiniteDimensional ℝ V]

theorem finiteTest (T : L → End ℝ V) (p : I → V) (B : V →ₗ[ℝ] ℝ) (N : ℕ)
    (bound : finrank ℝ V ≤ finrank ℝ (reach T p 0) + N)
    (test : ∀ i w, List.length w ≤ N → B (run T (p i) w) = 0) :
    ∀ i w, B (run T (p i) w) = 0 := by
  have stop : ∃ t ≤ N, reach T p (t+1) ≤ reach T p t := by
    by_contra! h
    have grow (k : ℕ) (hk : k ≤ N+1) : finrank ℝ (reach T p 0) + k ≤ finrank ℝ (reach T p k) := by
      induction k with
      | zero => simp
      | succ k ih =>
        have m : reach T p k ≤ reach T p (k+1) := by
          apply Submodule.span_mono
          rintro _ ⟨i,w,hw,rfl⟩
          exact ⟨i,w,hw.trans k.le_succ,rfl⟩
        have u := Submodule.finrank_lt_finrank_of_lt (lt_of_le_not_ge m (h k (by omega)))
        exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih (by omega)) u)
    have z := (grow _ le_rfl).trans (Submodule.finrank_le _)
    omega
  obtain ⟨k,hk,h⟩ := stop
  have z : reach T p k ≤ ker B := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,w,hw,rfl⟩
    exact mem_ker.mpr (test i w (hw.trans hk))
  exact fun i w => mem_ker.mp (z (stable T p k h i w))

theorem oneExtra {X : Type} [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X]
    (f : V →ₗ[ℝ] X) (full : LinearMap.range f = ⊤)
    (x : V) (ne : x ≠ 0) (z : f x = 0) :
    finrank ℝ X + 1 ≤ finrank ℝ V := by
  have kn : ker f ≠ ⊥ := by
    intro e
    have m := mem_ker.mpr z
    rw [e] at m
    exact ne m
  have h : Nontrivial (ker f) := Submodule.nontrivial_iff_ne_bot.mpr kn
  have a : 0 < finrank ℝ (ker f) := Module.finrank_pos
  have b := f.finrank_range_add_finrank_ker
  rw [full, finrank_top] at b
  omega

set_option maxHeartbeats 800000 in
/-- The exact D²-1 cutoff uses just the trace of the loads and a real
linear realization. No reversibility, positivity, density or hiding needed. -/
theorem gainCutoff {n D : ℕ} (hn : 0 < n) (dim : finrank ℝ V ≤ D^2)
    (T : L → End ℝ V) (R : L → End ℝ (Fin n → ℝ))
    (ρ : Fin n → Bool → V) (tr B : V →ₗ[ℝ] ℝ)
    (norm : ∀ i s, tr (ρ i s) = 1)
    (out : (Fin n → ℝ) →ₗ[ℝ] ℝ)
    (test : ∀ i s w, List.length w ≤ D^2-1 →
      B (run T (ρ i s) w) = out (run R (if s then Pi.basisFun ℝ (Fin n) i else -Pi.basisFun ℝ (Fin n) i) w)) :
    ∀ i s w, B (run T (ρ i s) w) =
      out (run R (if s then Pi.basisFun ℝ (Fin n) i else -Pi.basisFun ℝ (Fin n) i) w) := by
  let X := Fin n → ℝ
  let A := fun l => (T l).prodMap (R l)
  let p := fun q : Fin n × Bool => (ρ q.1 q.2, if q.2 then Pi.basisFun ℝ (Fin n) q.1 else -Pi.basisFun ℝ (Fin n) q.1)
  let S := reach A p 0
  let f : S →ₗ[ℝ] X := (LinearMap.snd ℝ V X).domRestrict S
  have full : LinearMap.range f = ⊤ := by
    apply top_unique
    rw [← (Pi.basisFun ℝ (Fin n)).span_eq]
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact ⟨⟨p (i,true),start A p 0 _⟩,rfl⟩
  let i : Fin n := ⟨0,hn⟩
  let a : S := ⟨p (i,true),start A p 0 _⟩
  let b : S := ⟨p (i,false),start A p 0 _⟩
  have nz : a+b ≠ 0 := by
    intro e
    have z := congrArg (fun u : S => tr u.val.1) e
    change tr (ρ i true + ρ i false) = tr 0 at z
    rw [map_add,norm,norm,map_zero] at z
    norm_num at z
  have size := oneExtra f full (a+b) nz (by
    rw [map_add]
    exact add_neg_cancel (Pi.basisFun ℝ (Fin n) i))
  have bound : finrank ℝ (V × X) ≤ finrank ℝ S + (D^2-1) := by
    rw [finrank_prod]
    omega
  let C := B.comp (LinearMap.fst ℝ V X) - out.comp (LinearMap.snd ℝ V X)
  have pair (q : Fin n × Bool) (w : List L) :
      run A (p q) w = (run T (ρ q.1 q.2) w, run R (p q).2 w) := by
    induction w with
    | nil => rfl
    | cons l w ih => rw [run,ih]; rfl
  have z := finiteTest A p C (D^2-1) bound (by
    intro q w h
    rw [pair]
    exact sub_eq_zero.mpr (test q.1 q.2 w h))
  intro j s w
  have t := z (j,s) w
  rw [pair] at t
  exact sub_eq_zero.mp t
end Rotation
end

/- Labels -/
section
namespace Rotation
variable {n : ℕ}
abbrev Label (n : ℕ) := Fin (n+1) → Bool

def twist (i : Fin n) (b : Bool) (x : Label n) : Label n := fun j =>
  if j = i.castSucc then x i.succ ^^ b
  else if j = i.succ then x i.castSucc ^^ b else x j

def gauge (b : Fin n → Bool) : ℕ → Bool
  | 0 => false
  | k+1 => if h : k < n then gauge b k ^^ b ⟨k,h⟩ else false

def relabel (b : Fin n → Bool) (x : Label n) : Label n := fun j => x j ^^ gauge b j.val

theorem invol (b : Fin n → Bool) (x : Label n) : relabel b (relabel b x) = x := by
  funext j
  simp [relabel]

theorem untwist (b : Fin n → Bool) (i : Fin n) (x : Label n) :
    twist i (b i) (relabel b x) = relabel b (x ∘ Equiv.swap i.castSucc i.succ) := by
  funext j
  have ne : i.succ ≠ i.castSucc := by intro h; have := congrArg Fin.val h; simp at this
  have step : gauge b i.succ.val = (gauge b i.castSucc.val ^^ b i) := by
    rw [Fin.val_succ, gauge, dite_eq_left i.isLt]
    rfl
  by_cases h : j = i.castSucc
  · subst j
    simp only [twist,relabel,ite_true,Function.comp_apply,Equiv.swap_apply_left,step]
    cases x i.succ <;> cases gauge b i.castSucc.val <;> cases b i <;> rfl
  by_cases k : j = i.succ
  · subst j
    simp only [twist, relabel, ne, ite_false, ite_true, Function.comp_apply, Equiv.swap_apply_right,step,Bool.xor_assoc]
  simp [twist,relabel,h,k,Equiv.swap_apply_of_ne_of_ne h k]

/-- A single change of origin removes all adjacent-pair sign defects.
It works for the whole family, not separately for each input. -/
theorem allPermutations (S : Set (Label n)) (b : Fin n → Bool)
    (closed : ∀ i x, x ∈ S → twist i (b i) x ∈ S)
    (π : Equiv.Perm (Fin (n+1))) :
    ∀ x, relabel b x ∈ S → relabel b (x ∘ π) ∈ S := by
  have hp : π ∈ Submonoid.closure (Set.range fun i : Fin n =>
      Equiv.swap i.castSucc i.succ) := by
    rw [Equiv.Perm.mclosure_swap_castSucc_succ]
    trivial
  induction hp using Submonoid.closure_induction with
  | mem f hf =>
    obtain ⟨i,rfl⟩ := hf
    intro x h
    rw [← untwist]
    exact closed _ _ h
  | one => exact fun _ h => h
  | mul f g _ _ hf hg => exact fun x h => hg _ (hf x h)

theorem togglePreserved (b : Fin n → Bool) (i : Fin (n+1)) (x : Label n) :
    relabel b (fun j => if j=i then !(x j) else x j) =
    fun j => if j=i then !(relabel b x j) else relabel b x j := by
  funext j
  by_cases h : j=i
  · subst j
    simp [relabel]
  simp [relabel,h]
end Rotation
end

/- Pulse -/
section
namespace Pulse
abbrev Row := List ℤ

def Birth (x y : ℤ) : Prop := 0 < x ∧ x < 5 ∧ y = (3*x)%5
def Death (x y : ℤ) : Prop := 0 < x ∧ x < 5 ∧ y = (2*x)%5

inductive Ins (r : ℤ → ℤ → Prop) : Row → Row → Prop
  | front {x y s} (h : r x y) : Ins r s (x::y::s)
  | skip {s t} (a : ℤ) (h : Ins r s t) : Ins r (a::s) (a::t)

theorem overlap {s t u : Row} (h : Ins Birth s t) (k : Ins Death u t) :
    s = u ∨ ∃ v, Ins Death v s ∧ Ins Birth v u := by
  induction h generalizing u with
  | @front x y s b =>
    cases k with
    | front d => unfold Birth at b; unfold Death at d; omega
    | skip _ d =>
      cases d with
      | front r =>
        unfold Birth at b
        unfold Death at r
        left
        congr 1
        omega
      | skip _ r => exact .inr ⟨_, r, .front b⟩
  | @skip s t a b ih =>
    cases k with
    | front d =>
      cases b with
      | front r =>
        unfold Birth at r
        unfold Death at d
        left
        congr 1
        omega
      | skip _ r => exact .inr ⟨_, .front d, r⟩
    | skip _ d =>
      rcases ih d with h | ⟨v, hv, hv'⟩
      · exact .inl (congrArg (List.cons a) h)
      · exact .inr ⟨a::v, .skip _ hv, .skip _ hv'⟩

theorem reduceEmpty {t : Row} (p : Ins Birth [] t) (k : Ins Death [] t) : False := by
  cases p with
  | front hb =>
    cases k with
    | front hd => unfold Birth at hb; unfold Death at hd; omega

inductive Built : Row → Prop
  | base : Built []
  | add {s t} (b : Built s) (h : Ins Birth s t) : Built t

theorem reduce {t u : Row} (h : Built t) (k : Ins Death u t) : Built u ∧ u ≠ [] := by
  induction h generalizing u with
  | base => cases k
  | add b p ih =>
    rcases overlap p k with rfl | ⟨v, dv, bv⟩
    · refine ⟨b, ?_⟩
      rintro rfl
      exact reduceEmpty p k
    · refine ⟨.add (ih dv).1 bv, ?_⟩
      cases bv <;> simp

def residue (x : ℤ) : Row := if x%5 = 0 then [] else [x%5]
def traceRow (s : Row) : Row := s.flatMap residue

inductive Gate : Row → Row → Prop
  | front {a b x y : ℤ} (s : Row)
      (h : 5*x = 3*a - 4*b) (k : 5*y = 4*a + 3*b) :
      Gate (a::b::s) (x::y::s)
  | skip {s t} (z : ℤ) (h : Gate s t) : Gate (z::s) (z::t)


theorem consTrace (z : ℤ) (l : Row) :
    traceRow (z::l) = residue z ++ traceRow l := by simp [traceRow]

theorem gateTrace {s t : Row} (g : Gate s t) :
    ∃ v, (traceRow s = v ∨ Ins Death v (traceRow s)) ∧
      (traceRow t = v ∨ Ins Birth v (traceRow t)) := by
  induction g with
  | @front a b x y s h k =>
    have f : 5*a = 3*x + 4*y := by omega
    refine ⟨traceRow s, ?_, ?_⟩
    · by_cases ha : a%5 = 0
      · have hb : b%5 = 0 := by omega
        left
        simp [traceRow, residue, ha, hb]
      · have hb : b%5 ≠ 0 := by omega
        right
        simp [traceRow, residue, ha, hb]
        apply Ins.front
        unfold Death
        omega
    · by_cases hx : x%5 = 0
      · have hy : y%5 = 0 := by omega
        left
        simp [traceRow, residue, hx, hy]
      · have hy : y%5 ≠ 0 := by omega
        right
        simp [traceRow, residue, hx, hy]
        apply Ins.front
        unfold Birth
        omega
  | skip z _ ih =>
    obtain ⟨v, h, k⟩ := ih
    refine ⟨residue z ++ v, ?_, ?_⟩
    · rw [consTrace]
      rcases h with h | h
      · left; rw [h]
      · right; unfold residue; split
        · exact h
        · exact Ins.skip _ h
    · rw [consTrace]
      rcases k with k | k
      · left; rw [k]
      · right; unfold residue; split
        · exact k
        · exact Ins.skip _ k

theorem propagation {s t : Row} (g : Gate s t) (b : Built (traceRow s)) :
    Built (traceRow t) ∧ (traceRow t = [] → traceRow s = []) := by
  obtain ⟨v, hs, ht⟩ := gateTrace g
  have aux : Built v ∧ (v = [] → traceRow s = []) := by
    rcases hs with h | h
    · subst v; exact ⟨b, id⟩
    · exact ⟨(reduce b h).1, fun he => False.elim ((reduce b h).2 he)⟩
  rcases ht with h | h
  · rw [h]; exact aux
  · refine ⟨.add aux.1 h, ?_⟩
    intro bad
    rw [bad] at h
    cases h

theorem endpointPrinciple (p : ℕ → Row) (T : ℕ)
    (steps : ∀ i < T, Gate (p i) (p (i+1)))
    (a : traceRow (p 0) = []) (b : traceRow (p T) = []) :
    ∀ i ≤ T, traceRow (p i) = [] := by
  have h : ∀ i ≤ T, Built (traceRow (p i)) := by
    intro i
    induction i with
    | zero => intro _; rw [a]; exact .base
    | succ j ih =>
      intro hj
      exact (propagation (steps j hj) (ih (by omega))).1
  induction T with
  | zero =>
    intro i hi
    rw [show i = 0 by omega, a]
  | succ j ih =>
    have prev := (propagation (steps j (by omega)) (h j (by omega))).2 b
    intro i hi
    by_cases heq : i = j+1
    · rw [heq]; exact b
    exact ih (fun t ht => steps t (by omega)) prev
      (fun t ht => h t (by omega)) i (by omega)


theorem traceIff (s : Row) : traceRow s = [] ↔ ∀ x ∈ s, x % 5 = 0 := by
  induction s with
  | nil => simp [traceRow]
  | cons a s ih =>
    rw [consTrace]
    by_cases h : a%5 = 0 <;> simp [residue, h, ih] <;> grind

def shrink (s : Row) : Row := s.map (fun x => x / 5)

theorem divideGate {s t : Row} (g : Gate s t)
    (a : traceRow s = []) (b : traceRow t = []) :
    Gate (shrink s) (shrink t) := by
  induction g with
  | front s h k =>
    rw [traceIff] at a b
    simp only [List.forall_mem_cons] at a b
    simp only [shrink, List.map_cons]
    apply Gate.front <;> omega
  | skip z _ ih =>
    rw [consTrace, List.append_eq_nil_iff] at a b
    exact Gate.skip _ (ih a.2 b.2)

def Level (h : ℕ) (s : Row) : Prop := ∀ x ∈ s, (5:ℤ)^h ∣ x

theorem levelStep (h : ℕ) (s : Row) :
    Level (h+1) s ↔ traceRow s = [] ∧ Level h (shrink s) := by
  rw [traceIff]
  constructor
  · intro hs
    have aux : ∀ x ∈ s, x % 5 = 0 ∧ (5:ℤ)^h ∣ x/5 := by
      intro x hx
      obtain ⟨y, hy⟩ := hs x hx
      rw [pow_succ, mul_comm _ (5:ℤ), mul_assoc] at hy
      exact ⟨by omega, y, by omega⟩
    refine ⟨fun x hx => (aux x hx).1, ?_⟩
    intro z hz
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hz
    exact (aux x hx).2
  · rintro ⟨a, b⟩ x hx
    have h5 := a x hx
    obtain ⟨y, hy⟩ := b (x/5) (List.mem_map.mpr ⟨x,hx,rfl⟩)
    refine ⟨y, ?_⟩
    rw [pow_succ, mul_comm _ (5:ℤ), mul_assoc]
    omega

theorem maximumPrinciple (h : ℕ) (p : ℕ → Row) (T : ℕ)
    (steps : ∀ i < T, Gate (p i) (p (i+1)))
    (a : Level h (p 0)) (b : Level h (p T)) :
    ∀ i ≤ T, Level h (p i) := by
  induction h generalizing p with
  | zero =>
    intro _ _ x _
    simp
  | succ h ih =>
    rw [levelStep] at a b
    have tr := endpointPrinciple p T steps a.1 b.1
    have next : ∀ j < T, Gate (shrink (p j)) (shrink (p (j+1))) :=
      fun j hj => divideGate (steps j hj) (tr j (by omega)) (tr _ hj)
    intro i hi
    exact (levelStep _ _).mpr ⟨tr i hi, ih (fun j => shrink (p j)) next a.2 b.2 i hi⟩


/-- An effective first hit on (unit, zero) or (zero, unit) makes a
    signed basis return impossible. Units are scaled by the common
    denominator 5^(h+1) before applying the integer gate relation. -/
theorem noReturn (h : ℕ) (p : ℕ → Row) (T i : ℕ)
    (steps : ∀ j < T, Gate (p j) (p (j+1)))
    (a : Level (h+1) (p 0)) (hi : i ≤ T)
    (hit : ∃ x ∈ p i, ∃ c : ℤ, x = 5^h * c ∧ c % 5 ≠ 0) :
    ¬Level (h+1) (p T) := by
  intro b
  obtain ⟨x, hx, c, hc, hn⟩ := hit
  obtain ⟨y, hy⟩ := maximumPrinciple (h+1) p T steps a b i hi x hx
  rw [hc, pow_succ, mul_assoc] at hy
  have h5 : (5:ℤ)^h ≠ 0 := pow_ne_zero _ (by decide)
  have heq := mul_left_cancel₀ h5 hy
  omega

end Pulse
end

/- Saturation -/
section
namespace Rotation
open Finset Module
variable {V W J : Type} [NormedAddCommGroup V] [NormedAddCommGroup W]
    [InnerProductSpace ℂ V] [InnerProductSpace ℂ W] [Fintype J]

theorem branchEquality (K : J → V →ₗ[ℂ] W) (tp : ∀ x, ∑ j, ‖K j x‖^2 = ‖x‖^2)
    (B : End ℂ W) (C : End ℂ V) (contract : ∀ y, ‖B y‖ ≤ ‖y‖)
    (iso : ∀ x, ‖C x‖ = ‖x‖)
    (pull : ∀ x z, ∑ j, (inner ℂ (B (K j x)) (K j z)).re = (inner ℂ (C x) z).re)
    (j : J) (x : V) : B (K j x) = K j (C x) := by
  have low := single_le_sum (f:=fun k => ‖B (K k x) - K k (C x)‖^2)
    (fun _ _ => sq_nonneg _) (mem_univ j)
  have up : ∑ k, ‖B (K k x)‖^2 ≤ ‖x‖^2 :=
    (sum_le_sum fun k _ => pow_le_pow_left₀ (norm_nonneg _) (contract (K k x)) 2).trans
      (tp x).le
  simp only [norm_sub_sq (𝕜:=ℂ),sum_add_distrib,sum_sub_distrib,← mul_sum,tp,iso] at low
  have p := pull x (C x)
  rw [inner_self_eq_norm_sq_to_K,iso] at p
  change _ = ((‖x‖ : ℂ)^2).re at p
  rw [← Complex.ofReal_pow,Complex.ofReal_re] at p
  change ∑ k, RCLike.re (inner ℂ (B (K k x)) (K k (C x))) = ‖x‖^2 at p
  rw [p] at low
  have eq : ‖B (K j x) - K j (C x)‖^2 ≤ 0 := by
    rw [norm_sub_sq (𝕜:=ℂ)]
    linarith
  exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith))

variable [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] [Nontrivial V]
theorem evenDeadline {L : Type} [Fintype L] (r : ℕ)
    (K : J → V →ₗ[ℂ] W) (tp : ∀ x, ∑ j, ‖K j x‖^2 = ‖x‖^2)
    (P : W →ₗ[ℂ] V) (onto : Function.Surjective P)
    (B : L → End ℂ W) (C : L → End ℂ V)
    (contract : ∀ l y, ‖B l y‖ ≤ ‖y‖) (iso : ∀ l x, ‖C l x‖ = ‖x‖)
    (pull : ∀ l x z, ∑ j, (inner ℂ (B l (K j x)) (K j z)).re = (inner ℂ (C l x) z).re)
    (A : ℕ → End ℂ V) (h : Anti A (2*r))
    (X Y : End ℂ V) (xx : ∀ x, X (X x) = x) (yy : ∀ x, Y (Y x) = x)
    (c : ℕ → L → ℂ)
    (old : ∀ i, i < 2*r → ∀ x, ∑ l, c i l • C l x = A i x)
    (back : ∀ i, i < 2*r → ∀ y, ∑ l, c i l • P (B l y) = A i (P y))
    (last : ∀ x, ∑ l, c (2*r) l • C l x = (3/5:ℂ) • X x - (4/5:ℂ) • Y x)
    (finalRow : ∀ y, ∑ l, c (2*r) l • P (B l y) = X (P y)) :
    2^(r+1) ≤ finrank ℂ W := by
  obtain ⟨j,ne⟩ : ∃ j, K j ≠ 0 := by
    by_contra! e
    obtain ⟨v,hv⟩ := exists_ne (0:V)
    have t := tp v
    simp [e] at t
    exact (pow_ne_zero 2 (norm_ne_zero_iff.mpr hv)) t.symm
  let F := fun i => ∑ l, c i l • B l
  have branch := fun l => branchEquality K tp (B l) (C l) (contract l) (iso l) (pull l) j
  refine evenEdge r A F (K j) P onto ne h ?_ ?_ X Y xx yy ?_
  · intro i hi x
    simp only [F,LinearMap.sum_apply,LinearMap.smul_apply,branch,← old i hi x,map_sum,map_smul]
  · intro i hi y
    simp only [F,LinearMap.sum_apply,LinearMap.smul_apply,map_sum,map_smul,back i hi]
  · intro x
    rw [← finalRow,← last x]
    simp only [branch,map_sum,map_smul]
end Rotation
end
