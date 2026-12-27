module
public import Mathlib.Algebra.FreeMonoid.Basic
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Operator.Mul
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Basic.ENNReal.BigOperators
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Charpoly
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.MeasureTheory.Integral.Lebesgue.Sub
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NoncommRing
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# What memory reveals about a rotating bit

A finite quantum device reads a signed axis and answers a single binary test
after a word of rotations. The all-word model uses Heisenberg pullbacks and
unit trace preparations. The two information costs use natural logarithms.
For a deadline the signed pairs must have a common average, and the budget
counts all persistent levels. Only positive adjacent 3-4-5 gates are available.
The nine targets below separate the two directions of the first theorem,
the limiting and threshold cases, and exact and approximate deadlines.
-/
@[expose] public section
noncomputable section
open Matrix Finset Real Filter Topology
open scoped MatrixOrder ComplexOrder Matrix.Norms.Operator RealInnerProductSpace

namespace PlatypusUnitaryTesting
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
/-- Real spectral coefficients in the column basis U. -/
def expansion (U : Matrix ι ι ℂ) (e : ι → ℝ) : Matrix ι ι ℂ :=
  fun i j => ∑ k, (e k : ℂ) * U i k * star (U j k)


end PlatypusUnitaryTesting

namespace PlatypusInertiaResolvent
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
/-- Square complex matrices on the finite memory index. -/
abbrev CMat (ι : Type*) := Matrix ι ι ℂ


end PlatypusInertiaResolvent

namespace PlatypusMatrixLogWeights
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
open PlatypusUnitaryTesting
/-- Apply a real function to the eigenvalues of a Hermitian matrix. -/
noncomputable def spectralMatrix {C : Matrix ι ι ℂ} (hC : C.IsHermitian) (f : ℝ → ℝ) :
    Matrix ι ι ℂ :=
  expansion hC.eigenvectorUnitary (fun i => f (hC.eigenvalues i))


end PlatypusMatrixLogWeights

namespace PlatypusFrenkelEntropy
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
open PlatypusInertiaResolvent PlatypusMatrixLogWeights
/-- Trace of A times the log difference, using the real logarithm at zero. The ensemble average dominates each weighted component. -/
noncomputable def entropyDifference (A B : CMat ι) (hA : A.IsHermitian) (hB : B.IsHermitian) :=
  (A * spectralMatrix hA Real.log).trace.re - (A * spectralMatrix hB Real.log).trace.re


end PlatypusFrenkelEntropy

namespace RotationMemory
variable {n : ℕ} {α β L Y J : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [Fintype Y] [Fintype J]
/-- Push a finite mass function through a map by summing over fibers. -/
noncomputable def groupMass {R : Type} [AddCommMonoid R] (f : α → β) (p : α → R) (b : β) :=
  ∑ a, if f a = b then p a else 0

/-- Contribution to relative entropy in nats. The applications have no positive mass over a zero denominator. -/
noncomputable def klTerm (p q : ℝ) := p * (log p - log q)

/-- An address and a subset returned by the measurement. -/
abbrev Joint (n : ℕ) := Fin n × Finset (Fin n)

/-- Number of other addresses on the list, together with the membership bit. -/
abbrev Cell (n : ℕ) := Fin n × Bool

/-- Forget every feature of the joint observation except the cell. -/
def tag (a : Joint n) : Cell n :=
  (⟨(a.2.erase a.1).card,by
    have u : a.2.erase a.1 ⊂ (univ : Finset (Fin n)) :=
      ⟨subset_univ _,fun h => notMem_erase _ _ (h (mem_univ a.1))⟩
    simpa using card_lt_card u⟩,decide (a.1 ∈ a.2))

/-- Toggle the true address in the measured subset. -/
def togglePair (a : Joint n) : Joint n :=
  (a.1,if a.1 ∈ a.2 then a.2.erase a.1 else insert a.1 a.2)

/-- Total number of addresses returned. -/
def level (c : Cell n) := c.1.val + if c.2 then 1 else 0

/-- Product of the uniform prior and the list marginal. -/
def productMass (p : Joint n → ℝ) (a : Joint n) := (∑ i, p (i,a.2))/(n:ℝ)

/-- Probability that the output has a specified cardinality. -/
def levelMass (w : Cell n → ℝ) (j : ℕ) := ∑ c, if level c = j then w c else 0

/-- Mutual information of address and list, in nats. -/
def fineInfo (p : Joint n → ℝ) := ∑ a, klTerm (p a) (productMass p a)

/-- Square-root affinity with the toggle for one address, weighted by its prior. -/
def axisGain (p : Joint n → ℝ) (i : Fin n) :=
  ∑ S, √(p (i,S))*√(p (togglePair (i,S)))

/-- Nonnegative joint laws with uniform prior, enough affinity at each address and admissible pooled budget. -/
def Fine (ok : (Cell n → ℝ) → Prop) (v : ℝ) (p : Joint n → ℝ) : Prop :=
  (∀ a, 0 ≤ p a) ∧ (∀ i : Fin n, (∑ S, p (i,S)) = 1/(n:ℝ)) ∧
  (∀ i, v/n ≤ axisGain p i) ∧ ok (groupMass tag p)

/-- Smaller solution of twice the geometric mean of b and 1-b equal to v. -/
def bias (v : ℝ) := (1 - √(1-v^2))/2

/-- Relative entropy contribution of a level, split by membership. -/
def rowCost (x y r : ℝ) := klTerm x ((x+y)*r) + klTerm y ((x+y)*(1-r))

/-- Binary relative entropy from b to a. -/
def binaryCost (a b : ℝ) := rowCost b (1-b) a

/-- Padded representation of equation (8). Only occupied levels are charged, and gaps are permitted. -/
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

/-- Objective of equation (8) in nats. -/
def Shell.cost (s : Shell n D v) :=
  ∑ j ∈ range (s.m+1), rowCost (s.x j) (s.y j) ((s.base+j:ℕ)/ (n:ℝ))

/-- Budget on occupied levels using their binomial multiplicities. -/
def budgetOK (n D : ℕ) (w : Cell n → ℝ) :=
  (∀ j ≤ n, levelMass w j ≠ 0 → 2*j < n) ∧
  ∑ j ∈ range (n+1), (if levelMass w j = 0 then 0 else n.choose j) ≤ D

/-- Infimum of the joint-law objective on feasible inputs. Infeasibility is represented separately in theoremTwo. -/
def listOpt (n D : ℕ) (v : ℝ) :=
  sInf {b | ∃ p, Fine (budgetOK n D) v p ∧ b = fineInfo p}

/-- Square complex matrices on the finite memory index. -/
abbrev CMat (α : Type) := Matrix α α ℂ

/-- Ordered unitary product, with the final letter applied to the state first. -/
def runU (U : L → CMat α) : List L → CMat α
  | [] => 1
  | l :: w => U l * runU U w

/-- Toggle one address in a finite set. -/
def switch (i : Fin n) (S : Finset (Fin n)) := (togglePair (i,S)).2

/-- All subsets whose sizes have positive total mass for a nonnegative law. -/
def active (p : Joint n → ℝ) :=
  (univ : Finset (Finset (Fin n))).filter fun S => levelMass (groupMass tag p) S.card ≠ 0

/-- Mutual information for the uniform address prior, in nats. -/
def information (a : Fin n → Y → ℝ) :=
  ∑ i, ∑ y, klTerm (a i y) ((∑ j, a j y)/n)

/-- Joint law of the address and the outcome of a measurement. -/
def measured {α : Type} [Fintype α] (ρ : Fin n → CMat α) (M : Y → CMat α) :=
  fun (i : Fin n) y => (trace (M y * ρ i)).re / n

/-- A possible output list. -/
abbrev Lab (n : ℕ) := Finset (Fin n)

/-- Euclidean space of signed directions. -/
abbrev Vec (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- Unit vector of the selected address. -/
def axis (i : Fin n) : Vec n := WithLp.toLp 2 (fun j => if i=j then 1 else 0)

/-- Apply orthogonal letters in the same order as runU. -/
def action (g : L → Vec n ≃ₗᵢ[ℝ] Vec n) : List L → Vec n → Vec n
  | [], y => y
  | l::w, y => g l (action g w y)

/-- Weight one on all subsets with authorized cardinalities and zero elsewhere. -/
def mask (L : Finset ℕ) (a : Joint n) : ℝ := if a.2.card ∈ L then 1 else 0

/-- Theorem 1, realization of every admitted family by unitary letters. -/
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
  sorry


end RotationMemory

namespace HorizonProof
/-- A detector row extended to the half-line. -/
abbrev Row := ℕ → ℝ

/-- The first coordinate functional, indexed from zero. -/
def start : Row := fun i => if i = 0 then 1 else 0

/-- Pull a row back by the rotation with cosine 3/5 and sine 4/5. -/
def turn (k : ℕ) (x : Row) : Row := fun i =>
  if i = k then (3 * x k + 4 * x (k+1))/5
  else if i = k+1 then (-4 * x k + 3 * x (k+1))/5
  else x i

/-- Apply successive detector pullbacks for the given list of edges. -/
def run (w : List ℕ) := w.foldl (fun x k => turn k x) start

/-- Predicted exact dimension with the empty-word exception. -/
def deadlineLevels (n T : ℕ) :=
  if T = 0 then 2 else (2:ℕ) ^ (min n (T+1) / 2)


end HorizonProof

namespace Rotation
variable {n : Type} [Fintype n] [DecidableEq n]
/-- Continuous real-linear endomorphisms. -/
abbrev Op (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] := V →L[ℝ] V

/-- Complex matrices indexed by the memory basis. -/
abbrev Mat (n : Type) := Matrix n n ℂ

/-- A finite Kraus representation in the Heisenberg picture with unital normalization. -/
def HasKraus (T : Op (Mat n)) : Prop :=
  ∃ κ : Type, ∃ _ : Fintype κ, ∃ K : κ → Mat n,
    (∀ x, T x = ∑ i, star (K i) * x * K i) ∧ ∑ i, star (K i) * K i = 1


end Rotation

namespace RotationMemory
variable {n : ℕ} {α β L Y J : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [Fintype Y] [Fintype J]
open HorizonProof
/-- Each commanded adjacent pair lies inside the chain. -/
def ValidWord (n : ℕ) (w : List ℕ) := ∀ k ∈ w, k+1<n

/-- Pull a detector back through the finite sequence of Kraus maps. -/
def back (K : ℕ → J → CMat α) (B : CMat α) (w : List ℕ) :=
  w.foldl (fun X k => ∑ j, star (K k j)*X*K k j) B

/-- A common sign average, signed loads, binary observable and fixed trace-preserving letters tested through T. -/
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

/-- Realizability at exactly D persistent levels. -/
def Fits (n T : ℕ) (e : ℝ) (D : ℕ) :=
  ∃ (α J : Type) (_ : Fintype α) (_ : DecidableEq α) (_ : Fintype J),
    Fintype.card α = D ∧ Nonempty (Device n T e α J)

/-- Theorem 4, exact least dimension for every deadline. -/
theorem theoremFourExact (n T : ℕ) (hn : 3 ≤ n) :
    IsLeast {D | Fits n T 0 D} (deadlineLevels n T) := by
  sorry

/-- Least feasible dimension at a fixed deadline. -/
def levels (n T : ℕ) (e : ℝ) := sInf {D : ℕ | Fits n T e D}

open Rotation FreeMonoid PlatypusFrenkelEntropy
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
theorem rotMul (x y : E ≃ₗᵢ[ℝ] E) : (x*y).det = x.det*y.det :=
  map_mul LinearEquiv.det x.toLinearEquiv y.toLinearEquiv

theorem rotOne : (1 : E ≃ₗᵢ[ℝ] E).det = 1 :=
  map_one LinearEquiv.det

/-- Real part of the trace pairing with the observable. -/
def born (ρ B : CMat α) : ℝ := (trace (ρ*B)).re

/-- Outcome probability averaged over the fair sign. -/
def midpointLaw (ρ σ M : CMat α) := (born ρ M + born σ M)/2

/-- Real direction space with the Euclidean norm. -/
abbrev SpaceR (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- Group of real linear isometries of the direction space. -/
abbrev OGroup (n : ℕ) := SpaceR n ≃ₗᵢ[ℝ] SpaceR n

/-- Standard orthonormal basis of directions. -/
def frameR (n : ℕ) := EuclideanSpace.basisFun (Fin n) ℝ

/-- Address vector from the standard frame. -/
def ax (i : Fin n) := frameR n i

/-- Determinant-one subgroup. -/
def proper (n : ℕ) : Subgroup (OGroup n) where
  carrier := {x | x.det = 1}
  one_mem' := rotOne
  mul_mem' {x y} a b := (rotMul x y).trans (by rw [show x.det=1 from a,show y.det=1 from b,one_mul])
  inv_mem' {x} a := by
    have h := rotMul x x⁻¹
    rw [mul_inv_cancel,rotOne,show x.det=1 from a,one_mul] at h
    exact h.symm

/-- Special orthogonal group as a subtype. -/
abbrev SO (n : ℕ) := ↥(proper n)

/-- Underlying action on vectors. -/
def evO (x : OGroup n) := fun a : SpaceR n => x a

/-- Pointwise topology on isometries. -/
instance topO : TopologicalSpace (OGroup n) := TopologicalSpace.induced evO inferInstance

/-- Target signed-axis response before inserting the sign, with pullback rotation x. -/
def responseR (a i : Fin n) (x : SO n) : ℝ := ⟪ax i,x.val (ax a)⟫

/-- Theorem 1, one measurement on the original hardware below the threshold. -/
theorem concreteMeasurement (a : Fin n) {W : Type} [Monoid W] (πg : W →* SO n)
    (T : W →* Op (Mat α)) (dense : DenseRange πg)
    (letters : Set W) (gen : Submonoid.closure letters = ⊤)
    (channels : ∀ w ∈ letters, HasKraus (T w))
    (hn : 3 ≤ n) (B : Mat α) (lo : -1 ≤ B) (hi : B ≤ 1)
    (ρ : Fin n → Bool → Mat α) (pos : ∀ i s, 0 ≤ ρ i s) (unit : ∀ i s, trace (ρ i s)=1)
    (v : ℝ)
    (word : ∀ w i s, |born (ρ i s) (T w B) - (if s then responseR a i (πg w) else -responseR a i (πg w))| ≤ 1-v)
    (below : Fintype.card α < 2^(n/2)) :
    ∃ (L : Finset ℕ) (M : Lab n → Mat α), (∀ S, 0 ≤ M S) ∧ ∑ S, M S=1 ∧
      (∀ j ∈ L, 4*j<n) ∧ (∑ j ∈ L, n.choose j) ≤ Fintype.card α ∧
      (∀ S, S.card ∉ L → M S=0) ∧
      ∀ i, let p := fun S => midpointLaw (ρ i true) (ρ i false) (M S)
           (∀ S, 0 ≤ p S) ∧ ∑ S, p S=1 ∧ v ≤ ∑ S, Real.sqrt (p S)*Real.sqrt (p (switch i S)) := by
  sorry

end RotationMemory

namespace RotationMemory
open Rotation FreeMonoid PlatypusFrenkelEntropy HorizonProof
section
variable {α L : Type} [Fintype α] [DecidableEq α] {n : ℕ}

/-- State available to the address observer, who is not told the sign. -/
def meanLoad (ρ : Fin n → Bool → Mat α) (i : Fin n) :=
  (1/2:ℂ) • (ρ i true + ρ i false)

/-- Uniform mean of the address states. -/
def avgState (X : Fin n → CMat α) := (n:ℝ)⁻¹ • ∑ i, X i

theorem avgPositive {X : Fin n → CMat α} (p : ∀ i, 0 ≤ X i) : 0 ≤ avgState X :=
  smul_nonneg (by positivity : 0 ≤ (n:ℝ)⁻¹) (sum_nonneg fun i _ => p i)

/-- Average relative entropy to the mean, in nats. -/
def chi (X : Fin n → CMat α) (p : ∀ i, 0 ≤ X i) :=
  (∑ i, entropyDifference (X i) (avgState X) (nonneg_iff_posSemidef.mp (p i)).isHermitian
    (nonneg_iff_posSemidef.mp (avgPositive p)).isHermitian) / n

theorem meanPositive (ρ : Fin n → Bool → CMat α) (pos : ∀ i s, 0 ≤ ρ i s) (i : Fin n) :
    0 ≤ meanLoad ρ i :=
  smul_nonneg (by simp : (0:ℂ) ≤ 1/2) (add_nonneg (pos i _) (pos i _))

/-- One level below the full Clifford dimension. -/
def missing (n : ℕ) := 2^(n/2)-1

/-- A device with per-letter Kraus channels satisfying all word tests. No covariance is assumed for these channels. -/
structure Tested (g : L → SO n) (o : Fin n) (D : ℕ) (v : ℝ) (α : Type)
    [Fintype α] [DecidableEq α] where
  T : L → Op (Mat α)
  channels : ∀ l, HasKraus (T l)
  B : Mat α
  lo : -1 ≤ B
  hi : B ≤ 1
  ρ : Fin n → Bool → Mat α
  pos : ∀ i s, 0 ≤ ρ i s
  unit : ∀ i s, trace (ρ i s) = 1
  budget : Fintype.card α ≤ D
  word : ∀ (w : FreeMonoid L) i s, |born (ρ i s) (lift T w B) -
      (if s then responseR o i (lift g w) else -responseR o i (lift g w))| ≤ 1-v

/-- Attainable upper bounds on information across every finite POVM. -/
def infoCaps (g : L → SO n) (o : Fin n) (D : ℕ) (v : ℝ) : Set ℝ :=
  {z | ∃ (α : Type) (_ : Fintype α) (_ : DecidableEq α) (F : Tested g o D v α),
    ∀ (Y : Type) (_ : Fintype Y) (_ : DecidableEq Y) (M : Y → Mat α),
      (∀ y, 0 ≤ M y) → ∑ y, M y=1 → information (measured (meanLoad F.ρ) M) ≤ z}

/-- Attainable Holevo information values on the same class of devices. -/
def chiValues (g : L → SO n) (o : Fin n) (D : ℕ) (v : ℝ) : Set ℝ :=
  {z | ∃ (α : Type) (_ : Fintype α) (_ : DecidableEq α) (F : Tested g o D v α),
    chi (meanLoad F.ρ) (meanPositive F.ρ F.pos) = z}

/-- Theorem 3, limiting information in bits for positive entropy rates. -/
theorem actualLimit (v : ℝ) (l : 0 ≤ v) (r : v ≤ 1) (dim : ℕ → ℕ)
    (a : ℝ) (ha : 0<a) (hb : a<2⁻¹)
    (pos : ∀ᶠ n in atTop, 0 < dim n)
    (below : ∀ᶠ n in atTop, dim n < 2^(n/2))
    (rate : Tendsto (fun n => log (dim n) / (n:ℝ)) atTop (𝓝 (binEntropy a))) :
    (∀ᶠ n in atTop, ∀ (L : Type) (g : L → SO n) (o : Fin n), DenseRange (lift g) →
      IsLeast (infoCaps g o (dim n) v) (listOpt n (dim n) v) ∧
      IsLeast (chiValues g o (dim n) v) (listOpt n (dim n) v)) ∧
    Tendsto (fun n => listOpt n (dim n) v / log 2) atTop
      (𝓝 (binaryCost a (max a (bias v)) / log 2)) := by
  sorry

/-- Theorem 3, strict information jump one level below threshold. -/
theorem missingJump :
    ∃ a : ℝ, 0<a ∧ a<2⁻¹ ∧ binEntropy a = log 2/2 ∧
    0 < binaryCost a (max a (bias 1)) / log 2 ∧
    (∀ᶠ n in atTop, ∀ (L : Type) (g : L → SO n) (o : Fin n), DenseRange (lift g) →
      IsLeast (infoCaps g o (missing n) 1) (listOpt n (missing n) 1) ∧
      IsLeast (chiValues g o (missing n) 1) (listOpt n (missing n) 1)) ∧
    Tendsto (fun n => listOpt n (missing n) 1 / log 2) atTop
      (𝓝 (binaryCost a (max a (bias 1)) / log 2)) := by
  sorry

/-- Theorem 2, the common minimum and the empty case. -/
theorem theoremTwo {A : Type} {n D : ℕ} {v : ℝ} (hn : 3 ≤ n)
    (g : A → SO n) (o : Fin n) (dense : DenseRange (lift g))
    (hv : 0 < v) (hv1 : v ≤ 1) (below : D < 2^(n/2)) :
    (IsLeast (infoCaps g o D v) (listOpt n D v) ∧
     IsLeast (chiValues g o D v) (listOpt n D v) ∧
     IsLeast (Set.range (Shell.cost (n:=n) (D:=D) (v:=v))) (listOpt n D v)) ∨
    (infoCaps g o D v = ∅ ∧ chiValues g o D v = ∅ ∧ IsEmpty (Shell n D v)) := by
  sorry

end
variable {n : ℕ} {L : Type}
/-- Section 7, zero information at the full threshold. -/
theorem thresholdZero (hn : 3 ≤ n) (g : L → SO n) (o : Fin n) :
    IsLeast (infoCaps g o (2^(n/2)) 1) 0 ∧ IsLeast (chiValues g o (2^(n/2)) 1) 0 := by
  sorry

/-- Theorem 4, error guaranteed by deletion of r levels. -/
theorem deadlineCompression (n T r : ℕ) (hn : 3 ≤ n) (hr : r < deadlineLevels n T) :
    Fits n T (2*((T:ℝ)+1)*r/(deadlineLevels n T:ℝ)) (deadlineLevels n T-r) := by
  sorry

/-- A word within T reaching absolute amplitude b at the last of k sites. -/
def strongPulse (k T : ℕ) (b : ℝ) :=
  ∃ w : List ℕ, w.length ≤ T ∧ ValidWord k w ∧ b ≤ |run w (k-1)|

open scoped Classical in
/-- Reachable chain sizes through the finite propagation limit T+1. -/
def reachSet (T : ℕ) := (range (T+2)).filter (fun k => 1 ≤ k ∧ strongPulse k T (1/2))

theorem reachOne (T : ℕ) : 1 ∈ reachSet T := by
  classical
  exact mem_filter.mpr ⟨mem_range.mpr (Nat.succ_lt_succ (Nat.zero_lt_succ T)),le_rfl,[],by simp,by simp [ValidWord],
    by norm_num [run,start]⟩

/-- Largest reachable chain at half amplitude. -/
def reachRadius (T : ℕ) := (reachSet T).max' ⟨1,reachOne T⟩


end RotationMemory

namespace Steering
open RotationMemory
/-- Theorem 5, two bounds at precisely the same deadline. -/
theorem theoremFive (e : ℝ) (he : 0 < e) (small : e < 1/2)
    :
    ∃ B : ℕ, 1 ≤ B ∧ ∀ n T : ℕ, 3 ≤ n →
      (min n (reachRadius T):ℝ) ≤ B*(96/(((3+2*e)/4)^2-2*e)^2+1)*
        (log (levels n T e)/log 2) ∧
      log (levels n T e)/log 2 ≤ B*(min n (reachRadius T):ℝ) := by
  sorry

end Steering
