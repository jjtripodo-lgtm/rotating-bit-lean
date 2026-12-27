module
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Basic.ENNReal.BigOperators
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Matrix.Mul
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
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/- PlatypusEntropyShape -/
section
namespace PlatypusEntropyShape
open Set

noncomputable def logOdds (u : ℝ) : ℝ := Real.log (1+u) - Real.log (1-u)

theorem odds_deriv {u : ℝ} (hu : u ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt logOdds (2 / (1-u^2)) u := by
  have h₁ : (1:ℝ) + u ≠ 0 := by linarith [hu.1]
  have h₂ : (1:ℝ) - u ≠ 0 := by linarith [hu.2]
  have h₁' : HasDerivAt (fun z : ℝ => 1 + z) 1 u := by
    simpa using (hasDerivAt_id u).const_add (1:ℝ)
  have h₂' : HasDerivAt (fun z : ℝ => 1 - z) (-1) u := by
    simpa using (hasDerivAt_id u).const_sub (1:ℝ)
  convert (h₁'.log h₁).sub (h₂'.log h₂) using 1
  · rfl
  have hn : (1:ℝ) - u^2 ≠ 0 := by
    have h : (1:ℝ)-u^2 = (1+u)*(1-u) := by ring
    rw [h]
    exact mul_ne_zero h₁ h₂
  field_simp
  ring

/-- Exactly the sign needed for the second derivative in the entropy budget. -/
theorem odds_ge_two_mul {u : ℝ} (h0 : 0 ≤ u) (h1 : u < 1) :
    2 * u ≤ logOdds u := by
  let F : ℝ → ℝ := fun x => logOdds x - 2*x
  have hD : ∀ x ∈ Icc 0 u, HasDerivAt F (2 / (1-x^2) - 2) x := by
    intro x hx
    have h : x ∈ Ioo (-1:ℝ) 1 := ⟨by linarith [hx.1], lt_of_le_of_lt hx.2 h1⟩
    convert (odds_deriv h).sub ((hasDerivAt_id x).const_mul (2:ℝ)) using 1
    · rfl
    · ring
  have hm : MonotoneOn F (Icc 0 u) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 u) (fun x hx => (hD x hx).continuousAt.continuousWithinAt) ?_ ?_
    · exact fun x hx => (hD x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      have hxu : x ∈ Icc 0 u := interior_subset hx
      have hxx : x < 1 := hxu.2.trans_lt h1
      have hp : 0 < 1 - x^2 := by
        have h₁x : 0 < (1:ℝ)+x := by linarith [hxu.1]
        have h₂x : 0 < (1:ℝ)-x := by linarith
        nlinarith [mul_pos h₁x h₂x]
      rw [(hD x hxu).deriv, sub_nonneg, le_div_iff₀ hp]
      nlinarith [sq_nonneg x]
  have hb := hm (show 0 ∈ Icc 0 u from ⟨le_rfl,h0⟩) (show u ∈ Icc 0 u from ⟨h0,le_rfl⟩) h0
  have hz : F 0 = 0 := by simp [F, logOdds]
  rw [hz] at hb
  exact sub_nonneg.mp hb

#print axioms odds_deriv
#print axioms odds_ge_two_mul

noncomputable def rad (x : ℝ) : ℝ := Real.sqrt (1-4*x^2)
noncomputable def cost (x : ℝ) : ℝ := Real.binEntropy ((1-rad x)/2)
noncomputable def slope (x : ℝ) : ℝ := 2 * x * logOdds (rad x) / rad x

theorem rad_data {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) (1/2)) :
    0 < rad x ∧ rad x < 1 ∧ rad x ^ 2 = 1-4*x^2 := by
  have hp : 0 < 1-4*x^2 := by nlinarith [mul_pos hx.1 (sub_pos.mpr hx.2)]
  have hs := Real.sq_sqrt hp.le
  have h0 : 0 < rad x := Real.sqrt_pos.2 hp
  have h1 : rad x < 1 := by
    change (Real.sqrt (1-4*x^2)) < 1
    nlinarith [mul_self_pos.mpr hx.1.ne', Real.sqrt_nonneg (1-4*x^2)]
  exact ⟨h0, h1, hs⟩

theorem rad_deriv {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) (1/2)) :
    HasDerivAt rad (-4*x/rad x) x := by
  obtain ⟨h, _, hh⟩ := rad_data hx
  have hne : (1-4*x^2) ≠ 0 := by rw [← hh]; exact pow_ne_zero 2 h.ne'
  have hu : HasDerivAt (fun z : ℝ => 1-4*z^2) (-8*x) x := by
    convert (((hasDerivAt_id x).pow 2).const_mul (4:ℝ)).const_sub (1:ℝ) using 1
    · funext y
      rfl
    · simp only [id_eq]
      ring
  convert hu.sqrt hne using 1
  · rfl
  · change -4 * x / rad x = -8 * x / (2 * rad x)
    field_simp
    ring

theorem cost_deriv {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) (1/2)) :
    HasDerivAt cost (slope x) x := by
  obtain ⟨h0, h1, _⟩ := rad_data hx
  have p0 : (1-rad x)/2 ≠ 0 := by linarith
  have p1 : (1-rad x)/2 ≠ 1 := by linarith
  have hp : HasDerivAt (fun x => (1-rad x)/2) (2 * x / rad x) x := by
    convert ((rad_deriv hx).const_sub (1:ℝ)).div_const (2:ℝ) using 1
    ring
  convert (Real.hasDerivAt_binEntropy p0 p1).comp x hp using 1
  · rfl
  · unfold slope logOdds
    have h₁ : (1+rad x) ≠ 0 := by linarith
    have h₂ : (1-rad x) ≠ 0 := by linarith
    rw [show (1:ℝ)-(1-rad x)/2 = (1+rad x)/2 by ring, Real.log_div h₁ (by norm_num), Real.log_div h₂ (by norm_num)]
    ring

theorem slope_deriv {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) (1/2)) :
    HasDerivAt slope (2 * (logOdds (rad x) - 2 * rad x) / (rad x)^3) x := by
  obtain ⟨h0, h1, hh⟩ := rad_data hx
  have hOdds := (odds_deriv (show rad x ∈ Ioo (-1:ℝ) 1 from ⟨by linarith,h1⟩)).comp x (rad_deriv hx)
  have hLin : HasDerivAt (fun x : ℝ => 2*x) 2 x := by
    simpa using (hasDerivAt_id x).const_mul (2:ℝ)
  convert (hLin.mul hOdds).div (rad_deriv hx) h0.ne' using 1
  · rfl
  · simp only [Function.comp_apply, Pi.mul_apply]
    have hD : 1 - (rad x)^2 = 4*x^2 := by linarith
    rw [hD]
    field_simp [h0.ne', hx.1.ne']
    ring_nf
    linear_combination -logOdds (rad x) * hh

theorem cost_convex : ConvexOn ℝ (Icc (0 : ℝ) (1/2)) cost := by
  have hcont : Continuous cost :=
    Real.binEntropy_continuous.comp (by unfold rad; fun_prop)
  apply convexOn_of_deriv2_nonneg (convex_Icc ..) hcont.continuousOn
  · rw [interior_Icc]
    exact fun x hx => (cost_deriv hx).differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    apply DifferentiableOn.congr (fun x hx => (slope_deriv hx).differentiableAt.differentiableWithinAt)
    exact fun x hx => (cost_deriv hx).deriv
  · rw [interior_Icc]
    intro x hx
    rw [Function.iterate_succ_apply', Function.iterate_one]
    have eq : deriv cost =ᶠ[nhds x] slope :=
      Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hx) fun y hy => (cost_deriv hy).deriv
    rw [eq.deriv_eq, (slope_deriv hx).deriv]
    obtain ⟨h0,h1,_⟩ := rad_data hx
    exact div_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr (odds_ge_two_mul h0.le h1))) (by positivity)

theorem cost_monotone : MonotoneOn cost (Icc (0:ℝ) (1/2)) := by
  have hcont : Continuous cost :=
    Real.binEntropy_continuous.comp (by unfold rad; fun_prop)
  apply monotoneOn_of_deriv_nonneg (convex_Icc ..) hcont.continuousOn
  · rw [interior_Icc]
    exact fun x hx => (cost_deriv hx).differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    intro x hx
    rw [(cost_deriv hx).deriv]
    obtain ⟨h0,h1,_⟩ := rad_data hx
    have hl := (show 0 ≤ 2 * rad x by positivity).trans (odds_ge_two_mul h0.le h1)
    unfold slope
    exact div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hx.1.le) hl) h0.le

#print axioms cost_monotone
#print axioms cost_deriv
#print axioms slope_deriv
#print axioms cost_convex
end PlatypusEntropyShape
end

/- PlatypusEntropyJensenFinite -/
section
namespace PlatypusEntropyJensen
open Set
open scoped BigOperators
open PlatypusEntropyShape

noncomputable def posteriorOverlap (p : ℝ) : ℝ := Real.sqrt (p * (1-p))

theorem overlap_mem {p : ℝ} (hp : p ∈ Icc (0:ℝ) 1) :
    posteriorOverlap p ∈ Icc (0:ℝ) (1/2) := by
  have hv : 0 ≤ p*(1-p) := mul_nonneg hp.1 (sub_nonneg.mpr hp.2)
  have hs := Real.sq_sqrt hv
  have hn := Real.sqrt_nonneg (p*(1-p))
  refine ⟨hn, ?_⟩
  unfold posteriorOverlap
  nlinarith [sq_nonneg (p - 1/2)]

theorem cost_overlap {p : ℝ} (hp : p ∈ Icc (0:ℝ) 1) :
    cost (posteriorOverlap p) = Real.binEntropy p := by
  have hv : 0 ≤ p*(1-p) := mul_nonneg hp.1 (sub_nonneg.mpr hp.2)
  unfold cost rad posteriorOverlap
  rw [Real.sq_sqrt hv, show 1-4*(p*(1-p))=(1-2*p)^2 by ring, Real.sqrt_sq_eq_abs]
  by_cases h : p ≤ 1/2
  · rw [abs_of_nonneg (by linarith : 0 ≤ (1:ℝ)-2*p)]
    congr 1
    ring
  · rw [abs_of_neg (by linarith : (1:ℝ)-2*p < 0),
      show (1 -( -(1-2*p)))/2 = 1-p by ring, Real.binEntropy_one_sub]

/-- Classical posterior Jensen for a finite ensemble, with exact binary entropy. -/
theorem posterior_finset_jensen {ι : Type*} (t : Finset ι) (w p : ι → ℝ)
    (hw0 : ∀ i ∈ t, 0 ≤ w i) (hw1 : ∑ i ∈ t, w i = 1)
    (hp : ∀ i ∈ t, p i ∈ Icc (0:ℝ) 1) :
    cost (∑ i ∈ t, w i * posteriorOverlap (p i)) ≤ ∑ i ∈ t, w i * Real.binEntropy (p i) := by
  have h := cost_convex.map_sum_le hw0 hw1 (fun i hi => overlap_mem (hp i hi))
  simp only [smul_eq_mul] at h
  refine h.trans_eq (Finset.sum_congr rfl fun i hi => ?_)
  rw [cost_overlap (hp i hi)]

#print axioms cost_overlap
#print axioms posterior_finset_jensen
end PlatypusEntropyJensen
end

/- PlatypusTestingCurve -/
section
/-! Exact spectral-coordinate variational step and a testing-curve API.
The finite coordinate maximum is unconditional. The curve API takes the
existence of maximizing tests as an explicit input. -/
namespace PlatypusTestingCurve
open Set
open scoped BigOperators

noncomputable def posTrace {ι : Type*} [Fintype ι] (eigen : ι → ℝ) :=
  ∑ i, max 0 (eigen i)

theorem mul_le_positive (l w : ℝ) (hw : w ∈ Icc (0:ℝ) 1) :
    l * w ≤ max 0 l := by
  by_cases h : 0 ≤ l
  · rw [max_eq_right h]
    simpa using mul_le_mul_of_nonneg_left hw.2 h
  · exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge h) hw.1).trans (le_max_left ..)

/-- Maximizing over diagonal entries in [0,1] gives the positive-part trace.
The maximizing diagonal is the projector onto the positive coordinates. -/
theorem posTrace_isGreatest {ι : Type*} [Fintype ι] (eigen : ι → ℝ) :
    IsGreatest
      { z : ℝ | ∃ w : ι → ℝ, (∀ i, w i ∈ Icc (0:ℝ) 1) ∧ z = ∑ i, eigen i * w i }
      (posTrace eigen) := by
  classical
  constructor
  · refine ⟨fun i => if 0 ≤ eigen i then 1 else 0, ?_, ?_⟩
    · intro i
      change (if 0 ≤ eigen i then (1:ℝ) else 0) ∈ Icc 0 1
      split <;> norm_num
    · unfold posTrace
      apply Finset.sum_congr rfl
      intro i _
      change max 0 (eigen i) = eigen i * (if 0 ≤ eigen i then 1 else 0)
      split_ifs with h
      · simp [max_eq_right h]
      · simp [max_eq_left (le_of_not_ge h)]
  · rintro z ⟨w, hw, rfl⟩
    apply Finset.sum_le_sum
    intro i _
    exact mul_le_positive _ _ (hw i)

/-- h(t) is the maximum of t times the first test acceptance probability
minus the second acceptance probability. -/
def IsCurve {T : Type*} (a b : T → ℝ) (h : ℝ → ℝ) : Prop :=
  ∀ t : ℝ, IsGreatest {z : ℝ | ∃ q : T, z = t * a q - b q} (h t)

theorem curve_test_le {T : Type*} {a b : T → ℝ} {h : ℝ → ℝ}
    (hc : IsCurve a b h) (t : ℝ) (q : T) :
    t * a q - b q ≤ h t :=
  (hc t).2 ⟨q, rfl⟩

theorem curve_convex {T : Type*} {a b : T → ℝ} {h : ℝ → ℝ}
    (hc : IsCurve a b h) : ConvexOn ℝ univ h := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ r s hr hs hrs
  simp only [smul_eq_mul]
  obtain ⟨q, hq⟩ := (hc (r * x + s * y)).1
  rw [hq]
  have h₁ := mul_le_mul_of_nonneg_left (curve_test_le hc x q) hr
  have h₂ := mul_le_mul_of_nonneg_left (curve_test_le hc y q) hs
  nlinarith [congrArg (fun z : ℝ => z * b q) hrs]

/-- All nonnegative secant slopes are at most one for probability tests. -/
theorem curve_secant {T : Type*} {a b : T → ℝ} {h : ℝ → ℝ}
    (hc : IsCurve a b h) (ha : ∀ q, a q ∈ Icc (0:ℝ) 1)
    {x y : ℝ} (hxy : x ≤ y) : 0 ≤ h y - h x ∧ h y - h x ≤ y - x := by
  obtain ⟨qx, hx⟩ := (hc x).1
  obtain ⟨qy, hy⟩ := (hc y).1
  constructor
  · have z := curve_test_le hc y qx
    have p := mul_nonneg (sub_nonneg.mpr hxy) (ha qx).1
    nlinarith
  · have z := curve_test_le hc x qy
    have p := mul_le_mul_of_nonneg_left (ha qy).2 (sub_nonneg.mpr hxy)
    nlinarith

#print axioms posTrace_isGreatest
#print axioms curve_convex
#print axioms curve_secant
end PlatypusTestingCurve
end

/- PlatypusLayerCakeFinite -/
section
namespace PlatypusLayerCakeFinite
open scoped BigOperators

variable {ι : Type*} [Fintype ι]

noncomputable def shifted (e : ι → ℝ) (a : ℝ) : ℝ :=
  PlatypusTestingCurve.posTrace (fun i => e i - a)

noncomputable def countAtLeast (e : ι → ℝ) (b : ℝ) : ℕ := by
  classical
  exact (Finset.univ.filter fun i => b ≤ e i).card

theorem shifted_antitone (e : ι → ℝ) : Antitone (shifted e) := by
  intro a b hab
  exact Finset.sum_le_sum fun i _ => max_le_max le_rfl (sub_le_sub_left hab _)

theorem shifted_vanishes (e : ι → ℝ) (b : ℝ) (h : ∀ i, e i ≤ b) : shifted e b = 0 := by
  unfold shifted PlatypusTestingCurve.posTrace
  simp only [max_eq_left (sub_nonpos.mpr (h _)), Finset.sum_const_zero]

/-- Exact layer length on one cell whose interior contains no eigenvalue.
The right endpoint counts; eigenvalues at the left endpoint contribute zero. -/
theorem cell (e : ι → ℝ) (a b : ℝ) (hab : a ≤ b)
    (h : ∀ i, e i ≤ a ∨ b ≤ e i) :
    shifted e a - shifted e b = (countAtLeast e b : ℝ) * (b - a) := by
  classical
  unfold shifted PlatypusTestingCurve.posTrace countAtLeast
  rw [← Finset.sum_sub_distrib, ← nsmul_eq_mul, ← Finset.sum_const, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : b ≤ e i
  · rw [ite_eq_left hi, max_eq_right (sub_nonneg.mpr (hab.trans hi)),
      max_eq_right (sub_nonneg.mpr hi)]
    ring
  · have hail : e i ≤ a := (h i).resolve_right hi
    simp [hi, max_eq_left (sub_nonpos.mpr hail), max_eq_left (sub_nonpos.mpr (hail.trans hab))]

/-- Summing adjacent gaps in a spectral partition telescopes to the
positive spectrum sum with a flexible lower threshold. The endpoints
may repeat and a zero spectrum needs no nonempty-cell assumption. -/
theorem partition (e : ι → ℝ) (x : ℕ → ℝ) (n : ℕ)
    (hx : ∀ k < n, x k ≤ x (k+1))
    (hg : ∀ k < n, ∀ i, e i ≤ x k ∨ x (k+1) ≤ e i)
    (hend : ∀ i, e i ≤ x n) :
    shifted e (x 0) =
      ∑ k ∈ Finset.range n, (countAtLeast e (x (k+1)) : ℝ) * (x (k+1) - x k) := by
  have ht : ∀ m, m ≤ n →
    shifted e (x 0) - shifted e (x m) =
      ∑ k ∈ Finset.range m, (countAtLeast e (x (k+1)) : ℝ) * (x (k+1) - x k) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      intro hm
      rw [Finset.sum_range_succ, ← ih (Nat.le_of_lt hm),
        ← cell e (x m) (x (m+1)) (hx m hm) (hg m hm)]
      ring
  simpa only [shifted_vanishes e (x n) hend, sub_zero] using ht n le_rfl

#print axioms shifted_antitone
#print axioms shifted_vanishes
#print axioms cell
#print axioms partition
end PlatypusLayerCakeFinite
end

/- PlatypusLayerCakeIntegral -/
section
namespace PlatypusLayerCakeIntegral
open Set MeasureTheory
open scoped BigOperators ENNReal

variable {ι : Type*} [Fintype ι]

noncomputable def thresholdCount (e : ι → ℝ) (a t : ℝ) : ℝ≥0∞ :=
  ∑ i, (Ioo a (e i)).indicator (fun _ => (1 : ℝ≥0∞)) t

theorem integral_of_threshold_count (μ : Measure ℝ) (e : ι → ℝ) (a : ℝ)
    (hm : ∀ i, MeasurableSet (Ioo a (e i))) :
    (∫⁻ t, thresholdCount e a t ∂μ) = ∑ i, μ (Ioo a (e i)) := by
  unfold thresholdCount
  rw [lintegral_finsetSum _ (fun i _ => measurable_const.indicator (hm i))]
  apply Finset.sum_congr rfl
  intro i _
  simp [lintegral_indicator_const (hm i)]

/-- Nonnegative layer-cake form, parameterized by the open-interval volume law.
In particular split-spectrum zero atoms cause no error. -/
theorem integral_eq_sum_positive_parts (μ : Measure ℝ) (e : ι → ℝ) (a : ℝ)
    (hm : ∀ i, MeasurableSet (Ioo a (e i)))
    (hvol : ∀ i, μ (Ioo a (e i)) = ENNReal.ofReal (e i - a)) :
    (∫⁻ t, thresholdCount e a t ∂μ) = ∑ i, ENNReal.ofReal (max 0 (e i - a)) := by
  rw [integral_of_threshold_count μ e a hm]
  apply Finset.sum_congr rfl
  intro i _
  rw [hvol i]
  by_cases h : 0 ≤ e i - a
  · rw [max_eq_right h]
  · rw [max_eq_left (le_of_not_ge h), ENNReal.ofReal_eq_zero.mpr (le_of_not_ge h), ENNReal.ofReal_zero]

#print axioms integral_of_threshold_count
#print axioms integral_eq_sum_positive_parts
end PlatypusLayerCakeIntegral
end

/- PlatypusSpectralEffects -/
section
namespace PlatypusSpectralEffects
open Set
open scoped BigOperators
variable {ι : Type*} [Fintype ι]

def quad (P : Matrix ι ι ℂ) (v : ι → ℂ) : ℂ :=
  ∑ i, ∑ j, star (v i) * P i j * v j

def sqNorm (v : ι → ℂ) : ℝ := ∑ i, Complex.normSq (v i)

def Effect (P : Matrix ι ι ℂ) : Prop :=
  ∀ v, (quad P v).re ∈ Icc 0 (sqNorm v)

def pairing (H P : Matrix ι ι ℂ) : ℝ :=
  (∑ i, ∑ j, H i j * P j i).re

theorem diag_test {P : Matrix ι ι ℂ} (hP : Effect P) {v : ι → ℂ}
    (hv : sqNorm v = 1) : (quad P v).re ∈ Icc (0:ℝ) 1 :=
  hv ▸ hP v

theorem projector_pairing {κ : Type*} [Fintype κ] (e : κ → ℝ) (v : κ → ι → ℂ)
    (P : Matrix ι ι ℂ) :
    pairing (fun i j => ∑ k, (e k : ℂ) * v k i * star (v k j)) P =
      ∑ k, e k * (quad P (v k)).re := by
  classical
  unfold pairing quad
  have heq : (∑ i, ∑ j, (∑ k, (e k : ℂ) * v k i * star (v k j)) * P j i) =
      ∑ k, (e k : ℂ) * (∑ i, ∑ j, star (v k i) * P i j * v k j) := by
    simp only [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    conv_lhs => arg 2; intro j; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [heq]
  change Complex.reAddGroupHom (∑ k, _) = _
  rw [map_sum]
  simp [Complex.mul_re]

/-- Every matrix effect is bounded by the positive spectral sum, once an
explicit normalized spectral expansion is supplied. Does not require that
the tested effect commute with the expansion. -/
theorem effect_upper_of_expansion {κ : Type*} [Fintype κ] (e : κ → ℝ) (v : κ → ι → ℂ)
    (hv : ∀ k, sqNorm (v k) = 1) (P : Matrix ι ι ℂ) (hP : Effect P) :
    pairing (fun i j => ∑ k, (e k : ℂ) * v k i * star (v k j)) P ≤
      PlatypusTestingCurve.posTrace e := by
  rw [projector_pairing]
  exact Finset.sum_le_sum fun k _ =>
    PlatypusTestingCurve.mul_le_positive _ _ (diag_test hP (hv k))


def overlap (u x : ι → ℂ) : ℂ := ∑ i, star (u i) * x i

theorem quad_of_weighted_projectors {κ : Type*} [Fintype κ] (w : κ → ℝ)
    (u : κ → ι → ℂ) (x : ι → ℂ) :
    (quad (fun i j => ∑ k, (w k : ℂ) * u k i * star (u k j)) x).re =
      ∑ k, w k * Complex.normSq (overlap (u k) x) := by
  classical
  have h k : star (overlap (u k) x) = ∑ i, star (x i) * u k i := by
    simp [overlap, star_sum, star_mul]
  have hc : quad (fun i j => ∑ k, (w k : ℂ) * u k i * star (u k j)) x =
      ∑ k, (w k : ℂ) * (overlap (u k) x * star (overlap (u k) x)) := by
    unfold quad
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    conv_lhs => arg 2; intro j; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    rw [h]
    simp only [overlap, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hc]
  change Complex.reAddGroupHom (∑ k, _) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro k _
  change ((w k : ℂ) * (overlap (u k) x * (starRingEnd ℂ) (overlap (u k) x))).re = _
  rw [Complex.mul_conj]
  simp [Complex.mul_re]

theorem weightedProjectors_effect {κ : Type*} [Fintype κ] (w : κ → ℝ)
    (u : κ → ι → ℂ) (hw : ∀ k, w k ∈ Icc (0:ℝ) 1)
    (hBessel : ∀ x, ∑ k, Complex.normSq (overlap (u k) x) ≤ sqNorm x) :
    Effect (fun i j => ∑ k, (w k : ℂ) * u k i * star (u k j)) := by
  intro x
  rw [quad_of_weighted_projectors]
  refine ⟨Finset.sum_nonneg (fun k _ => mul_nonneg (hw k).1 (Complex.normSq_nonneg _)), ?_⟩
  exact (Finset.sum_le_sum fun k _ => by
    simpa using mul_le_mul_of_nonneg_right (hw k).2 (Complex.normSq_nonneg (overlap (u k) x))).trans (hBessel x)


/-- The supremum over all matrix effects is attained by the positive
spectral projector. The supplied spectral frame needs only normalization,
orthogonality, and the Bessel bound; completeness is not required. -/
theorem effect_max_of_frame {κ : Type*} [Fintype κ] (e : κ → ℝ) (v : κ → ι → ℂ)
    (hv : ∀ k, sqNorm (v k) = 1)
    [DecidableEq κ]
    (hOrth : ∀ k l, overlap (v k) (v l) = if k = l then 1 else 0)
    (hBessel : ∀ x, ∑ k, Complex.normSq (overlap (v k) x) ≤ sqNorm x) :
    IsGreatest {z : ℝ | ∃ P : Matrix ι ι ℂ, Effect P ∧
      z = pairing (fun i j => ∑ k, (e k : ℂ) * v k i * star (v k j)) P}
      (PlatypusTestingCurve.posTrace e) := by
  classical
  constructor
  · let w : κ → ℝ := fun k => if 0 ≤ e k then 1 else 0
    let P : Matrix ι ι ℂ := fun i j => ∑ k, (w k : ℂ) * v k i * star (v k j)
    have hw : ∀ k, w k ∈ Icc (0:ℝ) 1 := by
      intro k
      dsimp only [w]
      split <;> norm_num
    refine ⟨P, weightedProjectors_effect w v hw hBessel, ?_⟩
    rw [projector_pairing]
    unfold PlatypusTestingCurve.posTrace
    apply Finset.sum_congr rfl
    intro k _
    have hquad : (quad P (v k)).re = w k := by
      dsimp only [P]
      rw [quad_of_weighted_projectors, Finset.sum_eq_single k]
      · simp [hOrth]
      · intro l _ hl
        simp [hOrth l k, hl]
      · simp
    rw [hquad]
    dsimp only [w]
    split_ifs with he
    · simp [max_eq_right he]
    · simp [max_eq_left (le_of_not_ge he)]
  · rintro _ ⟨P, hP, rfl⟩
    exact effect_upper_of_expansion e v hv P hP

#print axioms effect_max_of_frame

#print axioms quad_of_weighted_projectors
#print axioms weightedProjectors_effect

#print axioms projector_pairing
#print axioms effect_upper_of_expansion
end PlatypusSpectralEffects
end

/- PlatypusUnitaryTesting -/
section
namespace PlatypusUnitaryTesting
open PlatypusSpectralEffects Set
open scoped BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def Col (U : Matrix ι ι ℂ) (k : ι) : ι → ℂ := fun i => U i k

def ColumnsOrthonormal (U : Matrix ι ι ℂ) : Prop :=
  ∀ k l, overlap (Col U k) (Col U l) = if k = l then 1 else 0

def RowsComplete (U : Matrix ι ι ℂ) : Prop :=
  ∀ i j, (∑ k, U i k * star (U j k)) = if i = j then 1 else 0

def expansion (U : Matrix ι ι ℂ) (e : ι → ℝ) : Matrix ι ι ℂ :=
  fun i j => ∑ k, (e k : ℂ) * U i k * star (U j k)

omit [DecidableEq ι] in
theorem self_overlap (v : ι → ℂ) : overlap v v = (sqNorm v : ℂ) := by
  unfold overlap sqNorm
  push_cast
  apply Finset.sum_congr rfl
  intro i _
  change (starRingEnd ℂ) (v i) * v i = (Complex.normSq (v i) : ℂ)
  rw [mul_comm, Complex.mul_conj]

theorem parseval_from_rows (U : Matrix ι ι ℂ) (hU : RowsComplete U) (x : ι → ℂ) :
    ∑ k, Complex.normSq (overlap (Col U k) x) = sqNorm x := by
  have hex : (fun i j => ∑ k, ((1 : ℝ) : ℂ) * Col U k i * star (Col U k j)) =
      (1 : Matrix ι ι ℂ) := by
    ext i j
    simpa only [Complex.ofReal_one, one_mul, Col, Matrix.one_apply] using hU i j
  have he := quad_of_weighted_projectors (fun _ : ι => (1 : ℝ)) (Col U) x
  simp only [hex, one_mul] at he
  rw [← he]
  unfold quad
  have h (i : ι) : (∑ j, star (x i) * (1 : Matrix ι ι ℂ) i j * x j) = star (x i) * x i := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [Ne.symm hj]
    · simp
  simp_rw [h]
  change (overlap x x).re = _
  rw [self_overlap, Complex.ofReal_re]

theorem effect_max_of_unitary (U : Matrix ι ι ℂ)
    (hc : ColumnsOrthonormal U) (hr : RowsComplete U) (e : ι → ℝ) :
    IsGreatest {z : ℝ | ∃ P : Matrix ι ι ℂ, Effect P ∧ z = pairing (expansion U e) P}
      (PlatypusTestingCurve.posTrace e) := by
  refine effect_max_of_frame e (Col U) (fun k => ?_) hc
    (fun x => (parseval_from_rows U hr x).le)
  have h := hc k k
  simp only [self_overlap, ite_true] at h
  exact_mod_cast h

omit [DecidableEq ι] in
theorem pair_pencil (A B P : Matrix ι ι ℂ) (t : ℝ) :
    pairing ((t : ℂ) • A - B) P = t * pairing A P - pairing B P := by
  unfold pairing
  have hc : (∑ i, ∑ j, (((t : ℂ) • A - B) i j) * P j i) =
      (t : ℂ) * (∑ i, ∑ j, A i j * P j i) - (∑ i, ∑ j, B i j * P j i) := by
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, sub_mul,
      mul_assoc, Finset.sum_sub_distrib, Finset.mul_sum]
  rw [hc, Complex.sub_re]
  simp [Complex.mul_re]

/-- A pointwise unitary diagonalization of the Hermitian pencil gives the entire
testing curve. The supplied diagonalizing unitary can vary arbitrarily with t. -/
theorem curve_of_pencil (A B : Matrix ι ι ℂ) (U : ℝ → Matrix ι ι ℂ) (e : ℝ → ι → ℝ)
    (hc : ∀ t, ColumnsOrthonormal (U t)) (hr : ∀ t, RowsComplete (U t))
    (hs : ∀ t : ℝ, (t : ℂ) • A - B = expansion (U t) (e t)) :
    PlatypusTestingCurve.IsCurve
      (fun q : {P : Matrix ι ι ℂ // Effect P} => pairing A q.val)
      (fun q : {P : Matrix ι ι ℂ // Effect P} => pairing B q.val)
      (fun t => PlatypusTestingCurve.posTrace (e t)) := by
  intro t
  have h := effect_max_of_unitary (U t) (hc t) (hr t) (e t)
  rw [← hs t] at h
  simp only [pair_pencil] at h
  convert h using 1
  ext z
  constructor
  · rintro ⟨⟨P, hP⟩, hz⟩
    exact ⟨P, hP, hz⟩
  · rintro ⟨P, hP, hz⟩
    exact ⟨⟨P, hP⟩, hz⟩

open Matrix

theorem rows_of_mul_adjoint (U : Matrix ι ι ℂ) (h : U * Uᴴ = 1) : RowsComplete U := by
  intro i j
  have hj := congrArg (fun M : Matrix ι ι ℂ => M i j) h
  simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using hj

theorem cols_of_adjoint_mul (U : Matrix ι ι ℂ) (h : Uᴴ * U = 1) :
    ColumnsOrthonormal U := by
  intro i j
  have hj := congrArg (fun M : Matrix ι ι ℂ => M i j) h
  simpa only [overlap, Col, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.one_apply] using hj

theorem expansion_eq_conjugate (U : Matrix ι ι ℂ) (e : ι → ℝ) :
    expansion U e = U * Matrix.diagonal (fun k => (e k : ℂ)) * Uᴴ := by
  ext i j
  rw [Matrix.mul_apply]
  simp only [expansion, Matrix.mul_diagonal, Matrix.conjTranspose_apply]
  apply Finset.sum_congr rfl
  intro k _
  rw [mul_comm (e k : ℂ) (U i k)]

/-- Standard matrix interface: callers only supply a unitary diagonalization,
rather than a coordinate frame or a Parseval inequality. -/
theorem curve_of_diagonalization (A B : Matrix ι ι ℂ)
    (U : ℝ → Matrix ι ι ℂ) (e : ℝ → ι → ℝ)
    (hc : ∀ t, (U t)ᴴ * U t = 1) (hr : ∀ t, U t * (U t)ᴴ = 1)
    (hs : ∀ t : ℝ, (t : ℂ) • A - B =
      U t * Matrix.diagonal (fun k => (e t k : ℂ)) * (U t)ᴴ) :
    PlatypusTestingCurve.IsCurve
      (fun q : {P : Matrix ι ι ℂ // Effect P} => pairing A q.val)
      (fun q : {P : Matrix ι ι ℂ // Effect P} => pairing B q.val)
      (fun t => PlatypusTestingCurve.posTrace (e t)) :=
  curve_of_pencil A B U e
    (fun t => cols_of_adjoint_mul _ (hc t))
    (fun t => rows_of_mul_adjoint _ (hr t))
    (fun t => (hs t).trans (expansion_eq_conjugate _ _).symm)

omit [DecidableEq ι] in
theorem pairing_probability_of_expansion (U : Matrix ι ι ℂ) (e : ι → ℝ)
    (hv : ∀ k, sqNorm (Col U k) = 1)
    (he : ∀ k, 0 ≤ e k) (ht : ∑ k, e k = 1)
    (P : Matrix ι ι ℂ) (hP : Effect P) :
    pairing (expansion U e) P ∈ Icc (0:ℝ) 1 := by
  change pairing (fun i j => ∑ k, (e k : ℂ) * Col U k i * star (Col U k j)) P ∈ _
  rw [projector_pairing]
  refine ⟨Finset.sum_nonneg (fun k _ => mul_nonneg (he k) (diag_test hP (hv k)).1), ?_⟩
  calc
    _ ≤ ∑ k, e k * 1 := Finset.sum_le_sum fun k _ =>
      mul_le_mul_of_nonneg_left (diag_test hP (hv k)).2 (he k)
    _ = 1 := by simpa only [mul_one] using ht

theorem cols_normalized (U : Matrix ι ι ℂ) (hc : ColumnsOrthonormal U) (k : ι) :
    sqNorm (Col U k) = 1 := by
  have h := hc k k
  simp only [self_overlap, ite_true] at h
  exact_mod_cast h

#print axioms pairing_probability_of_expansion
#print axioms cols_normalized
#print axioms curve_of_diagonalization
#print axioms expansion_eq_conjugate
#print axioms parseval_from_rows
#print axioms effect_max_of_unitary
#print axioms pair_pencil
#print axioms curve_of_pencil
end PlatypusUnitaryTesting
end

/- PlatypusHermitianTesting -/
section
namespace PlatypusHermitianTesting
open Matrix PlatypusSpectralEffects
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
theorem hermitian_pencil {A B : Matrix ι ι ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (t : ℝ) : ((t : ℂ) • A - B).IsHermitian :=
  (hA.smul (show IsSelfAdjoint (t : ℂ) from by
    change star (t : ℂ) = (t : ℂ)
    simp)).sub hB

noncomputable def curve {A B : Matrix ι ι ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (t : ℝ) : ℝ :=
  PlatypusTestingCurve.posTrace (hermitian_pencil hA hB t).eigenvalues

theorem curve_isGreatest {A B : Matrix ι ι ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    PlatypusTestingCurve.IsCurve
      (fun q : {P : Matrix ι ι ℂ // Effect P} => pairing A q.val)
      (fun q : {P : Matrix ι ι ℂ // Effect P} => pairing B q.val) (curve hA hB) := by
  let H := hermitian_pencil hA hB
  apply PlatypusUnitaryTesting.curve_of_diagonalization A B
    (fun t => (H t).eigenvectorUnitary) (fun t => (H t).eigenvalues)
  · intro t
    simpa only [Unitary.coe_star, Matrix.star_eq_conjTranspose] using
      Unitary.coe_star_mul_self (H t).eigenvectorUnitary
  · intro t
    simpa only [Unitary.coe_star, Matrix.star_eq_conjTranspose] using
      Unitary.coe_mul_star_self (H t).eigenvectorUnitary
  · intro t
    simpa only [Unitary.conjStarAlgAut_apply, Unitary.coe_star, Matrix.star_eq_conjTranspose, Function.comp_apply, Function.comp_def, RCLike.ofReal_eq_complex_ofReal] using
      (H t).spectral_theorem

#print axioms curve_isGreatest
end PlatypusHermitianTesting
end

/- PlatypusSpectralMeasure -/
section
namespace PlatypusSpectralMeasure
open Set MeasureTheory Matrix
open scoped ENNReal BigOperators
open scoped ComplexOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem threshold_lintegral (e : ι → ℝ) (a : ℝ) :
    (∫⁻ t, PlatypusLayerCakeIntegral.thresholdCount e a t) =
      ENNReal.ofReal (PlatypusLayerCakeFinite.shifted e a) := by
  rw [PlatypusLayerCakeIntegral.integral_eq_sum_positive_parts volume e a
    (fun _ => measurableSet_Ioo) (fun _ => Real.volume_Ioo)]
  unfold PlatypusLayerCakeFinite.shifted PlatypusTestingCurve.posTrace
  exact (ENNReal.ofReal_sum_of_nonneg (fun _ _ => le_max_left 0 _)).symm

/-- For every Hermitian pencil, the maximum over all effects equals the
Lebesgue integral of its positive spectral counting function. -/
theorem hermitian_curve_lintegral {A B : Matrix ι ι ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (t : ℝ) :
    (∫⁻ x, PlatypusLayerCakeIntegral.thresholdCount
      (PlatypusHermitianTesting.hermitian_pencil hA hB t).eigenvalues 0 x) =
      ENNReal.ofReal (PlatypusHermitianTesting.curve hA hB t) := by
  rw [threshold_lintegral]
  unfold PlatypusLayerCakeFinite.shifted PlatypusHermitianTesting.curve
  simp only [sub_zero]

theorem state_test_probability {A : Matrix ι ι ℂ} (hA : A.PosSemidef) (htr : A.trace = 1)
    {P : Matrix ι ι ℂ} (hP : PlatypusSpectralEffects.Effect P) :
    PlatypusSpectralEffects.pairing A P ∈ Icc (0:ℝ) 1 := by
  let U : Matrix ι ι ℂ := hA.isHermitian.eigenvectorUnitary
  let e := hA.isHermitian.eigenvalues
  have hUU : Uᴴ * U = 1 := by
    simpa only [U, Unitary.coe_star, Matrix.star_eq_conjTranspose] using
      Unitary.coe_star_mul_self hA.isHermitian.eigenvectorUnitary
  have hAe : A = PlatypusUnitaryTesting.expansion U e := by
    rw [PlatypusUnitaryTesting.expansion_eq_conjugate]
    simpa only [U, e, Unitary.conjStarAlgAut_apply, Unitary.coe_star, Matrix.star_eq_conjTranspose,
      Function.comp_def, RCLike.ofReal_eq_complex_ofReal] using hA.isHermitian.spectral_theorem
  have hte : ∑ k, e k = 1 := by
    have h := hA.isHermitian.trace_eq_sum_eigenvalues
    rw [htr] at h
    have hz : (∑ k, (e k : ℂ)) = (1:ℂ) := h.symm
    exact_mod_cast hz
  rw [hAe]
  exact PlatypusUnitaryTesting.pairing_probability_of_expansion U e
    (PlatypusUnitaryTesting.cols_normalized U (PlatypusUnitaryTesting.cols_of_adjoint_mul U hUU))
    hA.eigenvalues_nonneg hte P hP

theorem density_curve_secant {A B : Matrix ι ι ℂ} (hA : A.PosSemidef) (hB : B.IsHermitian)
    (htr : A.trace = 1) {x y : ℝ} (hxy : x ≤ y) :
    0 ≤ PlatypusHermitianTesting.curve hA.isHermitian hB y -
      PlatypusHermitianTesting.curve hA.isHermitian hB x ∧
    PlatypusHermitianTesting.curve hA.isHermitian hB y -
      PlatypusHermitianTesting.curve hA.isHermitian hB x ≤ y - x :=
  PlatypusTestingCurve.curve_secant (PlatypusHermitianTesting.curve_isGreatest hA.isHermitian hB)
    (fun q => state_test_probability hA htr q.prop) hxy

#print axioms threshold_lintegral
#print axioms hermitian_curve_lintegral
#print axioms state_test_probability
#print axioms density_curve_secant
end PlatypusSpectralMeasure
end

/- PlatypusInertiaDiagonal -/
section
namespace PlatypusInertiaDiagonal
open scoped BigOperators

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

noncomputable def form (e : ι → ℝ) (x : ι → ℂ) : ℝ :=
  ∑ i, e i * Complex.normSq (x i)

abbrev Pos (e : ι → ℝ) := {i : ι // 0 < e i}

noncomputable def posProj (e : ι → ℝ) : (ι → ℂ) →ₗ[ℂ] (Pos e → ℂ) where
  toFun x i := x i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem form_nonpos_of_proj_zero (e : ι → ℝ) (x : ι → ℂ)
    (h : posProj e x = 0) : form e x ≤ 0 := by
  classical
  apply Finset.sum_nonpos
  intro i _
  by_cases hi : 0 < e i
  · have hz := congrFun h ⟨i, hi⟩
    change x i = 0 at hz
    simp [hz]
  · exact mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hi) (Complex.normSq_nonneg _)

noncomputable def posIncl (e : ι → ℝ) : (Pos e → ℂ) →ₗ[ℂ] (ι → ℂ) := by
  classical
  exact {
    toFun := fun x i => if h : 0 < e i then x ⟨i, h⟩ else 0
    map_add' := fun x y => by ext i; by_cases hi : 0 < e i <;> simp [hi]
    map_smul' := fun c x => by ext i; by_cases hi : 0 < e i <;> simp [hi]
  }

theorem form_pos_on_positive_support (e : ι → ℝ) (x : Pos e → ℂ) (hx : x ≠ 0) :
    0 < form e (posIncl e x) := by
  classical
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
    by_contra! h
    exact hx (funext h)
  apply Finset.sum_pos' ?_ ⟨i.val, Finset.mem_univ _, ?_⟩
  · intro j _
    by_cases hj : 0 < e j
    · exact mul_nonneg hj.le (Complex.normSq_nonneg _)
    · have he : posIncl e x j = 0 := by simp [posIncl, hj]
      simp [he]
  · have he : posIncl e x i.val = x i := by simp [posIncl, i.prop]
    rw [he]
    exact mul_pos i.prop (Complex.normSq_pos.mpr hi)

theorem positive_card_le_of_form_le {e : ι → ℝ} {f : κ → ℝ}
    (T : (ι → ℂ) →ₗ[ℂ] (κ → ℂ)) (hT : ∀ x, form e x ≤ form f (T x)) :
    Nat.card (Pos e) ≤ Nat.card (Pos f) := by
  classical
  let S := (posProj f).comp (T.comp (posIncl e))
  have hS : Function.Injective S := by
    apply (LinearMap.ker_eq_bot).mp
    rw [Submodule.eq_bot_iff]
    intro x hx
    by_contra hne
    have hp := form_pos_on_positive_support e x hne
    have hz : posProj f (T (posIncl e x)) = 0 := hx
    have hn := form_nonpos_of_proj_zero f _ hz
    exact (not_lt_of_ge ((hT _).trans hn)) hp
  simpa [Module.finrank_fintype_fun_eq_card, Nat.card_eq_fintype_card] using
    (LinearMap.finrank_le_finrank_of_injective hS)

theorem positive_card_le {e : ι → ℝ} {f : κ → ℝ}
    (T : (ι → ℂ) →ₗ[ℂ] (κ → ℂ)) (hT : ∀ x, form f (T x) = form e x) :
    Nat.card (Pos e) ≤ Nat.card (Pos f) :=
  positive_card_le_of_form_le T (fun x => (hT x).ge)

theorem positive_card_eq_of_equiv {e : ι → ℝ} {f : κ → ℝ}
    (T : (ι → ℂ) ≃ₗ[ℂ] (κ → ℂ)) (hT : ∀ x, form f (T x) = form e x) :
    Nat.card (Pos e) = Nat.card (Pos f) := by
  refine le_antisymm (positive_card_le T.toLinearMap hT) (positive_card_le T.symm.toLinearMap ?_)
  intro x
  simpa using (hT (T.symm x)).symm

#print axioms positive_card_le_of_form_le
#print axioms positive_card_le
#print axioms positive_card_eq_of_equiv
end PlatypusInertiaDiagonal
end

/- PlatypusInertiaHermitian -/
section
namespace PlatypusInertiaHermitian
open Matrix PlatypusSpectralEffects PlatypusInertiaDiagonal
open scoped BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem quad_dot (A : Matrix ι ι ℂ) (x : ι → ℂ) :
    quad A x = (star x) ⬝ᵥ (A *ᵥ x) := by
  simp [quad, dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]

omit [DecidableEq ι] in
theorem quad_sandwich (A S : Matrix ι ι ℂ) (x : ι → ℂ) :
    quad (Sᴴ * A * S) x = quad A (S *ᵥ x) := by
  rw [quad_dot, quad_dot, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, ← Matrix.star_mulVec]

theorem quad_diagonal (e : ι → ℝ) (x : ι → ℂ) :
    (quad (Matrix.diagonal (fun i => (e i : ℂ))) x).re = form e x := by
  rw [quad_dot]
  unfold dotProduct form
  simp only [Matrix.mulVec_diagonal]
  change Complex.reAddGroupHom (∑ i, _) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  change (((starRingEnd ℂ) (x i)) * ((e i : ℂ) * x i)).re = _
  rw [show ((starRingEnd ℂ) (x i)) * ((e i : ℂ) * x i) =
      (e i : ℂ) * (x i * (starRingEnd ℂ) (x i)) by ring, Complex.mul_conj]
  simp [Complex.mul_re]

noncomputable def vecEquiv (A B : Matrix ι ι ℂ) (hAB : A * B = 1) (hBA : B * A = 1) :
    (ι → ℂ) ≃ₗ[ℂ] (ι → ℂ) where
  __ := A.mulVecLin
  invFun x := B *ᵥ x
  left_inv x := by change B *ᵥ (A *ᵥ x) = x; rw [Matrix.mulVec_mulVec, hBA, Matrix.one_mulVec]
  right_inv x := by change A *ᵥ (B *ᵥ x) = x; rw [Matrix.mulVec_mulVec, hAB, Matrix.one_mulVec]

noncomputable def coordinates {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    (ι → ℂ) ≃ₗ[ℂ] (ι → ℂ) :=
  vecEquiv (hA.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ hA.eigenvectorUnitary
    (by simpa only [Unitary.coe_star, Matrix.star_eq_conjTranspose] using
      Unitary.coe_star_mul_self hA.eigenvectorUnitary)
    (by simpa only [Unitary.coe_star, Matrix.star_eq_conjTranspose] using
      Unitary.coe_mul_star_self hA.eigenvectorUnitary)

theorem form_coordinates {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (x : ι → ℂ) :
    form hA.eigenvalues (coordinates hA x) = (quad A x).re := by
  let U : Matrix ι ι ℂ := hA.eigenvectorUnitary
  let D : Matrix ι ι ℂ := Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ))
  have hAd : A = U * D * Uᴴ := by
    simpa only [U, D, Unitary.conjStarAlgAut_apply, Unitary.coe_star, Matrix.star_eq_conjTranspose,
      Function.comp_def, RCLike.ofReal_eq_complex_ofReal] using hA.spectral_theorem
  calc
    _ = (quad D (Uᴴ *ᵥ x)).re := (quad_diagonal hA.eigenvalues _).symm
    _ = (quad ((Uᴴ)ᴴ * D * Uᴴ) x).re := congrArg Complex.re (quad_sandwich D Uᴴ x).symm
    _ = _ := by rw [Matrix.conjTranspose_conjTranspose, ← hAd]

/-- Hermitian congruence by an invertible complex matrix preserves the
number of strictly positive eigenvalues, even in the singular case. -/
theorem inertia_positive_card {A B : Matrix ι ι ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (S T : Matrix ι ι ℂ)
    (hST : S * T = 1) (hTS : T * S = 1) (hAB : A = Sᴴ * B * S) :
    Nat.card (Pos hA.eigenvalues) = Nat.card (Pos hB.eigenvalues) := by
  let E := (coordinates hA).symm.trans ((vecEquiv S T hST hTS).trans (coordinates hB))
  apply positive_card_eq_of_equiv E
  intro x
  let y := (coordinates hA).symm x
  change form hB.eigenvalues (coordinates hB (S *ᵥ y)) = form hA.eigenvalues x
  rw [form_coordinates, ← quad_sandwich, ← hAB, ← form_coordinates hA]
  simp [y]

/-- Pointwise quadratic-form order implies monotonicity of the positive
spectral count, even in the presence of a kernel. -/
theorem positive_card_mono {A B : Matrix ι ι ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hAB : ∀ x, (quad A x).re ≤ (quad B x).re) :
    Nat.card (Pos hA.eigenvalues) ≤ Nat.card (Pos hB.eigenvalues) := by
  let E := (coordinates hA).symm.trans (coordinates hB)
  apply positive_card_le_of_form_le E.toLinearMap
  intro x
  let y := (coordinates hA).symm x
  change form hA.eigenvalues x ≤ form hB.eigenvalues (coordinates hB y)
  rw [form_coordinates hB]
  simpa [← form_coordinates hA y, y] using hAB y

#print axioms positive_card_mono
#print axioms quad_sandwich
#print axioms form_coordinates
#print axioms inertia_positive_card
end PlatypusInertiaHermitian
end

/- PlatypusInertiaLayerCake -/
section
namespace PlatypusInertiaLayerCake
open Matrix PlatypusSpectralEffects PlatypusInertiaDiagonal PlatypusInertiaHermitian
open Set MeasureTheory
open scoped BigOperators ENNReal

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
theorem shifted_hermitian {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (t : ℝ) :
    (A - (t : ℂ) • 1).IsHermitian := by
  exact hA.sub (Matrix.isHermitian_one.smul (by change star (t : ℂ) = _; simp))

theorem shifted_inertia {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (t : ℝ) :
    Nat.card (Pos (shifted_hermitian hA t).eigenvalues) =
      Nat.card (Pos (fun i => hA.eigenvalues i - t)) := by
  let U : Matrix ι ι ℂ := hA.eigenvectorUnitary
  let D : Matrix ι ι ℂ := Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ))
  let D' : Matrix ι ι ℂ := Matrix.diagonal (fun i => ((hA.eigenvalues i - t : ℝ) : ℂ))
  have hAd : A = U * D * Uᴴ := by
    simpa only [U, D, Unitary.conjStarAlgAut_apply, Unitary.coe_star, Matrix.star_eq_conjTranspose,
      Function.comp_def, RCLike.ofReal_eq_complex_ofReal] using hA.spectral_theorem
  have hUU : U * Uᴴ = 1 := by
    simpa only [U, Unitary.coe_star, Matrix.star_eq_conjTranspose] using
      Unitary.coe_mul_star_self hA.eigenvectorUnitary
  have hDD : D' = D - (t : ℂ) • 1 := by
    ext i j
    by_cases hij : i = j
    · subst j; simp [D', D]
    · simp [D', D, hij]
  have hshift : A - (t : ℂ) • 1 = U * D' * Uᴴ := by
    rw [hDD, mul_sub, sub_mul, ← hAd, Matrix.mul_smul, mul_one, Matrix.smul_mul, hUU]
  let H := shifted_hermitian hA t
  let E := (coordinates H).symm.trans (coordinates hA)
  apply positive_card_eq_of_equiv E
  intro x
  let y := (coordinates H).symm x
  change form (fun i => hA.eigenvalues i - t) (Uᴴ *ᵥ y) = form H.eigenvalues x
  calc
    _ = (quad D' (Uᴴ *ᵥ y)).re := (quad_diagonal _ _).symm
    _ = (quad ((Uᴴ)ᴴ * D' * Uᴴ) y).re := congrArg Complex.re (quad_sandwich D' Uᴴ y).symm
    _ = (quad (A - (t : ℂ) • 1) y).re := by rw [Matrix.conjTranspose_conjTranspose, ← hshift]
    _ = _ := by rw [← form_coordinates H]; simp [y]

omit [DecidableEq ι] in
theorem threshold_eq_card (e : ι → ℝ) {t : ℝ} (ht : 0 < t) :
    PlatypusLayerCakeIntegral.thresholdCount e 0 t =
      (Nat.card (Pos (fun i => e i - t)) : ℝ≥0∞) := by
  classical
  unfold PlatypusLayerCakeIntegral.thresholdCount
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_eq_sum_ones, Nat.cast_sum,
    Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  simp [Set.indicator, ht, sub_pos]

/-- Girardi's second layer-cake lemma: integrate the actual inertia of
the shifted matrices, rather than imposing a chosen eigenvalue labeling. -/
theorem shifted_inertia_lintegral {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    (∫⁻ t : ℝ, if 0 < t then (Nat.card (Pos (shifted_hermitian hA t).eigenvalues) : ℝ≥0∞)
      else 0) = ENNReal.ofReal (PlatypusTestingCurve.posTrace hA.eigenvalues) := by
  have h := PlatypusSpectralMeasure.threshold_lintegral hA.eigenvalues 0
  have heq : (fun t : ℝ => if 0 < t then
      (Nat.card (Pos (shifted_hermitian hA t).eigenvalues) : ℝ≥0∞) else 0) =
      PlatypusLayerCakeIntegral.thresholdCount hA.eigenvalues 0 := by
    funext t
    by_cases ht : 0 < t
    · rw [ite_eq_left ht, shifted_inertia, threshold_eq_card _ ht]
    · simp [ht, PlatypusLayerCakeIntegral.thresholdCount, Set.indicator]
  rw [heq, h]
  unfold PlatypusLayerCakeFinite.shifted
  simp only [sub_zero]

#print axioms shifted_inertia
#print axioms shifted_inertia_lintegral
end PlatypusInertiaLayerCake
end

/- PlatypusInertiaResolvent -/
section
namespace PlatypusInertiaResolvent
open Matrix PlatypusInertiaDiagonal PlatypusInertiaHermitian PlatypusInertiaLayerCake
open MeasureTheory
open scoped ENNReal ComplexOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

abbrev CMat (ι : Type*) := Matrix ι ι ℂ

omit [Fintype ι] [DecidableEq ι] in
theorem smul_hermitian {A : CMat ι} (hA : A.IsHermitian) (c : ℝ) :
    ((c : ℂ) • A).IsHermitian :=
  hA.smul (by change star (c : ℂ) = _; simp)

theorem inertia_pos_smul {A : CMat ι} (hA : A.IsHermitian) {c : ℝ} (hc : 0 < c) :
    Nat.card (Pos (smul_hermitian hA c).eigenvalues) = Nat.card (Pos hA.eigenvalues) := by
  let r : ℂ := (Real.sqrt c : ℂ)
  have hr : r ≠ 0 := by
    dsimp [r]
    exact_mod_cast (Real.sqrt_pos.2 hc).ne'
  have hrs : r * r = (c : ℂ) := by
    dsimp [r]
    exact_mod_cast (show Real.sqrt c * Real.sqrt c = c by rw [← pow_two, Real.sq_sqrt hc.le])
  have hstar : star r = r := by simp [r]
  let S : CMat ι := r • 1
  let T : CMat ι := r⁻¹ • 1
  have hST : S * T = 1 := by
    simp [S, T, smul_smul, hr]
  have hTS : T * S = 1 := by
    simp [S, T, smul_smul, hr]
  refine inertia_positive_card (smul_hermitian hA c) hA S T hST hTS ?_
  simp [S, Matrix.conjTranspose_smul, hstar, smul_smul, hrs]

noncomputable def pencil (A C : CMat ι) (t : ℝ) := ((t⁻¹ : ℝ) : ℂ) • A - C

omit [Fintype ι] [DecidableEq ι] in
theorem pencil_hermitian {A C : CMat ι} (hA : A.IsHermitian) (hC : C.IsHermitian)
    (t : ℝ) : (pencil A C t).IsHermitian :=
  (smul_hermitian hA t⁻¹).sub hC

theorem whiten_pencil {A C R S : CMat ι} (hC : C = Rᴴ * R) (hSR : S * R = 1) (t : ℝ) :
    pencil A C t = Rᴴ * pencil (Sᴴ * A * S) 1 t * R := by
  have hh := congrArg Matrix.conjTranspose hSR
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_one] at hh
  have hc : Rᴴ * (Sᴴ * A * S) * R = A := by
    calc
      _ = (Rᴴ * Sᴴ) * A * (S * R) := by simp only [mul_assoc]
      _ = _ := by simp [hh, hSR]
  rw [pencil, pencil, mul_sub, sub_mul, Matrix.mul_smul, Matrix.smul_mul, hc,
    mul_one, ← hC]

omit [Fintype ι] in
theorem pencil_eq_scaled_shift (A : CMat ι) {t : ℝ} (ht : 0 < t) :
    pencil A 1 t = ((t⁻¹ : ℝ) : ℂ) • (A - (t : ℂ) • 1) := by
  have hn : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  simp only [pencil, smul_sub, smul_smul, Complex.ofReal_inv, inv_mul_cancel₀ hn, one_smul]

theorem whiten_inertia {A C R S : CMat ι}
    (hA : A.PosSemidef) (hC : C.IsHermitian) (hfac : C = Rᴴ * R)
    (hRS : R * S = 1) (hSR : S * R = 1) {t : ℝ} (ht : 0 < t) :
    Nat.card (Pos (pencil_hermitian hA.isHermitian hC t).eigenvalues) =
      Nat.card (Pos (shifted_hermitian (hA.conjTranspose_mul_mul_same S).isHermitian t).eigenvalues) := by
  let B := Sᴴ * A * S
  have hB : B.IsHermitian := (hA.conjTranspose_mul_mul_same S).isHermitian
  have hp : (pencil B 1 t).IsHermitian := pencil_hermitian hB Matrix.isHermitian_one t
  refine (inertia_positive_card (pencil_hermitian hA.isHermitian hC t) hp
    R S hRS hSR (whiten_pencil hfac hSR t)).trans ?_
  let H := shifted_hermitian hB t
  have he := inertia_pos_smul H (inv_pos.mpr ht)
  have hh := pencil_eq_scaled_shift B ht
  -- The projection is independent of the chosen proof of Hermiticity.
  exact (inertia_positive_card hp (smul_hermitian H t⁻¹)
    1 1 (by simp) (by simp) (by simpa using hh)).trans he

omit [DecidableEq ι] in
theorem trace_whiten (A S : CMat ι) :
    (Sᴴ * A * S).trace = (A * (S * Sᴴ)).trace := by
  rw [mul_assoc, Matrix.trace_mul_comm Sᴴ, mul_assoc]

/-- Girardi's first inertia integral, parameterized by an explicit
invertible factor of C. The trace uses the factorization's inverse. -/
theorem whitened_lintegral {A C R S : CMat ι}
    (hA : A.PosSemidef) (hC : C.IsHermitian) (hfac : C = Rᴴ * R)
    (hRS : R * S = 1) (hSR : S * R = 1) :
    (∫⁻ t : ℝ, if 0 < t then
      (Nat.card (Pos (pencil_hermitian hA.isHermitian hC t).eigenvalues) : ℝ≥0∞) else 0) =
      ENNReal.ofReal ((A * (S * Sᴴ)).trace.re) := by
  classical
  let B := Sᴴ * A * S
  have hB : B.PosSemidef := hA.conjTranspose_mul_mul_same S
  have hh := shifted_inertia_lintegral hB.isHermitian
  have heq : (fun t : ℝ => if 0 < t then
      (Nat.card (Pos (pencil_hermitian hA.isHermitian hC t).eigenvalues) : ℝ≥0∞) else 0) =
    (fun t : ℝ => if 0 < t then
      (Nat.card (Pos (shifted_hermitian hB.isHermitian t).eigenvalues) : ℝ≥0∞) else 0) := by
    funext t
    by_cases ht : 0 < t
    · simp only [ht, ite_true, whiten_inertia hA hC hfac hRS hSR ht]
    · simp [ht]
  rw [heq, hh, ← trace_whiten]
  change _ = ENNReal.ofReal B.trace.re
  rw [hB.isHermitian.trace_eq_sum_eigenvalues]
  unfold PlatypusTestingCurve.posTrace
  congr 1
  change _ = Complex.reAddGroupHom (∑ i, _)
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [max_eq_right (hB.eigenvalues_nonneg i)]
  rfl

theorem factor_posDef {C : CMat ι} (hC : C.PosDef) :
    ∃ R S : CMat ι, C = Rᴴ * R ∧ R * S = 1 ∧ S * R = 1 := by
  let U : CMat ι := hC.isHermitian.eigenvectorUnitary
  let d : ι → ℂ := fun i => (Real.sqrt (hC.isHermitian.eigenvalues i) : ℂ)
  let D := Matrix.diagonal d
  let E := Matrix.diagonal (fun i => (d i)⁻¹)
  have hd0 (i : ι) : d i ≠ 0 := by
    dsimp [d]
    exact_mod_cast (Real.sqrt_pos.2 (hC.eigenvalues_pos i)).ne'
  have hDE : D * E = 1 := by
    simp [D, E, hd0]
  have hED : E * D = 1 := by
    simp [D, E, hd0]
  have hD : Dᴴ = D := by
    rw [Matrix.diagonal_conjTranspose]
    congr 1
    funext i
    simp [d]
  have hDsq : D * D = Matrix.diagonal (fun i => (hC.isHermitian.eigenvalues i : ℂ)) := by
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    dsimp [d]
    exact_mod_cast (show Real.sqrt (hC.isHermitian.eigenvalues i) *
      Real.sqrt (hC.isHermitian.eigenvalues i) = hC.isHermitian.eigenvalues i by
        rw [← pow_two, Real.sq_sqrt (hC.eigenvalues_pos i).le])
  have hU : Uᴴ * U = 1 := by
    simpa only [U, Unitary.coe_star, Matrix.star_eq_conjTranspose] using
      Unitary.coe_star_mul_self hC.isHermitian.eigenvectorUnitary
  have hU' : U * Uᴴ = 1 := by
    simpa only [U, Unitary.coe_star, Matrix.star_eq_conjTranspose] using
      Unitary.coe_mul_star_self hC.isHermitian.eigenvectorUnitary
  refine ⟨D * Uᴴ, U * E, ?_, ?_, ?_⟩
  · rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hD]
    have hm : U * D * (D * Uᴴ) = U * (D * D) * Uᴴ := by simp only [mul_assoc]
    rw [hm, hDsq]
    simpa only [U, Unitary.conjStarAlgAut_apply, Unitary.coe_star, Matrix.star_eq_conjTranspose,
      Function.comp_def, RCLike.ofReal_eq_complex_ofReal] using hC.isHermitian.spectral_theorem
  · rw [mul_assoc, ← mul_assoc Uᴴ U E, hU, one_mul, hDE]
  · rw [mul_assoc, ← mul_assoc E D Uᴴ, hED, one_mul, hU']

theorem factor_inverse {C R S : CMat ι} (hfac : C = Rᴴ * R) (hRS : R * S = 1) :
    C⁻¹ = S * Sᴴ := by
  apply Matrix.inv_eq_right_inv
  have hadj := congrArg Matrix.conjTranspose hRS
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_one] at hadj
  rw [hfac, mul_assoc, ← mul_assoc R S Sᴴ, hRS, one_mul]
  exact mul_eq_one_comm.mp hadj

/-- Girardi's first lemma in nonnegative integral form, with no
factorization or eigenbasis hypotheses in the statement. -/
theorem inertia_resolvent {A C : CMat ι} (hA : A.PosSemidef) (hC : C.PosDef) :
    (∫⁻ t : ℝ, if 0 < t then
      (Nat.card (Pos (pencil_hermitian hA.isHermitian hC.isHermitian t).eigenvalues) : ℝ≥0∞) else 0) =
      ENNReal.ofReal ((A * C⁻¹).trace.re) := by
  obtain ⟨R, S, hf, hrs, hsr⟩ := factor_posDef hC
  rw [factor_inverse hf hrs]
  exact whitened_lintegral hA hC.isHermitian hf hrs hsr

#print axioms factor_posDef
#print axioms inertia_resolvent
#print axioms inertia_pos_smul
#print axioms whiten_inertia
#print axioms whitened_lintegral
end PlatypusInertiaResolvent
end

/- PlatypusFrenkelMajorant -/
section
namespace PlatypusFrenkelMajorant
open Matrix PlatypusSpectralEffects PlatypusInertiaDiagonal PlatypusInertiaHermitian
open PlatypusInertiaLayerCake PlatypusInertiaResolvent MeasureTheory
open scoped ENNReal ComplexOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem quad_sub (A B : CMat ι) (x : ι → ℂ) : quad (A - B) x = quad A x - quad B x := by
  simp only [quad_dot, Matrix.sub_mulVec, dotProduct_sub]

omit [DecidableEq ι] in
theorem quad_nonneg_psd {A : CMat ι} (hA : A.PosSemidef) (x : ι → ℂ) :
    0 ≤ (quad A x).re := by
  rw [quad_dot]
  exact (Complex.nonneg_iff.mp (hA.dotProduct_mulVec_nonneg x)).1

noncomputable def shiftedCount {A C : CMat ι} (hA : A.IsHermitian) (hC : C.IsHermitian)
    (t s : ℝ) : ℝ≥0∞ :=
  Nat.card (Pos (shifted_hermitian (pencil_hermitian hA hC t) s).eigenvalues)

theorem count_majorant_mono {A C : CMat ι} (hA : A.IsHermitian) (hC : C.IsHermitian)
    (c t s : ℝ) (hc : ((c : ℂ) • 1 - C).PosSemidef) :
    shiftedCount hA (smul_hermitian Matrix.isHermitian_one c) t s ≤ shiftedCount hA hC t s := by
  unfold shiftedCount
  apply Nat.cast_le.mpr
  apply positive_card_mono
  intro x
  simp only [pencil, quad_sub, Complex.sub_re]
  have hh := quad_nonneg_psd hc x
  rw [quad_sub, Complex.sub_re] at hh
  linarith

noncomputable def majorantDifference {A C : CMat ι} (hA : A.IsHermitian)
    (hC : C.IsHermitian) (c t s : ℝ) : ℝ≥0∞ :=
  if 0 < t ∧ 0 < s then shiftedCount hA hC t s -
    shiftedCount hA (smul_hermitian Matrix.isHermitian_one c) t s else 0

/-- This changes integration order for the pointwise nonnegative common-
majorant integrand, with joint measurability made an explicit premise. -/
theorem majorant_tonelli {A C : CMat ι} (hA : A.IsHermitian) (hC : C.IsHermitian) (c : ℝ)
    (hm : AEMeasurable (Function.uncurry (majorantDifference hA hC c))
      ((volume : Measure ℝ).prod volume)) :
    (∫⁻ t, ∫⁻ s, majorantDifference hA hC c t s) =
      ∫⁻ s, ∫⁻ t, majorantDifference hA hC c t s :=
  lintegral_lintegral_swap hm

#print axioms count_majorant_mono
#print axioms majorant_tonelli
end PlatypusFrenkelMajorant
end

/- PlatypusFrenkelMeasurable -/
section
namespace PlatypusFrenkelMeasurable
open Set Matrix MeasureTheory PlatypusSpectralEffects PlatypusInertiaDiagonal PlatypusInertiaHermitian
open PlatypusInertiaLayerCake PlatypusInertiaResolvent PlatypusFrenkelMajorant
open scoped ENNReal ComplexOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem quad_real_smul (A : CMat ι) (r : ℝ) (x : ι → ℂ) :
    (quad ((r : ℂ) • A) x).re = r * (quad A x).re := by
  simp [quad_dot, Matrix.smul_mulVec, dotProduct_smul, Complex.mul_re]

noncomputable def shiftNat {A C : CMat ι} (hA : A.IsHermitian) (hC : C.IsHermitian)
    (t s : ℝ) : ℕ :=
  Nat.card (Pos (shifted_hermitian (pencil_hermitian hA hC t) s).eigenvalues)

theorem shiftNat_le_card {A C : CMat ι} (hA : A.IsHermitian) (hC : C.IsHermitian) (t s : ℝ) :
    shiftNat hA hC t s ≤ Fintype.card ι := by
  classical
  unfold shiftNat
  rw [Nat.card_eq_fintype_card]
  exact Fintype.card_le_of_injective Subtype.val Subtype.val_injective

theorem shiftNat_t_antitone {A C : CMat ι} (hA : A.PosSemidef) (hC : C.IsHermitian) (s : ℝ) :
    AntitoneOn (fun t => shiftNat hA.isHermitian hC t s) (Ioi 0) := by
  intro t ht u _ htu
  unfold shiftNat
  apply positive_card_mono
  intro x
  simp only [pencil, quad_sub, Complex.sub_re, quad_real_smul]
  have hh := mul_le_mul_of_nonneg_right (inv_anti₀ ht htu) (quad_nonneg_psd hA x)
  linarith

noncomputable def extendT {A C : CMat ι} (hA : A.IsHermitian) (hC : C.IsHermitian)
    (t s : ℝ) : ℕ :=
  if 0 < t then shiftNat hA hC t s else Fintype.card ι

theorem extendT_section_measurable {A C : CMat ι} (hA : A.PosSemidef) (hC : C.IsHermitian)
    (s : ℝ) : Measurable (fun t => extendT hA.isHermitian hC t s) := by
  apply Antitone.measurable
  intro t u htu
  by_cases ht : 0 < t
  · have hu := lt_of_lt_of_le ht htu
    simpa [extendT, ht, hu] using shiftNat_t_antitone hA hC s ht hu htu
  · by_cases hu : 0 < u
    · simpa [extendT, ht, hu] using shiftNat_le_card hA.isHermitian hC u s
    · simp [extendT, ht, hu]

/-- Count above a strict threshold is constant for sufficiently small increases.
This holds at a threshold eigenvalue as well: zero shifted values are excluded. -/
theorem shiftNat_right_stable {A C : CMat ι} (hA : A.IsHermitian) (hC : C.IsHermitian)
    (t s : ℝ) : ∃ r > s, ∀ q ∈ Ioo s r, shiftNat hA hC t q = shiftNat hA hC t s := by
  classical
  let e := (pencil_hermitian hA hC t).eigenvalues
  let f : Finset ι := Finset.univ.filter (fun i => s < e i)
  by_cases hf : f.Nonempty
  · let r := (f.image e).min' (hf.image e)
    have hr' : r ∈ f.image e := Finset.min'_mem _ _
    obtain ⟨i, hi, hir⟩ := Finset.mem_image.mp hr'
    have hr : s < r := hir ▸ (Finset.mem_filter.mp hi).2
    refine ⟨r, hr, fun q hq => ?_⟩
    unfold shiftNat
    simp only [shifted_inertia (pencil_hermitian hA hC t)]
    apply Nat.card_congr
    exact Equiv.subtypeEquivRight (fun j => by
      simp only [sub_pos]
      exact ⟨fun h => hq.1.trans h, fun hs => hq.2.trans_le
        (Finset.min'_le _ _ (Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩, rfl⟩))⟩)
  · refine ⟨s+1, by linarith, fun q hq => ?_⟩
    unfold shiftNat
    simp only [shifted_inertia (pencil_hermitian hA hC t)]
    apply Nat.card_congr
    exact Equiv.subtypeEquivRight (fun j => by
      simp only [sub_pos]
      exact ⟨fun h => hq.1.trans h, fun hs => (hf ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩⟩).elim⟩)

theorem shiftNat_s_antitone {A C : CMat ι} (hA : A.IsHermitian) (hC : C.IsHermitian) (t : ℝ) :
    Antitone (shiftNat hA hC t) := by
  intro s q hsq
  unfold shiftNat
  simp only [shifted_inertia (pencil_hermitian hA hC t)]
  apply Nat.card_le_card_of_injective
      (fun i : Pos (fun i => (pencil_hermitian hA hC t).eigenvalues i - q) =>
        (⟨i.val, sub_pos.mpr (hsq.trans_lt (sub_pos.mp i.prop))⟩ :
          Pos (fun i => (pencil_hermitian hA hC t).eigenvalues i - s)))
  intro x y h
  apply Subtype.ext
  exact congrArg (fun z : Pos (fun i => (pencil_hermitian hA hC t).eigenvalues i - s) => z.val) h

theorem extendT_joint_measurable {A C : CMat ι} (hA : A.PosSemidef) (hC : C.IsHermitian) :
    Measurable (fun p : ℝ × ℝ => extendT hA.isHermitian hC p.1 p.2) := by
  apply measurable_of_Ici
  intro k
  have hchar : ((fun p : ℝ × ℝ => extendT hA.isHermitian hC p.1 p.2) ⁻¹' Ici k) =
      ⋃ q : ℚ, ((fun p : ℝ × ℝ => extendT hA.isHermitian hC p.1 (q : ℝ)) ⁻¹' Ici k) ∩
        (Prod.snd ⁻¹' Iio (q : ℝ)) := by
    ext p
    simp only [mem_preimage, mem_Ici, mem_iUnion, mem_inter_iff, mem_Iio]
    by_cases ht : 0 < p.1
    · simp only [extendT, ht, ite_true]
      constructor
      · intro hk
        obtain ⟨r, hr, hstable⟩ := shiftNat_right_stable hA.isHermitian hC p.1 p.2
        obtain ⟨q, hsq, hqr⟩ := exists_rat_btwn hr
        exact ⟨q, (hstable q ⟨hsq, hqr⟩).symm ▸ hk, hsq⟩
      · rintro ⟨q, hq, hsq⟩
        exact hq.trans (shiftNat_s_antitone hA.isHermitian hC p.1 hsq.le)
    · simp only [extendT, ht, ite_false]
      constructor
      · intro hk
        obtain ⟨q, hq⟩ := exists_rat_gt p.2
        exact ⟨q, hk, hq⟩
      · rintro ⟨_, hk, _⟩
        exact hk
  rw [hchar]
  exact MeasurableSet.iUnion fun q =>
    ((extendT_section_measurable hA hC q).comp measurable_fst measurableSet_Ici).inter
      (measurable_snd measurableSet_Iio)

/-- The actual Girardi common-majorant integrand is jointly measurable. -/
theorem majorant_measurable {A C : CMat ι} (hA : A.PosSemidef) (hC : C.IsHermitian) (c : ℝ) :
    Measurable (Function.uncurry (majorantDifference hA.isHermitian hC c)) := by
  classical
  let h1 := smul_hermitian (Matrix.isHermitian_one : (1 : CMat ι).IsHermitian) c
  have hm : MeasurableSet {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2} :=
    (measurableSet_Ioi.preimage measurable_fst).inter
      (measurableSet_Ioi.preimage measurable_snd)
  have hcast : Measurable (fun n : ℕ => (n : ℝ≥0∞)) := measurable_from_nat
  have hC' := hcast.comp (extendT_joint_measurable hA hC)
  have h1' := hcast.comp (extendT_joint_measurable hA h1)
  have hm' : Measurable (fun p : ℝ × ℝ => if 0 < p.1 ∧ 0 < p.2 then
      (extendT hA.isHermitian hC p.1 p.2 : ℝ≥0∞) -
      (extendT hA.isHermitian h1 p.1 p.2 : ℝ≥0∞) else 0) :=
    Measurable.ite hm (hC'.sub h1') measurable_const
  convert hm' using 1
  funext p
  by_cases hp : 0 < p.1 ∧ 0 < p.2
  · simp [Function.uncurry, majorantDifference, shiftedCount, extendT, shiftNat, hp]
  · simp [Function.uncurry, majorantDifference, hp]

theorem majorant_tonelli_exact {A C : CMat ι} (hA : A.PosSemidef) (hC : C.IsHermitian)
    (c : ℝ) : (∫⁻ t, ∫⁻ s, majorantDifference hA.isHermitian hC c t s) =
      ∫⁻ s, ∫⁻ t, majorantDifference hA.isHermitian hC c t s :=
  majorant_tonelli hA.isHermitian hC c (majorant_measurable hA hC c).aemeasurable

#print axioms majorant_tonelli_exact
#print axioms extendT_joint_measurable
#print axioms majorant_measurable
end PlatypusFrenkelMeasurable
end

/- PlatypusFrenkelFibers -/
section
namespace PlatypusFrenkelFibers
open Set MeasureTheory Matrix PlatypusInertiaResolvent PlatypusFrenkelMajorant PlatypusFrenkelMeasurable
open PlatypusInertiaLayerCake
open scoped ENNReal ComplexOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def sFiber {A C : CMat ι} (hA : A.IsHermitian) (hC : C.IsHermitian)
    (t s : ℝ) : ℝ≥0∞ :=
  if 0 < s then shiftedCount hA hC t s else 0

theorem sFiber_measurable {A C : CMat ι} (hA : A.IsHermitian) (hC : C.IsHermitian)
    (t : ℝ) : Measurable (sFiber hA hC t) := by
  have hm : Measurable (fun n : ℕ => (n : ℝ≥0∞)) := measurable_from_nat
  exact Measurable.ite measurableSet_Ioi
    (hm.comp (shiftNat_s_antitone hA hC t).measurable) measurable_const

theorem sFiber_int {A C : CMat ι} (hA : A.IsHermitian) (hC : C.IsHermitian) (t : ℝ) :
    (∫⁻ s, sFiber hA hC t s) =
      ENNReal.ofReal (PlatypusTestingCurve.posTrace (pencil_hermitian hA hC t).eigenvalues) :=
  shifted_inertia_lintegral (pencil_hermitian hA hC t)

theorem majorant_inner_s {A C : CMat ι} (hA : A.IsHermitian) (hC : C.IsHermitian)
    (c t : ℝ) (hc : ((c : ℂ) • 1 - C).PosSemidef) (ht : 0 < t) :
    (∫⁻ s, majorantDifference hA hC c t s) =
      ENNReal.ofReal (PlatypusTestingCurve.posTrace (pencil_hermitian hA hC t).eigenvalues) -
      ENNReal.ofReal (PlatypusTestingCurve.posTrace
        (pencil_hermitian hA (smul_hermitian Matrix.isHermitian_one c) t).eigenvalues) := by
  let h1 := smul_hermitian (Matrix.isHermitian_one : (1 : CMat ι).IsHermitian) c
  have heq (s : ℝ) : majorantDifference hA hC c t s = sFiber hA hC t s - sFiber hA h1 t s := by
    by_cases hs : 0 < s
    · simp [majorantDifference, sFiber, ht, hs]
    · simp [majorantDifference, sFiber, ht, hs]
  simp_rw [heq]
  rw [lintegral_sub (sFiber_measurable hA h1 t)]
  · rw [sFiber_int, sFiber_int]
  · rw [sFiber_int]; exact ENNReal.ofReal_ne_top
  · apply ae_of_all
    intro s
    by_cases hs : 0 < s
    · simpa [sFiber, hs] using count_majorant_mono hA hC c t s hc
    · simp [sFiber, hs]

noncomputable def tFiber {A C : CMat ι} (hA : A.IsHermitian) (hC : C.IsHermitian)
    (s t : ℝ) : ℝ≥0∞ :=
  if 0 < t then shiftedCount hA hC t s else 0

theorem tFiber_measurable {A C : CMat ι} (hA : A.PosSemidef) (hC : C.IsHermitian)
    (s : ℝ) : Measurable (tFiber hA.isHermitian hC s) := by
  have hcast : Measurable (fun n : ℕ => (n : ℝ≥0∞)) := measurable_from_nat
  have heq : tFiber hA.isHermitian hC s = fun t => if 0 < t then
      (extendT hA.isHermitian hC t s : ℝ≥0∞) else 0 := by
    funext t
    by_cases ht : 0 < t <;> simp [tFiber, shiftedCount, extendT, shiftNat, ht]
  rw [heq]
  exact Measurable.ite measurableSet_Ioi
    (hcast.comp (extendT_section_measurable hA hC s)) measurable_const

theorem shifted_cylinder {A C : CMat ι} (hA : A.IsHermitian)
    (hC : C.IsHermitian) (s t : ℝ) :
    tFiber hA hC s t =
      if 0 < t then (Nat.card (PlatypusInertiaDiagonal.Pos
        (pencil_hermitian hA (hC.add (smul_hermitian Matrix.isHermitian_one s)) t).eigenvalues)
          : ℝ≥0∞) else 0 := by
  unfold tFiber shiftedCount
  by_cases ht : 0 < t
  · simp only [ht, ite_true]
    have he : pencil A C t - (s : ℂ) • 1 = pencil A (C + (s : ℂ) • 1) t := by
      unfold pencil
      exact sub_sub _ _ _
    exact congrArg (fun n : ℕ => (n : ℝ≥0∞)) (PlatypusInertiaHermitian.inertia_positive_card (shifted_hermitian (pencil_hermitian hA hC t) s)
      (pencil_hermitian hA (hC.add (smul_hermitian Matrix.isHermitian_one s)) t)
      1 1 (by simp) (by simp) (by simpa using he))
  · simp [ht]

theorem tFiber_int {A C : CMat ι} (hA : A.PosSemidef) (hC : C.IsHermitian)
    (s : ℝ) (hCs : (C + (s : ℂ) • 1).PosDef) :
    (∫⁻ t, tFiber hA.isHermitian hC s t) =
      ENNReal.ofReal ((A * (C + (s : ℂ) • 1)⁻¹).trace.re) := by
  simp_rw [shifted_cylinder]
  exact inertia_resolvent hA hCs

theorem majorant_inner_t {A C : CMat ι} (hA : A.PosSemidef) (hC : C.IsHermitian)
    (c s : ℝ) (hc : ((c : ℂ) • 1 - C).PosSemidef) (hs : 0 < s)
    (hCs : (C + (s : ℂ) • 1).PosDef) (hcs : ((c : ℂ) • 1 + (s : ℂ) • (1 : CMat ι)).PosDef) :
    (∫⁻ t, majorantDifference hA.isHermitian hC c t s) =
      ENNReal.ofReal ((A * (C + (s : ℂ) • 1)⁻¹).trace.re) -
      ENNReal.ofReal ((A * (((c : ℂ) • 1 + (s : ℂ) • (1 : CMat ι))⁻¹)).trace.re) := by
  let h1 := smul_hermitian (Matrix.isHermitian_one : (1 : CMat ι).IsHermitian) c
  have heq (t : ℝ) : majorantDifference hA.isHermitian hC c t s =
      tFiber hA.isHermitian hC s t - tFiber hA.isHermitian h1 s t := by
    by_cases ht : 0 < t
    · simp [majorantDifference, tFiber, ht, hs]
    · simp [majorantDifference, tFiber, ht]
  simp_rw [heq]
  rw [lintegral_sub (tFiber_measurable hA h1 s)]
  · rw [tFiber_int hA hC s hCs, tFiber_int hA h1 s hcs]
  · rw [tFiber_int hA h1 s hcs]; exact ENNReal.ofReal_ne_top
  · apply ae_of_all
    intro t
    by_cases ht : 0 < t
    · simpa [tFiber, ht] using count_majorant_mono hA.isHermitian hC c t s hc
    · simp [tFiber, ht]

omit [Fintype ι] in
theorem posDef_scalar_identity {s : ℝ} (hs : 0 < s) :
    ((s : ℂ) • (1 : CMat ι)).PosDef := by
  have he : ((s : ℂ) • (1 : CMat ι)) = Matrix.diagonal (fun _ => (s : ℂ)) := by
    ext i j
    by_cases hij : i = j
    · subst j; simp
    · simp [hij]
  rw [he]
  exact Matrix.PosDef.diagonal (fun _ => (Complex.zero_lt_real.mpr hs))

/-- Girardi's equality of the two integrated nonnegative differences.
No measurability or integrability hypotheses are left for the inputs.
The identification with the trace logarithm is a separate analytic step. -/
theorem main_nonnegative_identity {A C : CMat ι}
    (hA : A.PosSemidef) (hC : C.PosSemidef) (c : ℝ) (hc0 : 0 ≤ c)
    (hc : ((c : ℂ) • 1 - C).PosSemidef) :
    (∫⁻ t : ℝ, if 0 < t then
      ENNReal.ofReal (PlatypusTestingCurve.posTrace
        (pencil_hermitian hA.isHermitian hC.isHermitian t).eigenvalues) -
      ENNReal.ofReal (PlatypusTestingCurve.posTrace
        (pencil_hermitian hA.isHermitian (smul_hermitian Matrix.isHermitian_one c) t).eigenvalues)
      else 0) =
    (∫⁻ s : ℝ, if 0 < s then
      ENNReal.ofReal ((A * (C + (s : ℂ) • 1)⁻¹).trace.re) -
      ENNReal.ofReal ((A * (((c : ℂ) • 1 + (s : ℂ) • (1 : CMat ι))⁻¹)).trace.re)
      else 0) := by
  trans (∫⁻ t, ∫⁻ s, majorantDifference hA.isHermitian hC.isHermitian c t s)
  · apply lintegral_congr
    intro t
    by_cases ht : 0 < t
    · simpa [ht] using (majorant_inner_s hA.isHermitian hC.isHermitian c t hc ht).symm
    · simp [majorantDifference, ht]
  rw [majorant_tonelli_exact hA hC.isHermitian c]
  apply lintegral_congr
  intro s
  by_cases hs : 0 < s
  · have hcs : ((c : ℂ) • 1 + (s : ℂ) • (1 : CMat ι)).PosDef := by
      rw [← add_smul, ← Complex.ofReal_add]
      exact posDef_scalar_identity (add_pos_of_nonneg_of_pos hc0 hs)
    simpa [hs] using majorant_inner_t hA hC.isHermitian c s hc hs
      (Matrix.PosDef.posSemidef_add hC (posDef_scalar_identity hs)) hcs
  · simp [majorantDifference, hs]

#print axioms main_nonnegative_identity
#print axioms majorant_inner_t
#print axioms majorant_inner_s
#print axioms tFiber_int
end PlatypusFrenkelFibers
end

/- PlatypusScalarResolvent -/
section
namespace PlatypusScalarResolvent
open MeasureTheory Set Filter
open scoped Topology

noncomputable def primitive (a c s : ℝ) := Real.log (s + a) - Real.log (s + c)

theorem primitive_derivative {a c : ℝ} (ha : 0 < a) (hac : a ≤ c) {s : ℝ}
    (hs : s ∈ Ici 0) :
    HasDerivAt (primitive a c) ((s+a)⁻¹ - (s+c)⁻¹) s := by
  have hsa : 0 < s + a := add_pos_of_nonneg_of_pos hs ha
  have hsc : 0 < s + c := add_pos_of_nonneg_of_pos hs (ha.trans_le hac)
  unfold primitive
  exact (((hasDerivAt_id s).add_const a).log hsa.ne').sub
    (((hasDerivAt_id s).add_const c).log hsc.ne') |>.congr_deriv (by simp [div_eq_mul_inv])

theorem primitive_limit {a c : ℝ} (ha : 0 < a) (hac : a ≤ c) :
    Tendsto (primitive a c) atTop (𝓝 0) := by
  have htop : Tendsto (fun s : ℝ => s + c) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_id
  have hdiv : Tendsto (fun s : ℝ => (a-c)/(s+c)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop htop
  have hlog := (Real.continuousAt_log (show (1:ℝ) ≠ 0 by norm_num)).tendsto.comp
    (show Tendsto (fun s : ℝ => 1+(a-c)/(s+c)) atTop (𝓝 1) from
      by simpa only [add_zero] using tendsto_const_nhds.add hdiv)
  simp only [Real.log_one] at hlog
  refine hlog.congr' ?_
  filter_upwards [eventually_ge_atTop (0:ℝ)] with s hs
  have hsa : 0 < s + a := add_pos_of_nonneg_of_pos hs ha
  have hsc : 0 < s + c := add_pos_of_nonneg_of_pos hs (ha.trans_le hac)
  have he : 1 + (a-c)/(s+c) = (s+a)/(s+c) := by field_simp; ring
  change Real.log (1 + (a-c)/(s+c)) = primitive a c s
  rw [he, Real.log_div hsa.ne' hsc.ne']
  rfl

theorem integral_resolvent_difference {a c : ℝ} (ha : 0 < a) (hac : a ≤ c) :
    (∫ s in Ioi (0:ℝ), (s+a)⁻¹ - (s+c)⁻¹) = Real.log c - Real.log a := by
  have hd := fun s (hs : s ∈ Ici (0:ℝ)) => primitive_derivative ha hac hs
  have hp (s : ℝ) (hs : s ∈ Ioi (0:ℝ)) : 0 ≤ (s+a)⁻¹ - (s+c)⁻¹ :=
    sub_nonneg.mpr (inv_anti₀ (add_pos hs ha) (add_le_add_right hac s))
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hd hp (primitive_limit ha hac)]
  simp [primitive]

theorem integrable_resolvent_difference {a c : ℝ} (ha : 0 < a) (hac : a ≤ c) :
    IntegrableOn (fun s : ℝ => (s+a)⁻¹ - (s+c)⁻¹) (Ioi (0:ℝ)) := by
  apply integrableOn_Ioi_deriv_of_nonneg'
    (fun s (hs : s ∈ Ici (0:ℝ)) => primitive_derivative ha hac hs) ?_ (primitive_limit ha hac)
  intro s hs
  exact sub_nonneg.mpr (inv_anti₀ (add_pos hs ha) (add_le_add_right hac s))

#print axioms integral_resolvent_difference
end PlatypusScalarResolvent
end

/- PlatypusMatrixLogWeights -/
section
namespace PlatypusMatrixLogWeights
open Matrix PlatypusSpectralEffects PlatypusUnitaryTesting PlatypusInertiaHermitian
open scoped BigOperators ComplexOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def spectralMatrix {C : Matrix ι ι ℂ} (hC : C.IsHermitian) (f : ℝ → ℝ) :
    Matrix ι ι ℂ :=
  expansion hC.eigenvectorUnitary (fun i => f (hC.eigenvalues i))

noncomputable def spectralWeight (A : Matrix ι ι ℂ) {C : Matrix ι ι ℂ}
    (hC : C.IsHermitian) (i : ι) : ℝ :=
  (quad A (Col hC.eigenvectorUnitary i)).re

omit [DecidableEq ι] in
theorem pairing_trace (H A : Matrix ι ι ℂ) : pairing H A = (H * A).trace.re := rfl

theorem trace_spectralMatrix (A : Matrix ι ι ℂ) {C : Matrix ι ι ℂ}
    (hC : C.IsHermitian) (f : ℝ → ℝ) :
    (A * spectralMatrix hC f).trace.re =
      ∑ i, f (hC.eigenvalues i) * spectralWeight A hC i := by
  rw [Matrix.trace_mul_comm, ← pairing_trace]
  exact projector_pairing (fun i => f (hC.eigenvalues i))
    (Col hC.eigenvectorUnitary) A

theorem spectralWeight_nonneg {A C : Matrix ι ι ℂ} (hA : A.PosSemidef)
    (hC : C.IsHermitian) (i : ι) : 0 ≤ spectralWeight A hC i :=
  PlatypusFrenkelMajorant.quad_nonneg_psd hA _

theorem spectralMatrix_id {C : Matrix ι ι ℂ} (hC : C.IsHermitian) :
    spectralMatrix hC id = C := by
  unfold spectralMatrix
  rw [expansion_eq_conjugate]
  simpa only [id_eq, Unitary.conjStarAlgAut_apply, Unitary.coe_star, Matrix.star_eq_conjTranspose,
    Function.comp_def, RCLike.ofReal_eq_complex_ofReal] using hC.spectral_theorem.symm

theorem spectralMatrix_const {C : Matrix ι ι ℂ} (hC : C.IsHermitian) (s : ℝ) :
    spectralMatrix hC (fun _ => s) = (s : ℂ) • 1 := by
  unfold spectralMatrix
  rw [expansion_eq_conjugate]
  have hDiag : Matrix.diagonal (fun _ : ι => (s : ℂ)) = (s : ℂ) • (1 : Matrix ι ι ℂ) := by
    ext i j
    by_cases hij : i = j
    · subst j; simp
    · simp [hij]
  have hU := Unitary.coe_mul_star_self hC.eigenvectorUnitary
  rw [Unitary.coe_star, Matrix.star_eq_conjTranspose] at hU
  rw [hDiag, Matrix.mul_smul, mul_one, Matrix.smul_mul, hU]

theorem spectralMatrix_add {C : Matrix ι ι ℂ} (hC : C.IsHermitian) (f g : ℝ → ℝ) :
    spectralMatrix hC (fun x => f x + g x) = spectralMatrix hC f + spectralMatrix hC g := by
  ext i j
  simp only [spectralMatrix, expansion, Matrix.add_apply, Complex.ofReal_add, add_mul, Finset.sum_add_distrib]

theorem spectralMatrix_mul {C : Matrix ι ι ℂ} (hC : C.IsHermitian) (f g : ℝ → ℝ) :
    spectralMatrix hC f * spectralMatrix hC g = spectralMatrix hC (fun x => f x * g x) := by
  let U : Matrix ι ι ℂ := hC.eigenvectorUnitary
  let D (l : ℝ → ℝ) : Matrix ι ι ℂ := Matrix.diagonal (fun i => (l (hC.eigenvalues i) : ℂ))
  have hU : Uᴴ * U = 1 := by
    simpa only [U, Unitary.coe_star, Matrix.star_eq_conjTranspose] using
      Unitary.coe_star_mul_self hC.eigenvectorUnitary
  have he (l : ℝ → ℝ) : spectralMatrix hC l = U * D l * Uᴴ :=
    expansion_eq_conjugate U _
  simp only [he]
  calc
    _ = U * (D f * (Uᴴ * U) * D g) * Uᴴ := by simp only [mul_assoc]
    _ = _ := by simp [D, hU, ← Complex.ofReal_mul]

theorem shifted_inverse {C : Matrix ι ι ℂ} (hC : C.IsHermitian) (s : ℝ)
    (hn : ∀ i, hC.eigenvalues i + s ≠ 0) :
    (C + (s : ℂ) • 1)⁻¹ = spectralMatrix hC (fun x => (x+s)⁻¹) := by
  apply Matrix.inv_eq_right_inv
  have hs : C + (s : ℂ) • 1 = spectralMatrix hC (fun x => x+s) := by
    change C + (s : ℂ) • 1 = spectralMatrix hC (fun x => id x + s)
    rw [spectralMatrix_add hC id (fun _ => s), spectralMatrix_id, spectralMatrix_const]
  rw [hs, spectralMatrix_mul]
  have he : spectralMatrix hC (fun x => (x + s) * (x + s)⁻¹) =
      spectralMatrix hC (fun _ => 1) := by
    unfold spectralMatrix
    congr 1
    funext i
    exact mul_inv_cancel₀ (hn i)
  rw [he, spectralMatrix_const]
  simp

theorem spectralWeight_self_eq {C : Matrix ι ι ℂ} (hC : C.IsHermitian) (i : ι) :
    spectralWeight C hC i = hC.eigenvalues i := by
  let U : Matrix ι ι ℂ := hC.eigenvectorUnitary
  have hU : Uᴴ * U = 1 := by
    simpa only [U, Unitary.coe_star, Matrix.star_eq_conjTranspose] using
      Unitary.coe_star_mul_self hC.eigenvectorUnitary
  have ho := cols_of_adjoint_mul U hU
  have h : (quad (spectralMatrix hC id) (Col U i)).re = hC.eigenvalues i := by
    unfold spectralMatrix expansion
    change (quad (fun j k => ∑ l, (hC.eigenvalues l : ℂ) * Col U l j * star (Col U l k))
      (Col U i)).re = hC.eigenvalues i
    rw [quad_of_weighted_projectors, Finset.sum_eq_single i]
    · simp [ho i i]
    · intro j _ hji
      simp [ho j i, hji]
    · simp
  rw [spectralMatrix_id hC] at h
  exact h

#print axioms spectralWeight_self_eq
#print axioms trace_spectralMatrix
#print axioms spectralWeight_nonneg
#print axioms shifted_inverse
end PlatypusMatrixLogWeights
end

/- PlatypusMatrixLogIntegral -/
section
namespace PlatypusMatrixLogIntegral
open Matrix MeasureTheory Set PlatypusMatrixLogWeights
open scoped BigOperators ComplexOrder
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem scalar_matrix_inv {C : Matrix ι ι ℂ} (hC : C.IsHermitian) {c s : ℝ}
    (hn : c+s ≠ 0) :
    (((c : ℂ) • 1 + (s : ℂ) • (1 : Matrix ι ι ℂ))⁻¹) =
      spectralMatrix hC (fun _ => (c+s)⁻¹) := by
  apply Matrix.inv_eq_right_inv
  have he : (c : ℂ) • 1 + (s : ℂ) • (1 : Matrix ι ι ℂ) =
      spectralMatrix hC (fun _ => c+s) := by rw [spectralMatrix_const, Complex.ofReal_add, add_smul]
  rw [he, spectralMatrix_mul, mul_inv_cancel₀ hn, spectralMatrix_const]
  simp

noncomputable def traceDiff (A C : Matrix ι ι ℂ) (c s : ℝ) : ℝ :=
  (A * (C + (s : ℂ) • 1)⁻¹).trace.re -
    (A * (((c : ℂ) • 1 + (s : ℂ) • (1 : Matrix ι ι ℂ))⁻¹)).trace.re

theorem traceDiff_spectral (A : Matrix ι ι ℂ) {C : Matrix ι ι ℂ}
    (hC : C.PosDef) {c s : ℝ} (hs : 0 < s) (hc : 0 < c) :
    traceDiff A C c s =
      ∑ i, ((s+hC.isHermitian.eigenvalues i)⁻¹ - (s+c)⁻¹) * spectralWeight A hC.isHermitian i := by
  unfold traceDiff
  rw [shifted_inverse hC.isHermitian s (fun i => (add_pos (hC.eigenvalues_pos i) hs).ne'),
    scalar_matrix_inv hC.isHermitian (add_pos hc hs).ne', trace_spectralMatrix, trace_spectralMatrix,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [add_comm s, sub_mul]

/-- Positive-definite matrix spectral lift of the improper resolvent integral.
The left factor A need not commute with the matrix C. -/
theorem matrix_log_resolvent (A : Matrix ι ι ℂ) {C : Matrix ι ι ℂ}
    (hC : C.PosDef) {c : ℝ} (hc : 0 < c) (hme : ∀ i, hC.isHermitian.eigenvalues i ≤ c) :
    (∫ s in Ioi (0:ℝ), traceDiff A C c s) =
      (A * spectralMatrix hC.isHermitian (fun x => Real.log c - Real.log x)).trace.re := by
  have hpoint : (∫ s in Ioi (0:ℝ), traceDiff A C c s) =
      ∫ s in Ioi (0:ℝ), ∑ i, ((s+hC.isHermitian.eigenvalues i)⁻¹ - (s+c)⁻¹) *
        spectralWeight A hC.isHermitian i := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro s hs
    exact traceDiff_spectral A hC hs hc
  rw [hpoint, integral_finsetSum, trace_spectralMatrix]
  · apply Finset.sum_congr rfl
    intro i _
    rw [integral_mul_const, PlatypusScalarResolvent.integral_resolvent_difference (hC.eigenvalues_pos i) (hme i)]
  · intro i _
    exact (PlatypusScalarResolvent.integrable_resolvent_difference (hC.eigenvalues_pos i) (hme i)).mul_const _

theorem traceDiff_spectral_psd (A : Matrix ι ι ℂ) {C : Matrix ι ι ℂ}
    (hC : C.PosSemidef) {c s : ℝ} (hs : 0 < s) (hc : 0 < c) :
    traceDiff A C c s =
      ∑ i, ((s+hC.isHermitian.eigenvalues i)⁻¹ - (s+c)⁻¹) * spectralWeight A hC.isHermitian i := by
  unfold traceDiff
  rw [shifted_inverse hC.isHermitian s (fun i => (add_pos_of_nonneg_of_pos (hC.eigenvalues_nonneg i) hs).ne'),
    scalar_matrix_inv hC.isHermitian (add_pos hc hs).ne', trace_spectralMatrix, trace_spectralMatrix,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [add_comm s, sub_mul]

/-- Singular C allowed if the trace weights on its kernel vanish.
The integral never evaluates a matrix inverse at s=0. -/
theorem matrix_log_resolvent_supported (A : Matrix ι ι ℂ) {C : Matrix ι ι ℂ}
    (hC : C.PosSemidef) {c : ℝ} (hc : 0 < c) (hme : ∀ i, hC.isHermitian.eigenvalues i ≤ c)
    (hz : ∀ i, hC.isHermitian.eigenvalues i = 0 → spectralWeight A hC.isHermitian i = 0) :
    (∫ s in Ioi (0:ℝ), traceDiff A C c s) =
      (A * spectralMatrix hC.isHermitian (fun x => Real.log c - Real.log x)).trace.re := by
  have hpoint : (∫ s in Ioi (0:ℝ), traceDiff A C c s) =
      ∫ s in Ioi (0:ℝ), ∑ i, ((s+hC.isHermitian.eigenvalues i)⁻¹ - (s+c)⁻¹) *
        spectralWeight A hC.isHermitian i := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro s hs
    exact traceDiff_spectral_psd A hC hs hc
  rw [hpoint, integral_finsetSum, trace_spectralMatrix]
  · apply Finset.sum_congr rfl
    intro i _
    by_cases h0 : hC.isHermitian.eigenvalues i = 0
    · simp [hz i h0]
    · have hp := lt_of_le_of_ne (hC.eigenvalues_nonneg i) (Ne.symm h0)
      rw [integral_mul_const, PlatypusScalarResolvent.integral_resolvent_difference hp (hme i)]
  · intro i _
    by_cases h0 : hC.isHermitian.eigenvalues i = 0
    · simp [hz i h0]
    · have hp := lt_of_le_of_ne (hC.eigenvalues_nonneg i) (Ne.symm h0)
      exact (PlatypusScalarResolvent.integrable_resolvent_difference hp (hme i)).mul_const _

theorem matrix_log_resolvent_self {A : Matrix ι ι ℂ} (hA : A.PosSemidef)
    {c : ℝ} (hc : 0 < c) (hme : ∀ i, hA.isHermitian.eigenvalues i ≤ c) :
    (∫ s in Ioi (0:ℝ), traceDiff A A c s) =
      (A * spectralMatrix hA.isHermitian (fun x => Real.log c - Real.log x)).trace.re :=
  matrix_log_resolvent_supported A hA hc hme (fun i hz =>
    (spectralWeight_self_eq hA.isHermitian i).trans hz)

theorem traceDiff_integrable_supported (A : Matrix ι ι ℂ) {C : Matrix ι ι ℂ}
    (hC : C.PosSemidef) {c : ℝ} (hc : 0 < c) (hme : ∀ i, hC.isHermitian.eigenvalues i ≤ c)
    (hz : ∀ i, hC.isHermitian.eigenvalues i = 0 → spectralWeight A hC.isHermitian i = 0) :
    IntegrableOn (traceDiff A C c) (Ioi (0:ℝ)) := by
  have hh : IntegrableOn (fun s : ℝ => ∑ i,
      ((s+hC.isHermitian.eigenvalues i)⁻¹ - (s+c)⁻¹) * spectralWeight A hC.isHermitian i)
      (Ioi (0:ℝ)) := by
    apply integrable_finsetSum _
    intro i _
    by_cases h0 : hC.isHermitian.eigenvalues i = 0
    · simp [hz i h0]
    · have hp := lt_of_le_of_ne (hC.eigenvalues_nonneg i) (Ne.symm h0)
      exact (PlatypusScalarResolvent.integrable_resolvent_difference hp (hme i)).mul_const _
  exact hh.congr ((ae_restrict_mem measurableSet_Ioi).mono
    (fun s hs => (traceDiff_spectral_psd A hC hs hc).symm))

theorem traceDiff_nonneg {A C : Matrix ι ι ℂ} (hA : A.PosSemidef) (hC : C.PosSemidef)
    {c s : ℝ} (hc : 0 < c) (hs : 0 < s) (hme : ∀ i, hC.isHermitian.eigenvalues i ≤ c) :
    0 ≤ traceDiff A C c s := by
  rw [traceDiff_spectral_psd A hC hs hc]
  apply Finset.sum_nonneg
  intro i _
  exact mul_nonneg
    (sub_nonneg.mpr (inv_anti₀ (add_pos_of_pos_of_nonneg hs (hC.eigenvalues_nonneg i))
      (add_le_add_right (hme i) s))) (spectralWeight_nonneg hA hC.isHermitian i)

theorem trace_scalar_resolvent_nonneg {A C : Matrix ι ι ℂ}
    (hA : A.PosSemidef) (hC : C.IsHermitian) {c s : ℝ} (hc : 0 < c) (hs : 0 < s) :
    0 ≤ (A * (((c : ℂ) • 1 + (s : ℂ) • (1 : Matrix ι ι ℂ))⁻¹)).trace.re := by
  rw [scalar_matrix_inv hC (add_pos hc hs).ne', trace_spectralMatrix]
  exact Finset.sum_nonneg (fun i _ =>
    mul_nonneg (inv_nonneg.mpr (add_pos hc hs).le) (spectralWeight_nonneg hA hC i))

#print axioms traceDiff_integrable_supported
#print axioms traceDiff_nonneg
#print axioms matrix_log_resolvent_supported
#print axioms matrix_log_resolvent_self
#print axioms matrix_log_resolvent
end PlatypusMatrixLogIntegral
end

/- PlatypusFrenkelCommonLog -/
section
namespace PlatypusFrenkelCommonLog
open Matrix MeasureTheory Set PlatypusMatrixLogIntegral PlatypusMatrixLogWeights
open PlatypusInertiaResolvent PlatypusFrenkelFibers
open scoped ENNReal ComplexOrder
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def hockey (A C : Matrix ι ι ℂ) (hA : A.IsHermitian)
    (hC : C.IsHermitian) (t : ℝ) : ℝ :=
  PlatypusTestingCurve.posTrace (pencil_hermitian hA hC t).eigenvalues

/-- The nonnegative common-majorant identity already equals a trace log.
Inputs may have a kernel, provided A has zero weight there. This is
before subtraction of the two majorants and the final Frenkel split. -/
theorem common_log_identity {A C : Matrix ι ι ℂ}
    (hA : A.PosSemidef) (hC : C.PosSemidef) (c : ℝ) (hc0 : 0 < c)
    (hc : ((c : ℂ) • 1 - C).PosSemidef)
    (hme : ∀ i, hC.isHermitian.eigenvalues i ≤ c)
    (hz : ∀ i, hC.isHermitian.eigenvalues i = 0 → spectralWeight A hC.isHermitian i = 0) :
    (∫⁻ t : ℝ, if 0 < t then
      ENNReal.ofReal (hockey A C hA.isHermitian hC.isHermitian t) -
      ENNReal.ofReal (hockey A ((c : ℂ) • 1) hA.isHermitian
        (smul_hermitian Matrix.isHermitian_one c) t) else 0) =
      ENNReal.ofReal ((A * spectralMatrix hC.isHermitian
        (fun x => Real.log c - Real.log x)).trace.re) := by
  unfold hockey
  rw [main_nonnegative_identity hA hC c hc0.le hc,
    ← matrix_log_resolvent_supported A hC hc0 hme hz]
  rw [ofReal_integral_eq_lintegral_ofReal (traceDiff_integrable_supported A hC hc0 hme hz)
    ((ae_restrict_mem measurableSet_Ioi).mono (fun s hs => traceDiff_nonneg hA hC hc0 hs hme))]
  rw [← lintegral_indicator measurableSet_Ioi]
  apply lintegral_congr
  intro s
  by_cases hs : 0 < s
  · rw [ite_eq_left hs, Set.indicator_of_mem (show s ∈ Ioi (0:ℝ) from hs), traceDiff,
      ENNReal.ofReal_sub _ (trace_scalar_resolvent_nonneg hA hC.isHermitian hc0 hs)]
  · simp [hs, Set.indicator]

#print axioms common_log_identity
end PlatypusFrenkelCommonLog
end

/- PlatypusFrenkelCommonReal -/
section
namespace PlatypusFrenkelCommonReal
open Matrix MeasureTheory Set PlatypusFrenkelCommonLog PlatypusFrenkelFibers PlatypusFrenkelMajorant
open PlatypusFrenkelMeasurable PlatypusInertiaResolvent PlatypusMatrixLogWeights
open scoped ENNReal ComplexOrder
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem hockey_nonneg (A C : CMat ι) (hA : A.IsHermitian)
    (hC : C.IsHermitian) (t : ℝ) : 0 ≤ hockey A C hA hC t :=
  Finset.sum_nonneg (fun _ _ => le_max_left 0 _)

theorem hockeyENN_antitoneOn {A C : CMat ι} (hA : A.PosSemidef) (hC : C.IsHermitian) :
    AntitoneOn (fun t => ENNReal.ofReal (hockey A C hA.isHermitian hC t)) (Ioi 0) := by
  intro t ht u hu htu
  change ENNReal.ofReal (PlatypusTestingCurve.posTrace (pencil_hermitian hA.isHermitian hC u).eigenvalues) ≤
    ENNReal.ofReal (PlatypusTestingCurve.posTrace (pencil_hermitian hA.isHermitian hC t).eigenvalues)
  rw [← sFiber_int hA.isHermitian hC u, ← sFiber_int hA.isHermitian hC t]
  apply lintegral_mono
  intro s
  by_cases hs : 0 < s
  · simp only [sFiber, hs, ite_true, shiftedCount, Nat.cast_le]
    exact shiftNat_t_antitone hA hC s ht hu htu
  · simp [sFiber, hs]

theorem hockey_cut_measurable {A C : CMat ι} (hA : A.PosSemidef) (hC : C.IsHermitian) :
    Measurable (fun t => if 0 < t then hockey A C hA.isHermitian hC t else 0) := by
  let g : ℝ → ℝ≥0∞ := fun t => if 0 < t then ENNReal.ofReal (hockey A C hA.isHermitian hC t) else ∞
  have hm : Measurable g := by
    apply Antitone.measurable
    intro t u htu
    by_cases ht : 0 < t
    · have hu := lt_of_lt_of_le ht htu
      simpa [g, ht, hu] using hockeyENN_antitoneOn hA hC ht hu htu
    · simp [g, ht]
  convert hm.ennreal_toReal using 1
  funext t
  by_cases ht : 0 < t
  · simp [g, ht, ENNReal.toReal_ofReal (hockey_nonneg A C hA.isHermitian hC t)]
  · simp [g, ht]

theorem hockey_majorant_le {A C : CMat ι} (hA : A.IsHermitian) (hC : C.IsHermitian)
    (c t : ℝ) (hc : ((c : ℂ) • 1 - C).PosSemidef) :
    hockey A ((c : ℂ) • 1) hA (smul_hermitian Matrix.isHermitian_one c) t ≤ hockey A C hA hC t := by
  let h1 := smul_hermitian (Matrix.isHermitian_one : (1 : CMat ι).IsHermitian) c
  have hh : (∫⁻ s, sFiber hA h1 t s) ≤ ∫⁻ s, sFiber hA hC t s := by
    apply lintegral_mono
    intro s
    by_cases hs : 0 < s
    · simpa [sFiber, hs] using count_majorant_mono hA hC c t s hc
    · simp [sFiber, hs]
  rw [sFiber_int, sFiber_int] at hh
  exact (ENNReal.ofReal_le_ofReal_iff (hockey_nonneg A C hA hC t)).mp hh

noncomputable def commonReal (A C : CMat ι) (hA : A.IsHermitian) (hC : C.IsHermitian)
    (c t : ℝ) : ℝ :=
  if 0 < t then hockey A C hA hC t -
      hockey A ((c : ℂ) • 1) hA (smul_hermitian Matrix.isHermitian_one c) t else 0

theorem common_real_log {A C : CMat ι}
    (hA : A.PosSemidef) (hC : C.PosSemidef) (c : ℝ) (hc0 : 0 < c)
    (hc : ((c : ℂ) • 1 - C).PosSemidef)
    (hme : ∀ i, hC.isHermitian.eigenvalues i ≤ c)
    (hz : ∀ i, hC.isHermitian.eigenvalues i = 0 → spectralWeight A hC.isHermitian i = 0) :
    Integrable (commonReal A C hA.isHermitian hC.isHermitian c) ∧
    (∫ t : ℝ, commonReal A C hA.isHermitian hC.isHermitian c t) =
      (A * spectralMatrix hC.isHermitian (fun x => Real.log c - Real.log x)).trace.re := by
  let h1 := smul_hermitian (Matrix.isHermitian_one : (1 : CMat ι).IsHermitian) c
  let f := commonReal A C hA.isHermitian hC.isHermitian c
  let z := (A * spectralMatrix hC.isHermitian (fun x => Real.log c - Real.log x)).trace.re
  have hm : Measurable f := by
    convert (hockey_cut_measurable hA hC.isHermitian).sub (hockey_cut_measurable hA h1) using 1
    funext t
    by_cases ht : 0 < t <;> simp [f, commonReal, ht]
  have hn : ∀ t, 0 ≤ f t := by
    intro t
    by_cases ht : 0 < t
    · simpa [f, commonReal, ht] using sub_nonneg.mpr (hockey_majorant_le hA.isHermitian hC.isHermitian c t hc)
    · simp [f, commonReal, ht]
  have he : (∫⁻ t, ENNReal.ofReal (f t)) = ENNReal.ofReal z := by
    rw [← common_log_identity hA hC c hc0 hc hme hz]
    apply lintegral_congr
    intro t
    by_cases ht : 0 < t
    · simp only [f, commonReal, ht, ite_true]
      exact ENNReal.ofReal_sub _ (hockey_nonneg A ((c : ℂ) • 1) hA.isHermitian h1 t)
    · simp [f, commonReal, ht]
  have ha := ae_of_all (volume : Measure ℝ) hn
  have hi : Integrable f := by
    apply (lintegral_ofReal_ne_top_iff_integrable hm.aestronglyMeasurable ha).mp
    rw [he]
    exact ENNReal.ofReal_ne_top
  have hz0 : 0 ≤ z := by
    unfold z
    rw [trace_spectralMatrix]
    apply Finset.sum_nonneg
    intro i _
    by_cases hh : hC.isHermitian.eigenvalues i = 0
    · simp [hz i hh]
    · have he := lt_of_le_of_ne (hC.eigenvalues_nonneg i) (Ne.symm hh)
      exact mul_nonneg (sub_nonneg.mpr (Real.log_le_log he (hme i))) (spectralWeight_nonneg hA hC.isHermitian i)
  refine ⟨hi, ?_⟩
  have hg := (ofReal_integral_eq_lintegral_ofReal hi ha).trans he
  exact ENNReal.ofReal_eq_ofReal_iff (integral_nonneg hn) hz0 |>.mp hg

#print axioms common_real_log
end PlatypusFrenkelCommonReal
end

/- PlatypusFrenkelEntropy -/
section
namespace PlatypusFrenkelEntropy
open Matrix MeasureTheory PlatypusMatrixLogWeights PlatypusUnitaryTesting
open PlatypusFrenkelCommonReal PlatypusFrenkelCommonLog PlatypusInertiaResolvent
open scoped BigOperators ComplexOrder
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem spectral_upper_psd {C : CMat ι} (hC : C.IsHermitian) {c : ℝ}
    (hu : ∀ i, hC.eigenvalues i ≤ c) : ((c : ℂ) • 1 - C).PosSemidef := by
  have hs : spectralMatrix hC (fun x => c-x) = (c : ℂ) • 1 - C := by
    have hh : spectralMatrix hC (fun x => c-x) + spectralMatrix hC id =
        spectralMatrix hC (fun _ => c) := by
      rw [← spectralMatrix_add]
      congr 1
      funext x
      simp
    rw [spectralMatrix_id, spectralMatrix_const] at hh
    exact eq_sub_of_add_eq hh
  rw [← hs]
  unfold spectralMatrix
  rw [expansion_eq_conjugate]
  have hp : (Matrix.diagonal (fun i => ((c - hC.eigenvalues i : ℝ) : ℂ))).PosSemidef := by
    apply Matrix.PosSemidef.diagonal
    intro i
    exact Complex.zero_le_real.mpr (sub_nonneg.mpr (hu i))
  exact hp.mul_mul_conjTranspose_same (hC.eigenvectorUnitary : CMat ι)

theorem trace_common_log_split (A : CMat ι) {C : CMat ι} (hC : C.IsHermitian) (c : ℝ) :
    (A * spectralMatrix hC (fun x => Real.log c - Real.log x)).trace.re =
      Real.log c * A.trace.re - (A * spectralMatrix hC Real.log).trace.re := by
  have ht : A.trace.re = ∑ i, spectralWeight A hC i := by
    have h := trace_spectralMatrix A hC (fun _ => 1)
    rw [spectralMatrix_const, Complex.ofReal_one, one_smul, mul_one] at h
    simpa using h
  rw [trace_spectralMatrix, trace_spectralMatrix, ht, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun _ _ => sub_mul _ _ _)

noncomputable def entropyDifference (A B : CMat ι) (hA : A.IsHermitian) (hB : B.IsHermitian) :=
  (A * spectralMatrix hA Real.log).trace.re - (A * spectralMatrix hB Real.log).trace.re

noncomputable def hockeyDifference (A B : CMat ι) (hA : A.IsHermitian) (hB : B.IsHermitian)
    (t : ℝ) : ℝ :=
  if 0 < t then hockey A B hA hB t - hockey A A hA hA t else 0

/-- Frenkel's identity before splitting the integral at t=1.
No normalization of either trace is required. The cutoff form represents
the real integral over t>0 and keeps the singular A case (zero log weight). -/
theorem frenkel_unsplit_supported {A B : CMat ι} (hA : A.PosSemidef) (hB : B.PosSemidef)
    (hzero : ∀ i, hB.isHermitian.eigenvalues i = 0 → spectralWeight A hB.isHermitian i = 0) :
    Integrable (hockeyDifference A B hA.isHermitian hB.isHermitian) ∧
    (∫ t : ℝ, hockeyDifference A B hA.isHermitian hB.isHermitian t) =
      entropyDifference A B hA.isHermitian hB.isHermitian := by
  let a := hA.isHermitian.eigenvalues
  let b := hB.isHermitian.eigenvalues
  let c : ℝ := 1 + (∑ i, |a i|) + ∑ i, |b i|
  have hc : 0 < c := by
    have h₁ : 0 ≤ ∑ i, |a i| := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
    have h₂ : 0 ≤ ∑ i, |b i| := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
    dsimp only [c]
    linarith
  have ha (i : ι) : a i ≤ c := by
    have h₁ : |a i| ≤ ∑ j, |a j| :=
      Finset.single_le_sum (fun j _ => abs_nonneg (a j)) (Finset.mem_univ i)
    have h₂ : 0 ≤ ∑ j, |b j| := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
    dsimp only [c]
    linarith [le_abs_self (a i)]
  have hb (i : ι) : b i ≤ c := by
    have h₁ : |b i| ≤ ∑ j, |b j| :=
      Finset.single_le_sum (fun j _ => abs_nonneg (b j)) (Finset.mem_univ i)
    have h₂ : 0 ≤ ∑ j, |a j| := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
    dsimp only [c]
    linarith [le_abs_self (b i)]
  have hca := common_real_log hA hA c hc (spectral_upper_psd hA.isHermitian ha) ha
    (fun i h => (spectralWeight_self_eq hA.isHermitian i).trans h)
  have hcb := common_real_log hA hB c hc (spectral_upper_psd hB.isHermitian hb) hb hzero
  have he : hockeyDifference A B hA.isHermitian hB.isHermitian =
      fun t => commonReal A B hA.isHermitian hB.isHermitian c t -
        commonReal A A hA.isHermitian hA.isHermitian c t := by
    funext t
    by_cases ht : 0 < t
    · simp only [hockeyDifference, commonReal, ht, ite_true]
      ring
    · simp [hockeyDifference, commonReal, ht]
  rw [he]
  refine ⟨hcb.1.sub hca.1, ?_⟩
  rw [integral_sub hcb.1 hca.1, hca.2, hcb.2, trace_common_log_split, trace_common_log_split]
  unfold entropyDifference
  ring

theorem frenkel_unsplit {A B : CMat ι} (hA : A.PosSemidef) (hB : B.PosDef) :
    Integrable (hockeyDifference A B hA.isHermitian hB.isHermitian) ∧
    (∫ t : ℝ, hockeyDifference A B hA.isHermitian hB.isHermitian t) =
      entropyDifference A B hA.isHermitian hB.isHermitian :=
  frenkel_unsplit_supported hA hB.posSemidef
    (fun i h => False.elim ((hB.eigenvalues_pos i).ne' h))

#print axioms frenkel_unsplit_supported
#print axioms frenkel_unsplit
end PlatypusFrenkelEntropy
end

/- PlatypusFrenkelMidpoint -/
section
namespace PlatypusFrenkelMidpoint
open Matrix MeasureTheory PlatypusMatrixLogWeights PlatypusFrenkelMeasurable PlatypusSpectralEffects
open PlatypusFrenkelMajorant PlatypusFrenkelEntropy PlatypusInertiaHermitian PlatypusInertiaResolvent
open scoped ComplexOrder BigOperators
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def midpoint (A B : CMat ι) : CMat ι := ((1/2 : ℝ) : ℂ) • (A+B)

omit [Fintype ι] [DecidableEq ι] in
theorem midpoint_psd {A B : CMat ι} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    (midpoint A B).PosSemidef := by
  unfold midpoint
  exact (hA.add hB).smul (Complex.zero_le_real.mpr (by norm_num : 0 ≤ (1/2 : ℝ)))

omit [DecidableEq ι] in
theorem quad_midpoint (A B : CMat ι) (x : ι → ℂ) :
    (quad (midpoint A B) x).re = (1/2 : ℝ) * ((quad A x).re + (quad B x).re) := by
  unfold midpoint
  rw [quad_real_smul]
  simp only [quad_dot, Matrix.add_mulVec, dotProduct_add, Complex.add_re]

theorem midpoint_kernel_weights {A B : CMat ι} (hA : A.PosSemidef) (hB : B.PosSemidef)
    (i : ι) (h : (midpoint_psd hA hB).isHermitian.eigenvalues i = 0) :
    spectralWeight A (midpoint_psd hA hB).isHermitian i = 0 ∧
    spectralWeight B (midpoint_psd hA hB).isHermitian i = 0 := by
  let H := (midpoint_psd hA hB).isHermitian
  let x := PlatypusUnitaryTesting.Col (H.eigenvectorUnitary : CMat ι) i
  have hM : (quad (midpoint A B) x).re = 0 := (spectralWeight_self_eq H i).trans h
  rw [quad_midpoint] at hM
  have ha := quad_nonneg_psd hA x
  have hb := quad_nonneg_psd hB x
  change (quad A x).re = 0 ∧ (quad B x).re = 0
  constructor <;> linarith

/-- A normalized or unnormalized midpoint uses its natural support, so
both relative-entropy integrals hold even with a common nullspace. -/
theorem frenkel_midpoint {A B : CMat ι} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    let M := midpoint A B
    let hM := (midpoint_psd hA hB).isHermitian
    Integrable (hockeyDifference A M hA.isHermitian hM) ∧
    Integrable (hockeyDifference B M hB.isHermitian hM) ∧
    (∫ t : ℝ, (hockeyDifference A M hA.isHermitian hM t +
      hockeyDifference B M hB.isHermitian hM t)/2) =
      (entropyDifference A M hA.isHermitian hM + entropyDifference B M hB.isHermitian hM)/2 := by
  dsimp only
  have ha := frenkel_unsplit_supported hA (midpoint_psd hA hB)
    (fun i hi => (midpoint_kernel_weights hA hB i hi).1)
  have hb := frenkel_unsplit_supported hB (midpoint_psd hA hB)
    (fun i hi => (midpoint_kernel_weights hA hB i hi).2)
  refine ⟨ha.1, hb.1, ?_⟩
  rw [integral_div, integral_add ha.1 hb.1, ha.2, hb.2]

#print axioms midpoint_kernel_weights
#print axioms frenkel_midpoint
end PlatypusFrenkelMidpoint
end

/- PlatypusHockeyScaling -/
section
namespace PlatypusHockeyScaling
open Matrix Set MeasureTheory PlatypusSpectralEffects PlatypusUnitaryTesting PlatypusMatrixLogWeights
open PlatypusInertiaResolvent PlatypusFrenkelCommonLog PlatypusFrenkelEntropy
open scoped ComplexOrder BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def positiveTrace {H : CMat ι} (hH : H.IsHermitian) : ℝ :=
  PlatypusTestingCurve.posTrace hH.eigenvalues

def effectValues (H : CMat ι) : Set ℝ :=
  {z | ∃ P : CMat ι, Effect P ∧ z = pairing H P}

theorem positiveTrace_effectValues {H : CMat ι} (hH : H.IsHermitian) :
    IsGreatest (effectValues H) (positiveTrace hH) := by
  let U : CMat ι := hH.eigenvectorUnitary
  have h1 : Uᴴ * U = 1 := by
    simpa only [U, Unitary.coe_star, Matrix.star_eq_conjTranspose] using
      Unitary.coe_star_mul_self hH.eigenvectorUnitary
  have h2 : U * Uᴴ = 1 := by
    simpa only [U, Unitary.coe_star, Matrix.star_eq_conjTranspose] using
      Unitary.coe_mul_star_self hH.eigenvectorUnitary
  have hh := effect_max_of_unitary U (cols_of_adjoint_mul U h1) (rows_of_mul_adjoint U h2) hH.eigenvalues
  change IsGreatest (effectValues (spectralMatrix hH id)) (positiveTrace hH) at hh
  rwa [spectralMatrix_id] at hh

omit [DecidableEq ι] in
theorem pairing_real_smul (H P : CMat ι) (s : ℝ) :
    pairing ((s : ℂ) • H) P = s * pairing H P := by
  have hzero : pairing (0 : CMat ι) P = 0 := by simp [pairing]
  simpa only [sub_zero, hzero] using pair_pencil H 0 P s

theorem positiveTrace_smul {H : CMat ι} (hH : H.IsHermitian) {s : ℝ} (hs : 0 ≤ s) :
    positiveTrace (smul_hermitian hH s) = s * positiveTrace hH := by
  apply (positiveTrace_effectValues (smul_hermitian hH s)).unique
  have h := positiveTrace_effectValues hH
  refine ⟨?_, ?_⟩
  · obtain ⟨P, hP, he⟩ := h.1
    exact ⟨P, hP, by rw [pairing_real_smul, he]⟩
  · rintro _ ⟨P, hP, rfl⟩
    rw [pairing_real_smul]
    exact mul_le_mul_of_nonneg_left (h.2 ⟨P, hP, rfl⟩) hs

theorem actual_hockey {A B : CMat ι} (hA : A.IsHermitian) (hB : B.IsHermitian)
    {t : ℝ} (ht : 0 < t) :
    hockey A B hA hB t =
      t⁻¹ * positiveTrace (hA.sub (smul_hermitian hB t)) := by
  have he : pencil A B t = ((t⁻¹ : ℝ) : ℂ) • (A - (t : ℂ) • B) := by
    have hn : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
    simp only [pencil, smul_sub, smul_smul, Complex.ofReal_inv, inv_mul_cancel₀ hn, one_smul]
  have hv := positiveTrace_smul (hA.sub (smul_hermitian hB t)) (inv_nonneg.mpr ht.le)
  have hL := positiveTrace_effectValues (pencil_hermitian hA hB t)
  let z := hockey A B hA hB t
  have hL' := Eq.mp (congrArg (fun H => IsGreatest (effectValues H) z) he) hL
  exact (hL'.unique (positiveTrace_effectValues (smul_hermitian
    (hA.sub (smul_hermitian hB t)) t⁻¹))).trans hv

theorem positiveTrace_psd {H : CMat ι} (hH : H.PosSemidef) :
    positiveTrace hH.isHermitian = H.trace.re := by
  unfold positiveTrace PlatypusTestingCurve.posTrace
  rw [hH.isHermitian.trace_eq_sum_eigenvalues]
  change _ = Complex.reAddGroupHom (∑ i, _)
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [max_eq_right (hH.eigenvalues_nonneg i)]
  rfl

theorem pairing_psd_nonneg {H P : CMat ι} (hH : H.PosSemidef) (hP : Effect P) :
    0 ≤ pairing H P := by
  let U : CMat ι := hH.isHermitian.eigenvectorUnitary
  have hU : Uᴴ * U = 1 := by
    simpa only [U, Unitary.coe_star, Matrix.star_eq_conjTranspose] using
      Unitary.coe_star_mul_self hH.isHermitian.eigenvectorUnitary
  have hnorm := cols_normalized U (cols_of_adjoint_mul U hU)
  have hh : 0 ≤ pairing (spectralMatrix hH.isHermitian id) P := by
    change 0 ≤ pairing (fun i j => ∑ k, (hH.isHermitian.eigenvalues k : ℂ) *
      Col U k i * star (Col U k j)) P
    rw [projector_pairing]
    exact Finset.sum_nonneg (fun i _ =>
      mul_nonneg (hH.eigenvalues_nonneg i) (diag_test hP (hnorm i)).1)
  simpa only [spectralMatrix_id] using hh

theorem positiveTrace_smul_psd {H : CMat ι} (hH : H.PosSemidef) (s : ℝ) :
    positiveTrace (smul_hermitian hH.isHermitian s) = max 0 s * H.trace.re := by
  by_cases hs : 0 ≤ s
  · rw [positiveTrace_smul hH.isHermitian hs, max_eq_right hs, positiveTrace_psd hH]
  · rw [max_eq_left (le_of_not_ge hs), zero_mul]
    have ht := positiveTrace_effectValues (smul_hermitian hH.isHermitian s)
    obtain ⟨P, hP, h⟩ := ht.1
    rw [pairing_real_smul] at h
    apply le_antisymm
    · exact h.trans_le (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hs) (pairing_psd_nonneg hH hP))
    · exact Finset.sum_nonneg (fun _ _ => le_max_left 0 _)

theorem hockey_self_exact {A : CMat ι} (hA : A.PosSemidef) {t : ℝ} (ht : 0 < t) :
    hockey A A hA.isHermitian hA.isHermitian t = t⁻¹ * (max 0 (1-t) * A.trace.re) := by
  rw [actual_hockey hA.isHermitian hA.isHermitian ht]
  have he : A - (t : ℂ) • A = (((1-t : ℝ) : ℂ) • A) := by
    rw [Complex.ofReal_sub, sub_smul, Complex.ofReal_one, one_smul]
  let hX := hA.isHermitian.sub (smul_hermitian hA.isHermitian t)
  let z := positiveTrace hX
  have hL := positiveTrace_effectValues hX
  have hL' := Eq.mp (congrArg (fun H => IsGreatest (effectValues H) z) he) hL
  exact congrArg (fun x : ℝ => t⁻¹ * x) ((hL'.unique
    (positiveTrace_effectValues (smul_hermitian hA.isHermitian (1-t)))).trans
    (positiveTrace_smul_psd hA (1-t)))

theorem corrected_integrand {A B : CMat ι} (hA : A.PosSemidef) (hB : B.IsHermitian)
    {t : ℝ} (ht : 0 < t) :
    hockeyDifference A B hA.isHermitian hB t =
      (positiveTrace (hA.isHermitian.sub (smul_hermitian hB t)) - max 0 (1-t) * A.trace.re) / t := by
  rw [hockeyDifference, ite_eq_left ht, actual_hockey hA.isHermitian hB ht, hockey_self_exact hA ht]
  ring

noncomputable def correctedHockey {A B : CMat ι} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (t : ℝ) : ℝ :=
  (positiveTrace (hA.sub (smul_hermitian hB t)) - max 0 (1-t) * A.trace.re) / t

/-- Exact corrected hockey-stick integral with unnormalized traces and
zero-weight singular eigenspaces, in the form used in the Platypus proof. -/
theorem frenkel_corrected_supported {A B : CMat ι} (hA : A.PosSemidef) (hB : B.PosSemidef)
    (hzero : ∀ i, hB.isHermitian.eigenvalues i = 0 → spectralWeight A hB.isHermitian i = 0) :
    IntegrableOn (correctedHockey hA.isHermitian hB.isHermitian) (Ioi (0:ℝ)) ∧
    (∫ t in Ioi (0:ℝ), correctedHockey hA.isHermitian hB.isHermitian t) =
      entropyDifference A B hA.isHermitian hB.isHermitian := by
  have h := frenkel_unsplit_supported hA hB hzero
  have he : hockeyDifference A B hA.isHermitian hB.isHermitian =
      (Ioi (0:ℝ)).indicator (correctedHockey hA.isHermitian hB.isHermitian) := by
    funext t
    by_cases ht : 0 < t
    · rw [Set.indicator_of_mem (show t ∈ Ioi (0:ℝ) from ht), corrected_integrand hA hB.isHermitian ht]
      rfl
    · simp [Set.indicator, hockeyDifference, ht]
  rw [he] at h
  simp only [integrable_indicator_iff measurableSet_Ioi, integral_indicator measurableSet_Ioi] at h
  exact h

#print axioms frenkel_corrected_supported
#print axioms corrected_integrand
#print axioms positiveTrace_smul
#print axioms actual_hockey
end PlatypusHockeyScaling
end

/- PlatypusFrenkelDPI -/
section
namespace PlatypusFrenkelDPI
open Matrix Set MeasureTheory PlatypusSpectralEffects PlatypusHockeyScaling
open PlatypusMatrixLogWeights PlatypusInertiaResolvent PlatypusFrenkelEntropy
open scoped ComplexOrder BigOperators

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

omit [DecidableEq ι] in
theorem pairing_sub (A B P : CMat ι) :
    pairing (A - B) P = pairing A P - pairing B P := by
  simp only [pairing, Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib, Complex.sub_re]

theorem positiveTrace_postprocess
    {A B : CMat ι} {A' B' : CMat κ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (hA' : A'.IsHermitian) (hB' : B'.IsHermitian)
    (hlift : ∀ P' : CMat κ, Effect P' →
      ∃ P : CMat ι, Effect P ∧ pairing A P = pairing A' P' ∧ pairing B P = pairing B' P')
    (t : ℝ) :
    positiveTrace (hA'.sub (smul_hermitian hB' t)) ≤
      positiveTrace (hA.sub (smul_hermitian hB t)) := by
  have hmax := positiveTrace_effectValues (hA'.sub (smul_hermitian hB' t))
  obtain ⟨P', hP', hz⟩ := hmax.1
  obtain ⟨P, hP, ha, hb⟩ := hlift P' hP'
  have he : pairing (A - (t : ℂ) • B) P = pairing (A' - (t : ℂ) • B') P' := by
    simp only [pairing_sub, pairing_real_smul, ha, hb]
  rw [hz, ← he]
  exact (positiveTrace_effectValues (hA.sub (smul_hermitian hB t))).2 ⟨P, hP, rfl⟩

/-- Data processing of Umegaki relative entropy for an effect-lifting
pair transformation. Kernel support and trace preservation are explicit;
the proof uses the corrected integral, not continuity through infinity. -/
theorem relativeEntropy_postprocess {A B : CMat ι} {A' B' : CMat κ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) (hA' : A'.PosSemidef) (hB' : B'.PosSemidef)
    (hz : ∀ i, hB.isHermitian.eigenvalues i = 0 → spectralWeight A hB.isHermitian i = 0)
    (hz' : ∀ i, hB'.isHermitian.eigenvalues i = 0 → spectralWeight A' hB'.isHermitian i = 0)
    (htrace : A'.trace.re = A.trace.re)
    (hlift : ∀ P' : CMat κ, Effect P' →
      ∃ P : CMat ι, Effect P ∧ pairing A P = pairing A' P' ∧ pairing B P = pairing B' P') :
    entropyDifference A' B' hA'.isHermitian hB'.isHermitian ≤
      entropyDifference A B hA.isHermitian hB.isHermitian := by
  have h := frenkel_corrected_supported hA hB hz
  have h' := frenkel_corrected_supported hA' hB' hz'
  rw [← h.2, ← h'.2]
  apply setIntegral_mono_on h'.1 h.1 measurableSet_Ioi
  intro t ht
  unfold correctedHockey
  rw [htrace]
  exact div_le_div_of_nonneg_right
    (sub_le_sub_right (positiveTrace_postprocess hA.isHermitian hB.isHermitian
      hA'.isHermitian hB'.isHermitian hlift t) _) ht.le

#print axioms relativeEntropy_postprocess
end PlatypusFrenkelDPI
end

/- PlatypusMidpointProfile -/
section
namespace PlatypusMidpointProfile
open Matrix PlatypusFrenkelMeasurable PlatypusFrenkelMidpoint PlatypusMatrixLogWeights
open PlatypusFrenkelMajorant PlatypusInertiaResolvent PlatypusHockeyScaling PlatypusSpectralEffects PlatypusInertiaHermitian
open scoped ComplexOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def profile {A B : CMat ι} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (t : ℝ) : ℝ := positiveTrace (hA.sub (smul_hermitian hB t))

theorem midpoint_profile {A B : CMat ι} (hA : A.PosSemidef) (hB : B.PosSemidef)
    {t : ℝ} (ht : t < 2) :
    profile hA.isHermitian (midpoint_psd hA hB).isHermitian t =
      (1 - t/2) * profile hA.isHermitian hB.isHermitian (t/(2-t)) := by
  have hh := hA.isHermitian.sub (smul_hermitian hB.isHermitian (t/(2-t)))
  have hc : 0 ≤ 1 - t/2 := by linarith
  have he : A - (t : ℂ) • PlatypusFrenkelMidpoint.midpoint A B =
      ((1-t/2 : ℝ) : ℂ) • (A - ((t/(2-t) : ℝ) : ℂ) • B) := by
    have hs : (t : ℂ) * ((1/2 : ℝ) : ℂ) = ((t/2 : ℝ) : ℂ) := by push_cast; ring
    have hh' : ((1-t/2 : ℝ) : ℂ) * ((t/(2-t) : ℝ) : ℂ) = ((t/2 : ℝ) : ℂ) := by
      exact_mod_cast (show (1-t/2) * (t/(2-t)) = t/2 by field_simp [show 2-t ≠ 0 by linarith])
    unfold PlatypusFrenkelMidpoint.midpoint
    rw [smul_smul, hs, smul_add, smul_sub, smul_smul, hh', ← sub_sub]
    have ha : A - ((t/2 : ℝ) : ℂ) • A = ((1-t/2 : ℝ) : ℂ) • A := by
      calc
        _ = (1 : ℂ) • A - ((t/2 : ℝ) : ℂ) • A := by simp
        _ = _ := by rw [← sub_smul]; push_cast; norm_num
    rw [ha]
  have hv := positiveTrace_smul hh hc
  have hL := positiveTrace_effectValues (hA.isHermitian.sub
    (smul_hermitian (midpoint_psd hA hB).isHermitian t))
  have hR := positiveTrace_effectValues (smul_hermitian hh (1-t/2))
  have hR' := Eq.mp (congrArg (fun H => IsGreatest (effectValues H) _) he.symm) hR
  exact (hL.unique hR').trans hv

#print axioms midpoint_profile
end PlatypusMidpointProfile
end

/- PlatypusTestingGridError -/
section
/-! Uniform compact interpolation error for the normalized testing curve.
The quarter-mesh constant uses monotonicity and the unit secant bound. -/
namespace PlatypusTestingGridError
open Set PlatypusTestingCurve
open scoped ComplexOrder

theorem chord_error_shape {T : Type*} {a b : T → ℝ} {h : ℝ → ℝ}
    (hc : IsCurve a b h) (ha : ∀ q, a q ∈ Icc (0:ℝ) 1)
    {x y s : ℝ} (hxy : x ≤ y) (hs : s ∈ Icc (0:ℝ) 1) :
    let t := (1-s)*x+s*y
    let v := (1-s)*h x+s*h y
    h t ≤ v ∧ v - h t ≤ s*(1-s)*(y-x) := by
  dsimp only
  let t := (1-s)*x+s*y
  have hs₀ : 0 ≤ s := hs.1
  have hs₁ : 0 ≤ 1-s := sub_nonneg.mpr hs.2
  have hxt : x ≤ t := by
    dsimp only [t]
    nlinarith [mul_nonneg hs₀ (sub_nonneg.mpr hxy)]
  have hty : t ≤ y := by
    dsimp only [t]
    nlinarith [mul_nonneg hs₁ (sub_nonneg.mpr hxy)]
  change h t ≤ (1-s)*h x+s*h y ∧
    (1-s)*h x+s*h y - h t ≤ s*(1-s)*(y-x)
  constructor
  · have aux := (curve_convex hc).2 (mem_univ x) (mem_univ y) hs₁ hs₀
      (show 1-s+s=1 by ring)
    simpa only [smul_eq_mul, t] using aux
  · have hz₁ := mul_nonneg hs₁ (curve_secant hc ha hxt).1
    have hz₂ := mul_le_mul_of_nonneg_left (curve_secant hc ha hty).2 hs₀
    have hrewrite : s*(y-t) = (s*(1-s))*(y-x) := by dsimp only [t]; ring
    rw [← hrewrite]
    linarith

theorem chord_error {T : Type*} {a b : T → ℝ} {h : ℝ → ℝ}
    (hc : IsCurve a b h) (ha : ∀ q, a q ∈ Icc (0:ℝ) 1)
    {x y s : ℝ} (hxy : x ≤ y) (hs : s ∈ Icc (0:ℝ) 1) :
    let t := (1-s)*x+s*y
    let v := (1-s)*h x+s*h y
    h t ≤ v ∧ v - h t ≤ (y-x)/4 := by
  dsimp only
  have hz := chord_error_shape hc ha hxy hs
  dsimp only at hz
  have h₀ : s*(1-s) ≤ 1/4 := by nlinarith [sq_nonneg (s-1/2)]
  have h₁ := mul_le_mul_of_nonneg_right h₀ (sub_nonneg.mpr hxy)
  exact ⟨hz.1, hz.2.trans (by simpa only [one_div, div_eq_mul_inv, one_mul, mul_comm] using h₁)⟩

theorem density_chord_error {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℂ} (hA : A.PosSemidef) (hB : B.IsHermitian)
    (htr : A.trace = 1) {x y s : ℝ} (hxy : x ≤ y) (hs : s ∈ Icc (0:ℝ) 1) :
    let h := PlatypusHermitianTesting.curve hA.isHermitian hB
    let t := (1-s)*x+s*y
    let v := (1-s)*h x+s*h y
    h t ≤ v ∧ v - h t ≤ (y-x)/4 :=
  chord_error (PlatypusHermitianTesting.curve_isGreatest hA.isHermitian hB)
    (fun q => PlatypusSpectralMeasure.state_test_probability hA htr q.prop) hxy hs

private theorem positiveTrace_eq_of_matrix_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M N : Matrix ι ι ℂ} (he : M = N) (hM : M.IsHermitian) (hN : N.IsHermitian) :
    PlatypusHockeyScaling.positiveTrace hM = PlatypusHockeyScaling.positiveTrace hN := by
  subst N
  rfl

theorem curve_eq_reverse_profile {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) (t : ℝ) :
    PlatypusHermitianTesting.curve hB hA.neg t =
      PlatypusMidpointProfile.profile hA hB (-t) := by
  unfold PlatypusHermitianTesting.curve PlatypusMidpointProfile.profile
  change PlatypusHockeyScaling.positiveTrace _ = PlatypusHockeyScaling.positiveTrace _
  apply positiveTrace_eq_of_matrix_eq
  push_cast
  rw [neg_smul, sub_neg_eq_add, sub_eq_add_neg, add_comm]
  simp only [neg_neg]

theorem profile_chord_error {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℂ} (hA : A.IsHermitian) (hB : B.PosSemidef)
    (htr : B.trace = 1) {x y s : ℝ} (hxy : x ≤ y) (hs : s ∈ Icc (0:ℝ) 1) :
    let h := PlatypusMidpointProfile.profile hA hB.isHermitian
    let t := (1-s)*x+s*y
    let v := (1-s)*h x+s*h y
    h t ≤ v ∧ v - h t ≤ (y-x)/4 := by
  dsimp only
  have hs' : 1-s ∈ Icc (0:ℝ) 1 := ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hz := density_chord_error hB hA.neg htr (x := -y) (y := -x) (s := 1-s)
    (neg_le_neg hxy) hs'
  dsimp only at hz
  simp only [curve_eq_reverse_profile hA hB.isHermitian, neg_neg] at hz
  have ht : -((1-(1-s))*(-y)+(1-s)*(-x)) = (1-s)*x+s*y := by ring
  rw [ht, show 1-(1-s)=s by ring] at hz
  constructor <;> linarith [hz.1, hz.2]

theorem profile_chord_error_shape {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℂ} (hA : A.IsHermitian) (hB : B.PosSemidef)
    (htr : B.trace = 1) {x y s : ℝ} (hxy : x ≤ y) (hs : s ∈ Icc (0:ℝ) 1) :
    let h := PlatypusMidpointProfile.profile hA hB.isHermitian
    let t := (1-s)*x+s*y
    let v := (1-s)*h x+s*h y
    h t ≤ v ∧ v - h t ≤ s*(1-s)*(y-x) := by
  dsimp only
  have hs' : 1-s ∈ Icc (0:ℝ) 1 := ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hz := chord_error_shape (PlatypusHermitianTesting.curve_isGreatest hB.isHermitian hA.neg)
    (fun q => PlatypusSpectralMeasure.state_test_probability hB htr q.prop)
    (x := -y) (y := -x) (s := 1-s)
    (neg_le_neg hxy) hs'
  dsimp only at hz
  simp only [curve_eq_reverse_profile hA hB.isHermitian, neg_neg] at hz
  have ht : -((1-(1-s))*(-y)+(1-s)*(-x)) = (1-s)*x+s*y := by ring
  rw [ht, show 1-(1-s)=s by ring] at hz
  constructor
  · linarith [hz.1]
  · calc
      _ ≤ (1-s)*s*(-x- -y) := by linarith [hz.2]
      _ = _ := by ring

/-- At the singular first cell, dividing the interpolation error by
the integration variable still leaves a uniformly bounded error. -/
theorem profile_first_weighted_error {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℂ} (hA : A.IsHermitian) (hB : B.PosSemidef)
    (htr : B.trace = 1) {w t : ℝ} (hw : 0 < w) (ht : 0 < t) (htw : t ≤ w) :
    let h := PlatypusMidpointProfile.profile hA hB.isHermitian
    let v := (1-t/w)*h 0+(t/w)*h w
    0 ≤ (v-h t)/t ∧ (v-h t)/t ≤ 1-t/w := by
  dsimp only
  have hs : t/w ∈ Icc (0:ℝ) 1 :=
    ⟨div_nonneg ht.le hw.le, (div_le_iff₀ hw).2 (by simpa using htw)⟩
  have he := div_mul_cancel₀ t hw.ne'
  have z := profile_chord_error_shape hA hB htr (x := 0) (y := w) hw.le hs
  dsimp only at z
  simp only [mul_zero, zero_add, sub_zero, he] at z
  refine ⟨div_nonneg (sub_nonneg.mpr z.1) ht.le, (div_le_iff₀ ht).mpr ?_⟩
  refine z.2.trans_eq ?_
  calc
    t/w*(1-t/w)*w = (1-t/w)*(t/w*w) := by ring
    _ = _ := by rw [he]

#print axioms chord_error
#print axioms density_chord_error
#print axioms profile_chord_error
#print axioms profile_chord_error_shape
#print axioms profile_first_weighted_error
end PlatypusTestingGridError
end

/- PlatypusSlopeJumps -/
section
/-! A finite profile's slope jumps give normalized classical weights.
Nothing here assumes that the original quantum profile is piecewise linear. -/
namespace PlatypusSlopeJumps
open Finset
open scoped BigOperators

theorem sum_difference (g : ℕ → ℝ) (n : ℕ) :
    (∑ i ∈ range n, (g (i+1)-g i)) = g n-g 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih]
    ring

theorem weighted_summation_by_parts (s x : ℕ → ℝ) (n : ℕ) :
    (∑ i ∈ range n, (s (i+1)-s i)*x i) =
      s n*x n-s 0*x 0-(∑ i ∈ range n, s (i+1)*(x (i+1)-x i)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, sum_range_succ, ih]
    ring

noncomputable def q (s : ℕ → ℝ) (i : ℕ) : ℝ := s (i+1)-s i
noncomputable def p (s x : ℕ → ℝ) (i : ℕ) : ℝ := q s i*x i

theorem q_nonneg (s : ℕ → ℝ) (hs : Monotone s) (i : ℕ) : 0 ≤ q s i :=
  sub_nonneg.mpr (hs (Nat.le_succ i))

theorem q_total (s : ℕ → ℝ) {n : ℕ} (hs0 : s 0 = -1) (hsn : s n = 0) :
    (∑ i ∈ range n, q s i) = 1 := by
  unfold q
  rw [sum_difference, hs0, hsn]
  norm_num

theorem p_total_with_atom (s x h : ℕ → ℝ) {n : ℕ}
    (hx0 : x 0 = 0) (hsn : s n = 0) (hh0 : h 0 = 1)
    (hstep : ∀ i < n, s (i+1)*(x (i+1)-x i) = h (i+1)-h i) :
    h n + ∑ i ∈ range n, p s x i = 1 := by
  unfold p q
  have ha : (∑ i ∈ range n, s (i+1)*(x (i+1)-x i)) =
      ∑ i ∈ range n, (h (i+1)-h i) := by
    apply sum_congr rfl
    intro i hi
    exact hstep i (mem_range.mp hi)
  rw [weighted_summation_by_parts, ha, sum_difference, hx0, hsn, hh0]
  ring

/-- Regrouping at any knot gives the original grid value. The additional atom
has first-state weight h(n) and second-state weight zero. -/
theorem grid_profile (s x h : ℕ → ℝ) {n j : ℕ} (hj : j ≤ n)
    (hx : Monotone x) (hsn : s n = 0)
    (hstep : ∀ i < n, s (i+1)*(x (i+1)-x i) = h (i+1)-h i) :
    h n + ∑ i ∈ range n, q s i * max (x i-x j) 0 = h j := by
  let z : ℕ → ℝ := fun i => max (x i-x j) 0
  let g : ℕ → ℝ := fun i => if i ≤ j then h j else h i
  change h n + ∑ i ∈ range n, (s (i+1)-s i)*z i = h j
  have hz0 : z 0 = 0 := by
    dsimp only [z]
    exact max_eq_right (sub_nonpos.mpr (hx (Nat.zero_le j)))
  have hg0 : g 0 = h j := ite_eq_left (Nat.zero_le j)
  have hgn : g n = h n := by
    dsimp only [g]
    split_ifs with ha
    · rw [Nat.le_antisymm hj ha]
    · rfl
  have ha : (∑ i ∈ range n, s (i+1)*(z (i+1)-z i)) =
      ∑ i ∈ range n, (g (i+1)-g i) := by
    apply sum_congr rfl
    intro i hi
    have hi' := mem_range.mp hi
    by_cases hj' : i < j
    · have h1 : i+1 ≤ j := hj'
      have h0 : i ≤ j := Nat.le_of_lt hj'
      have z1 : z (i+1) = 0 := max_eq_right (sub_nonpos.mpr (hx h1))
      have z0 : z i = 0 := max_eq_right (sub_nonpos.mpr (hx h0))
      simp [z1,z0,g,h1,h0]
    · have h0 : j ≤ i := Nat.le_of_not_gt hj'
      have h1 : j ≤ i+1 := h0.trans (Nat.le_succ i)
      have z0 : z i = x i-x j := max_eq_left (sub_nonneg.mpr (hx h0))
      have z1 : z (i+1) = x (i+1)-x j := max_eq_left (sub_nonneg.mpr (hx h1))
      have g0 : g i = h i := by
        dsimp only [g]
        split_ifs with hb
        · rw [Nat.le_antisymm h0 hb]
        · rfl
      have g1 : g (i+1) = h (i+1) := ite_eq_right (by omega)
      rw [z0,z1,g0,g1,show x (i+1)-x j-(x i-x j)=x (i+1)-x i by ring]
      exact hstep i hi'
  rw [weighted_summation_by_parts, ha, sum_difference, hsn, hz0, hgn, hg0]
  ring

/-- Nonnegative slope weights really are classical hockey sticks:
the first-state mass is q_i*x_i and the second-state mass is q_i. -/
theorem hockey_of_weight (s x : ℕ → ℝ) (hs : Monotone s) (i : ℕ) (t : ℝ) :
    max (p s x i-t*q s i) 0 = q s i*max (x i-t) 0 := by
  rw [p, show q s i*x i-t*q s i=q s i*(x i-t) by ring, mul_max_of_nonneg _ _ (q_nonneg s hs i), mul_zero]

theorem hinge_is_affine_on_cell (x : ℕ → ℝ) (hx : Monotone x)
    (i j : ℕ) {u : ℝ} (hu₀ : 0 ≤ u) (hu₁ : u ≤ 1) :
    max (x i-((1-u)*x j+u*x (j+1))) 0 =
      (1-u)*max (x i-x j) 0+u*max (x i-x (j+1)) 0 := by
  have hv : 0 ≤ 1-u := sub_nonneg.mpr hu₁
  have hh := sub_nonneg.mpr (hx (Nat.le_succ j))
  have hl : x j ≤ (1-u)*x j+u*x (j+1) := by
    nlinarith [mul_nonneg hu₀ hh]
  have hr : (1-u)*x j+u*x (j+1) ≤ x (j+1) := by
    nlinarith [mul_nonneg hv hh]
  by_cases hi : i ≤ j
  · have h0 := hx hi
    have h1 := hx (hi.trans (Nat.le_succ j))
    rw [max_eq_right (sub_nonpos.mpr (h0.trans hl)), max_eq_right (sub_nonpos.mpr h0),
      max_eq_right (sub_nonpos.mpr h1)]
    ring
  · have h1 := hx (show j+1 ≤ i by omega)
    have h0 := (hx (Nat.le_succ j)).trans h1
    rw [max_eq_left (sub_nonneg.mpr (hr.trans h1)), max_eq_left (sub_nonneg.mpr h0),
      max_eq_left (sub_nonneg.mpr h1)]
    ring

theorem classical_chord (s x h : ℕ → ℝ) {n j : ℕ} (hj : j < n)
    (hs : Monotone s) (hx : Monotone x) (hsn : s n = 0)
    (hstep : ∀ i < n, s (i+1)*(x (i+1)-x i) = h (i+1)-h i)
    {u : ℝ} (hu₀ : 0 ≤ u) (hu₁ : u ≤ 1) :
    let t := (1-u)*x j+u*x (j+1)
    h n + ∑ i ∈ range n, max (p s x i-t*q s i) 0 =
      (1-u)*h j+u*h (j+1) := by
  dsimp only
  simp_rw [hockey_of_weight s x hs, hinge_is_affine_on_cell x hx _ j hu₀ hu₁]
  have he : (∑ i ∈ range n, q s i*((1-u)*max (x i-x j) 0+u*max (x i-x (j+1)) 0)) =
      (1-u)*(∑ i ∈ range n, q s i*max (x i-x j) 0) +
      u*(∑ i ∈ range n, q s i*max (x i-x (j+1)) 0) := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    ring
  rw [he]
  have h₀ := grid_profile s x h (Nat.le_of_lt hj) hx hsn hstep
  have h₁ := grid_profile s x h (show j+1≤n from hj) hx hsn hstep
  linear_combination (1-u)*h₀+u*h₁

/-- The finite pair is normalized and nonnegative, including the first-only
terminal atom. The same masses already realize each interpolation cell. -/
theorem classical_weights (s x h : ℕ → ℝ) {n : ℕ}
    (hs : Monotone s) (hx : Monotone x) (hx0 : x 0 = 0)
    (hs0 : s 0 = -1) (hsn : s n = 0) (hh0 : h 0 = 1) (hhn : 0 ≤ h n)
    (hstep : ∀ i < n, s (i+1)*(x (i+1)-x i) = h (i+1)-h i) :
    (∀ i, 0 ≤ p s x i ∧ 0 ≤ q s i) ∧
      (0 ≤ h n ∧ h n + ∑ i ∈ range n, p s x i = 1) ∧
      (∑ i ∈ range n, q s i) = 1 := by
  refine ⟨?_, ⟨hhn, p_total_with_atom s x h hx0 hsn hh0 hstep⟩, q_total s hs0 hsn⟩
  intro i
  have hi : 0 ≤ x i := by simpa only [hx0] using hx (Nat.zero_le i)
  exact ⟨mul_nonneg (q_nonneg s hs i) hi, q_nonneg s hs i⟩

#print axioms q_total
#print axioms p_total_with_atom
#print axioms grid_profile
#print axioms hockey_of_weight
#print axioms classical_chord
#print axioms classical_weights
end PlatypusSlopeJumps
end

/- PlatypusProfileSlopes -/
section
namespace PlatypusProfileSlopes
open Set PlatypusMidpointProfile PlatypusTestingGridError
open scoped ComplexOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem profile_secant {A B : Matrix ι ι ℂ} (hA : A.IsHermitian) (hB : B.PosSemidef)
    (htr : B.trace = 1) {a b : ℝ} (hab : a ≤ b) :
    let h := profile hA hB.isHermitian
    ((-(b-a)) ≤ h b - h a ∧ h b - h a ≤ 0) := by
  dsimp only
  have hz := PlatypusSpectralMeasure.density_curve_secant hB hA.neg htr (neg_le_neg hab)
  simp only [curve_eq_reverse_profile hA hB.isHermitian, neg_neg] at hz
  constructor <;> linarith [hz.1,hz.2]

theorem profile_slope_order {A B : Matrix ι ι ℂ} (hA : A.IsHermitian) (hB : B.PosSemidef)
    (htr : B.trace = 1) {a b c : ℝ} (hab : a < b) (hbc : b < c) :
    let h := profile hA hB.isHermitian
    (h b-h a)/(b-a) ≤ (h c-h b)/(c-b) := by
  dsimp only
  have hac := hab.trans hbc
  let u := (b-a)/(c-a)
  have hcb : c-a ≠ 0 := (sub_pos.mpr hac).ne'
  have huc : u*(c-a)=b-a := div_mul_cancel₀ _ hcb
  have hu : u ∈ Icc (0:ℝ) 1 := by
    constructor
    · exact div_nonneg (sub_nonneg.mpr hab.le) (sub_nonneg.mpr hac.le)
    · apply (div_le_iff₀ (sub_pos.mpr hac)).2
      linarith
  have hx : (1-u)*a+u*c=b := by
    calc
      _ = a+u*(c-a) := by ring
      _ = _ := by rw [huc]; ring
  have hv : (1-u)*(c-a)=c-b := by linarith
  obtain ⟨hle,_⟩ := profile_chord_error hA hB htr hac.le hu
  rw [hx] at hle
  apply (div_le_div_iff₀ (sub_pos.mpr hab) (sub_pos.mpr hbc)).2
  have hl := mul_le_mul_of_nonneg_right hle (sub_nonneg.mpr hac.le)
  have he : ((1-u)*profile hA hB.isHermitian a+u*profile hA hB.isHermitian c)*(c-a) =
      (c-b)*profile hA hB.isHermitian a+(b-a)*profile hA hB.isHermitian c := by
    rw [add_mul, mul_right_comm (1-u), mul_right_comm u, hv, huc]
  rw [he] at hl
  nlinarith

#print axioms profile_secant
#print axioms profile_slope_order
end PlatypusProfileSlopes
end

/- PlatypusSampledGrid -/
section
namespace PlatypusSampledGrid
open Finset Set PlatypusMidpointProfile PlatypusSlopeJumps PlatypusProfileSlopes
open PlatypusInertiaResolvent PlatypusHockeyScaling PlatypusInertiaHermitian PlatypusHermitianTesting
open PlatypusTestingGridError
open scoped ComplexOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def slopes (f x : ℕ → ℝ) (n : ℕ) : ℕ → ℝ
  | 0 => -1
  | i+1 => if i < n then (f (i+1)-f i)/(x (i+1)-x i) else 0

theorem profile_zero {A B : Matrix ι ι ℂ} (hA : A.PosSemidef) (hB : B.IsHermitian)
    (htr : A.trace = 1) : profile hA.isHermitian hB 0 = 1 := by
  have h := positiveTrace_effectValues (hA.isHermitian.sub (smul_hermitian hB 0))
  have he : A - ((0 : ℝ) : ℂ) • B = A := by simp
  let z := profile hA.isHermitian hB 0
  change IsGreatest (effectValues (A - ((0:ℝ):ℂ) • B)) z at h
  have hw := Eq.mp (congrArg (fun M => IsGreatest (effectValues M) z) he) h
  have hz := hw.unique (positiveTrace_effectValues hA.isHermitian)
  exact hz.trans (by rw [positiveTrace_psd hA,htr]; simp)

theorem slopes_monotone {A B : Matrix ι ι ℂ} (hA : A.IsHermitian) (hB : B.PosSemidef)
    (htr : B.trace = 1) (x : ℕ → ℝ) (hx : StrictMono x) (n : ℕ) :
    Monotone (slopes (fun i => profile hA hB.isHermitian (x i)) x n) := by
  apply monotone_nat_of_le_succ
  intro i
  cases i with
  | zero =>
    simp only [slopes, Nat.zero_add]
    split_ifs with h
    · apply (le_div_iff₀ (sub_pos.mpr (hx (Nat.lt_succ_self 0)))).2
      linarith [(profile_secant hA hB htr (hx.monotone (Nat.zero_le 1))).1]
    · norm_num
  | succ i =>
    simp only [slopes]
    by_cases hj : i+1 < n
    · have hi : i < n := by omega
      rw [ite_eq_left hi, ite_eq_left hj]
      exact profile_slope_order hA hB htr (hx (Nat.lt_succ_self i))
        (hx (Nat.lt_succ_self (i+1)))
    · rw [ite_eq_right hj]
      split_ifs with hi
      · exact div_nonpos_of_nonpos_of_nonneg
          (profile_secant hA hB htr (hx.monotone (Nat.le_succ i))).2
          (sub_nonneg.mpr (hx.monotone (Nat.le_succ i)))
      · exact le_rfl

/-- An actual pair of unit-trace PSD matrices admits an exact finite classical
realization of its sampled chords, with a controlled error inside each cell. -/
theorem sampled_grid {A B : Matrix ι ι ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef)
    (ha : A.trace = 1) (hb : B.trace = 1) (x : ℕ → ℝ) (hx : StrictMono x)
    (hx0 : x 0 = 0) (n : ℕ) :
    let f := profile hA.isHermitian hB.isHermitian
    ∃ P Q : ℕ → ℝ, (∀ i, 0 ≤ P i ∧ 0 ≤ Q i) ∧
      f (x n) + (∑ i ∈ range (n+1), P i) = 1 ∧
      (∑ i ∈ range (n+1), Q i) = 1 ∧ 0 ≤ f (x n) ∧
      ∀ j < n, ∀ u ∈ Icc (0:ℝ) 1,
        let t := (1-u)*x j+u*x (j+1)
        let c := f (x n) + ∑ i ∈ range (n+1), max (P i-t*Q i) 0
        c = (1-u)*f (x j)+u*f (x (j+1)) ∧
          f t ≤ c ∧ c-f t ≤ u*(1-u)*(x (j+1)-x j) := by
  dsimp only
  let f := profile hA.isHermitian hB.isHermitian
  let s := slopes (fun i => f (x i)) x n
  let g := fun i => f (x (min i n))
  have hs : Monotone s := slopes_monotone hA.isHermitian hB hb x hx n
  have h0 : s 0 = -1 := rfl
  have hsN : s (n+1) = 0 := by simp [s,slopes]
  have hg : ∀ i ≤ n, g i = f (x i) := fun i hi => by simp [g, Nat.min_eq_left hi]
  have hgN : g (n+1) = f (x n) := by simp [g]
  have hg0 : g 0 = 1 := by rw [hg _ (Nat.zero_le n),hx0]; exact profile_zero hA _ ha
  have hfN : 0 ≤ f (x n) := by
    unfold f profile positiveTrace PlatypusTestingCurve.posTrace
    exact Finset.sum_nonneg (fun _ _ => le_max_left 0 _)
  have hgN₀ : 0 ≤ g (n+1) := hgN.symm ▸ hfN
  have step : ∀ i < n+1, s (i+1)*(x (i+1)-x i)=g (i+1)-g i := by
    intro i hi
    by_cases h : i < n
    · rw [hg _ (by omega),hg _ h.le]
      simp only [s,slopes,ite_eq_left h]
      exact div_mul_cancel₀ _ (sub_pos.mpr (hx (Nat.lt_succ_self i))).ne'
    · have he : i=n := by omega
      subst i
      rw [hsN,hgN,hg _ le_rfl]
      ring
  obtain ⟨hnn,⟨_,hp⟩,hq⟩ := classical_weights s x g hs hx.monotone hx0 h0 hsN hg0 hgN₀ step
  rw [hgN] at hp
  refine ⟨p s x, q s, hnn,hp,hq,hfN,?_⟩
  intro j hj u hu
  have hc := classical_chord s x g (show j < n+1 by omega) hs hx.monotone hsN step hu.1 hu.2
  dsimp only at hc
  rw [hgN,hg _ hj.le,hg _ (by omega)] at hc
  have he := profile_chord_error_shape hA.isHermitian hB hb (hx.monotone (Nat.le_succ j)) hu
  exact ⟨hc,hc.symm ▸ he.1, hc.symm ▸ he.2⟩

#print axioms profile_zero
#print axioms slopes_monotone
#print axioms sampled_grid
end PlatypusSampledGrid
end

/- PlatypusAffinityDeficiency -/
section
namespace PlatypusAffinityDeficiency
open Finset

/-- For a finite classical pair, its hockey-stick deficiency is the sum of
coordinatewise overlaps at threshold t. The first-only atom cancels. -/
theorem deficiency_eq_sum_min (P Q : ℕ → ℝ) (a : ℝ) (n : ℕ)
    (hP : a+(∑ i ∈ range n, P i)=1) (t : ℝ) :
    1-(a+∑ i ∈ range n, max (P i-t*Q i) 0) =
      ∑ i ∈ range n, min (P i) (t*Q i) := by
  have he : ∀ i, P i-max (P i-t*Q i) 0=min (P i) (t*Q i) := by
    intro i
    by_cases h : P i ≤ t*Q i
    · rw [min_eq_left h,max_eq_right (sub_nonpos.mpr h),sub_zero]
    · have h' := le_of_not_ge h
      rw [min_eq_right h',max_eq_left (sub_nonneg.mpr h')]
      ring
  rw [← hP, add_sub_add_left_eq_sub, ← sum_sub_distrib]
  exact sum_congr rfl (fun i _ => he i)

/-- A uniform bound independent of the number and weights of the atoms.
Multiplication by t^(-3/2) is consequently controlled at both tails. -/
theorem deficiency_bounds (P Q : ℕ → ℝ) (a : ℝ) (n : ℕ)
    (ha : 0 ≤ a) (hn : ∀ i, 0 ≤ P i ∧ 0 ≤ Q i)
    (hp : a+(∑ i ∈ range n, P i)=1) (hq : (∑ i ∈ range n, Q i)=1)
    {t : ℝ} (ht : 0 ≤ t) :
    let d := 1-(a+∑ i ∈ range n, max (P i-t*Q i) 0)
    0 ≤ d ∧ d ≤ min t 1 := by
  dsimp only
  rw [deficiency_eq_sum_min P Q a n hp t]
  refine ⟨sum_nonneg (fun i _ => le_min (hn i).1 (mul_nonneg ht (hn i).2)),le_min ?_ ?_⟩
  · calc
      _ ≤ ∑ i ∈ range n, t*Q i := sum_le_sum (fun i _ => min_le_right _ _)
      _ = t := by rw [← mul_sum,hq,mul_one]
  · calc
      _ ≤ ∑ i ∈ range n, P i := sum_le_sum (fun i _ => min_le_left _ _)
      _ ≤ 1 := by linarith

#print axioms deficiency_eq_sum_min
#print axioms deficiency_bounds
end PlatypusAffinityDeficiency
end

/- PlatypusMatrixDeficiency -/
section
namespace PlatypusMatrixDeficiency
open PlatypusMidpointProfile PlatypusSampledGrid PlatypusProfileSlopes
open PlatypusInertiaHermitian PlatypusHockeyScaling PlatypusHermitianTesting
open scoped ComplexOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem profile_nonneg {A B : Matrix ι ι ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (t : ℝ) : 0 ≤ profile hA hB t := by
  unfold profile positiveTrace PlatypusTestingCurve.posTrace
  exact Finset.sum_nonneg (fun _ _ => le_max_left 0 _)

theorem matrix_deficiency_bounds {A B : Matrix ι ι ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef)
    (ha : A.trace = 1) (hb : B.trace = 1) {t : ℝ} (ht : 0 ≤ t) :
    let d := 1 - profile hA.isHermitian hB.isHermitian t
    0 ≤ d ∧ d ≤ min t 1 := by
  dsimp only
  have h := profile_secant hA.isHermitian hB hb ht
  dsimp only at h
  rw [profile_zero hA hB.isHermitian ha, sub_zero] at h
  exact ⟨by linarith [h.2],le_min (by linarith [h.1]) (by linarith [profile_nonneg hA.isHermitian hB.isHermitian t])⟩

/-- The upper bound for the affinity kernel separates into two integrable
powers, with the apparent singularity reduced by one power at zero. -/
theorem affinity_majorant {t : ℝ} (ht : 0 < t) :
    min t 1 * t ^ (-(3/2):ℝ) =
      if t ≤ 1 then t ^ (-(1/2):ℝ) else t ^ (-(3/2):ℝ) := by
  split_ifs with h
  · rw [min_eq_left h]
    conv_lhs => lhs; rw [← Real.rpow_one t]
    rw [← Real.rpow_add ht]
    norm_num
  · rw [min_eq_right (le_of_not_ge h),one_mul]

#print axioms profile_nonneg
#print axioms matrix_deficiency_bounds
#print axioms affinity_majorant
end PlatypusMatrixDeficiency
end

/- PlatypusUniformGrid -/
section
namespace PlatypusUniformGrid
open Set Finset PlatypusSampledGrid PlatypusMidpointProfile
open scoped ComplexOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def knot (m i : ℕ) : ℝ := (i:ℝ)/((m:ℝ)+1)

theorem knot_strictMono (m : ℕ) : StrictMono (knot m) := by
  intro i j hij
  have hp : 0 < (m:ℝ)+1 := by positivity
  exact (div_lt_div_iff_of_pos_right hp).2 (by exact_mod_cast hij)

/-- A single sequence of uniform finite grids expands to cover every fixed
threshold, with mesh shrinking at rate 1/(m+1). -/
theorem uniform_grid_error {A B : Matrix ι ι ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef)
    (ha : A.trace = 1) (hb : B.trace = 1) (m : ℕ) :
    let f := profile hA.isHermitian hB.isHermitian
    let n := (m+1)*(m+1)
    ∃ P Q : ℕ → ℝ, (∀ i, 0 ≤ P i ∧ 0 ≤ Q i) ∧
      f (knot m n) + (∑ i ∈ range (n+1), P i) = 1 ∧
      (∑ i ∈ range (n+1), Q i) = 1 ∧ 0 ≤ f (knot m n) ∧
      ∀ t ∈ Icc (0:ℝ) (m:ℝ),
        let c := f (knot m n) + ∑ i ∈ range (n+1), max (P i-t*Q i) 0
        f t ≤ c ∧ c-f t ≤ 1/(4*((m:ℝ)+1)) := by
  dsimp only
  let n := (m+1)*(m+1)
  let f := profile hA.isHermitian hB.isHermitian
  let d : ℝ := (m:ℝ)+1
  have hd : 0 < d := by dsimp [d]; positivity
  obtain ⟨P,Q,hn,hp,hq,hfN,hcell⟩ :=
    sampled_grid hA hB ha hb (knot m) (knot_strictMono m) (by simp [knot]) n
  refine ⟨P,Q,hn,hp,hq,hfN,?_⟩
  intro t ht
  let j := ⌊t*d⌋₊
  have hl := Nat.floor_le (mul_nonneg ht.1 hd.le)
  have hr := Nat.lt_floor_add_one (t*d)
  change (j:ℝ) ≤ t*d at hl
  change t*d < (j:ℝ)+1 at hr
  have hnn : (n:ℝ)=d*d := by push_cast [n,d]; rfl
  have hjR : (j:ℝ) < n := by
    rw [hnn]
    apply hl.trans_lt
    apply mul_lt_mul_of_pos_right _ hd
    dsimp [d]
    linarith [ht.2]
  have hj : j < n := by exact_mod_cast hjR
  let u := t*d-(j:ℝ)
  have hu : u ∈ Icc (0:ℝ) 1 := ⟨by dsimp [u]; linarith,by dsimp [u]; linarith⟩
  have hL : knot m j=(j:ℝ)/d := rfl
  have hR : knot m (j+1)=((j:ℝ)+1)/d := by simp [knot,d,Nat.cast_add]
  have hx : (1-u)*knot m j+u*knot m (j+1)=t := by
    rw [hL,hR]
    rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]
    have hnumer : (1-u)*(j:ℝ)+u*((j:ℝ)+1)=t*d := by
      dsimp only [u]
      ring
    rw [hnumer, mul_div_cancel_right₀ _ hd.ne']
  have hwidth : knot m (j+1)-knot m j=1/d := by
    rw [hL,hR,← sub_div]
    ring_nf
  have he := hcell j hj u hu
  dsimp only at he
  rw [hx,hwidth] at he
  refine ⟨he.2.1,he.2.2.trans ?_⟩
  have hu4 : u*(1-u) ≤ 1/4 := by nlinarith [sq_nonneg (u-1/2)]
  calc
    _ ≤ (1/4)*(1/d) := mul_le_mul_of_nonneg_right hu4 (one_div_nonneg.mpr hd.le)
    _ = _ := by change (1/4:ℝ)*(1/d) = 1/(4*d); rw [div_mul_div_comm, one_mul]

/-- The classical hockey sticks converge pointwise on the entire half-line
along one common sequence of finite, normalized probability pairs. -/
theorem uniform_grid_converges {A B : Matrix ι ι ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef)
    (ha : A.trace = 1) (hb : B.trace = 1) :
    let f := profile hA.isHermitian hB.isHermitian
    let n := fun m : ℕ => (m+1)*(m+1)
    ∃ P Q : ℕ → ℕ → ℝ,
      (∀ m i, 0 ≤ P m i ∧ 0 ≤ Q m i) ∧
      (∀ m, f (knot m (n m)) + (∑ i ∈ range (n m+1), P m i) = 1) ∧
      (∀ m, (∑ i ∈ range (n m+1), Q m i) = 1) ∧
      (∀ m, 0 ≤ f (knot m (n m))) ∧
      (∀ t ≥ 0, Filter.Tendsto
        (fun m => f (knot m (n m)) + ∑ i ∈ range (n m+1), max (P m i-t*Q m i) 0)
        Filter.atTop (nhds (f t))) := by
  dsimp only
  have hex := fun m => uniform_grid_error hA hB ha hb m
  dsimp only at hex
  choose P Q h using hex
  refine ⟨P,Q,fun m => (h m).1,fun m => (h m).2.1,fun m => (h m).2.2.1,
    fun m => (h m).2.2.2.1,?_⟩
  intro t ht
  apply Metric.tendsto_atTop.2
  intro ε hε
  obtain ⟨N,hN⟩ := exists_nat_gt (max t (1/(4*ε)))
  refine ⟨N,?_⟩
  intro m hm
  have hmR : (N:ℝ) ≤ m := by exact_mod_cast hm
  have ht' : t ≤ (m:ℝ) := (le_max_left _ _).trans ((le_of_lt hN).trans hmR)
  obtain ⟨hle,herr⟩ := (h m).2.2.2.2 t ⟨ht,ht'⟩
  rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hle)]
  apply herr.trans_lt
  have hc : (1/(4*ε):ℝ) < (m:ℝ)+1 := by
    have h' := (le_max_right t (1/(4*ε))).trans_lt (hN.trans_le hmR)
    linarith
  have hc' := (div_lt_iff₀ (by positivity : 0 < 4*ε)).1 hc
  apply (div_lt_iff₀ (by positivity : 0 < 4*((m:ℝ)+1))).2
  linarith

#print axioms uniform_grid_error
#print axioms uniform_grid_converges
end PlatypusUniformGrid
end

/- PlatypusAffinityPowers -/
section
namespace PlatypusAffinityPowers
open MeasureTheory Set Filter
open scoped Topology

theorem hasDeriv_low {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun x : ℝ => 2 * x ^ (1/2:ℝ)) (t ^ (-(1/2):ℝ)) t := by
  convert (Real.hasDerivAt_rpow_const (p := (1/2:ℝ)) (Or.inl ht.ne')).const_mul 2 using 1
  norm_num
  ring

theorem hasDeriv_high {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun x : ℝ => -2 * x ^ (-(1/2):ℝ)) (t ^ (-(3/2):ℝ)) t := by
  convert (Real.hasDerivAt_rpow_const (p := (-(1/2):ℝ)) (Or.inl ht.ne')).const_mul (-2) using 1
  norm_num
  ring

theorem power_low {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun x : ℝ => x ^ (-(1/2):ℝ)) (Ioc 0 c) ∧
      (∫ x in Ioc 0 c, x ^ (-(1/2):ℝ)) = 2 * c ^ (1/2:ℝ) := by
  have hcont : ContinuousOn (fun x : ℝ => 2 * x ^ (1/2:ℝ)) (Icc 0 c) :=
    (continuous_const.mul (continuous_id.rpow_const (fun _ => Or.inr (by norm_num)))).continuousOn
  have hd : ∀ x ∈ Ioo 0 c, HasDerivAt (fun z : ℝ => 2*z^(1/2:ℝ)) (x^(-(1/2):ℝ)) x :=
    fun _ h => hasDeriv_low h.1
  have h := intervalIntegral.integrableOn_deriv_of_nonneg hcont hd
    (fun x hx => Real.rpow_nonneg hx.1.le _)
  refine ⟨h,?_⟩
  have hint := (intervalIntegrable_iff_integrableOn_Ioc_of_le hc.le).2 h
  have hr := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hc.le hcont hd hint
  rw [intervalIntegral.integral_of_le hc.le] at hr
  rw [hr, Real.zero_rpow (by norm_num : (1/2:ℝ) ≠ 0), mul_zero, sub_zero]

theorem power_high {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun x : ℝ => x ^ (-(3/2):ℝ)) (Ioi c) ∧
      (∫ x in Ioi c, x ^ (-(3/2):ℝ)) = 2 * c ^ (-(1/2):ℝ) := by
  have hd : ∀ x ∈ Ici c, HasDerivAt (fun z : ℝ => -2*z^(-(1/2):ℝ)) (x^(-(3/2):ℝ)) x :=
    fun _ h => hasDeriv_high (hc.trans_le h)
  have hp : ∀ x ∈ Ioi c, 0 ≤ x ^ (-(3/2):ℝ) := fun _ h => Real.rpow_nonneg (hc.trans h).le _
  have hh : Tendsto (fun x : ℝ => -2*x^(-(1/2):ℝ)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/2)).const_mul (-2)
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' hd hp hh,?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hd hp hh]
  ring

#print axioms power_low
#print axioms power_high
end PlatypusAffinityPowers
end

/- PlatypusScalarAffinity -/
section
namespace PlatypusScalarAffinity
open MeasureTheory Set PlatypusAffinityPowers

noncomputable def kernel (P Q t : ℝ) : ℝ := min P (t*Q)*t^(-(3/2):ℝ)

theorem mul_high_eq_low {t : ℝ} (ht : 0 < t) :
    t*t^(-(3/2):ℝ) = t^(-(1/2):ℝ) := by
  conv_lhs => lhs; rw [← Real.rpow_one t]
  rw [← Real.rpow_add ht]
  norm_num

theorem mul_half_inv_eq_half {t : ℝ} (ht : 0 < t) :
    t*t^(-(1/2):ℝ) = t^(1/2:ℝ) := by
  conv_lhs => lhs; rw [← Real.rpow_one t]
  rw [← Real.rpow_add ht]
  norm_num

/-- The exact scalar kernel for classical affinity, including zero weights. -/
theorem scalar_affinity {P Q : ℝ} (hp : 0 ≤ P) (hq : 0 ≤ Q) :
    IntegrableOn (kernel P Q) (Ioi 0) ∧
      (∫ t in Ioi 0, kernel P Q t) = 4*Real.sqrt (P*Q) := by
  by_cases hpz : P = 0
  · subst P
    have he : ∀ t ∈ Ioi (0:ℝ), kernel 0 Q t = 0 := by
      intro t ht
      rw [kernel,min_eq_left (mul_nonneg ht.le hq),zero_mul]
    exact ⟨(integrableOn_zero (s := Ioi (0:ℝ))).congr_fun (fun t ht => (he t ht).symm) measurableSet_Ioi,
      (setIntegral_congr_fun measurableSet_Ioi he).trans (by simp)⟩
  by_cases hqz : Q = 0
  · subst Q
    have he : kernel P 0 = fun _ => 0 := by funext t; simp [kernel,min_eq_right hp]
    simp [he]
  have hp' := lt_of_le_of_ne hp (Ne.symm hpz)
  have hq' := lt_of_le_of_ne hq (Ne.symm hqz)
  let c := P/Q
  have hc : 0 < c := div_pos hp' hq'
  have hcq : c*Q=P := div_mul_cancel₀ P hqz
  have hlo : ∀ t ∈ Ioc 0 c, kernel P Q t = Q*t^(-(1/2):ℝ) := by
    intro t ht
    have hle : t*Q ≤ P := hcq ▸ mul_le_mul_of_nonneg_right ht.2 hq
    rw [kernel,min_eq_right hle]
    calc
      _ = Q*(t*t^(-(3/2):ℝ)) := by ring
      _ = _ := by rw [mul_high_eq_low ht.1]
  have hhi : ∀ t ∈ Ioi c, kernel P Q t = P*t^(-(3/2):ℝ) := by
    intro t ht
    have hle : P ≤ t*Q := hcq ▸ mul_le_mul_of_nonneg_right ht.le hq
    rw [kernel,min_eq_left hle]
  have hil : IntegrableOn (kernel P Q) (Ioc 0 c) :=
    (IntegrableOn.congr_fun ((power_low hc).1.const_mul Q)) (fun t ht => (hlo t ht).symm) measurableSet_Ioc
  have hir : IntegrableOn (kernel P Q) (Ioi c) :=
    (IntegrableOn.congr_fun ((power_high hc).1.const_mul P)) (fun t ht => (hhi t ht).symm) measurableSet_Ioi
  have hi := hil.union hir
  rw [Ioc_union_Ioi_eq_Ioi hc.le] at hi
  refine ⟨hi,?_⟩
  rw [← Ioc_union_Ioi_eq_Ioi hc.le,
      setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hil hir,
      setIntegral_congr_fun measurableSet_Ioc hlo, setIntegral_congr_fun measurableSet_Ioi hhi,
      integral_const_mul, integral_const_mul, (power_low hc).2, (power_high hc).2]
  have hs : Real.sqrt (P*Q) = Q*c^(1/2:ℝ) := by
    rw [← hcq]
    calc
      Real.sqrt (c*Q*Q) = Real.sqrt c * Real.sqrt (Q*Q) := by
        rw [mul_assoc,Real.sqrt_mul hc.le]
      _ = Q*c^(1/2:ℝ) := by rw [Real.sqrt_mul_self hq,Real.sqrt_eq_rpow,mul_comm]
  rw [hs]
  calc
    _ = 2*(Q*c^(1/2:ℝ))+2*Q*(c*c^(-(1/2):ℝ)) := by rw [← hcq]; ring
    _ = _ := by rw [mul_half_inv_eq_half hc]; ring

#print axioms scalar_affinity
end PlatypusScalarAffinity
end

/- PlatypusAffinityLimit -/
section
namespace PlatypusAffinityLimit
open MeasureTheory Set Filter Finset
open PlatypusScalarAffinity PlatypusAffinityDeficiency PlatypusUniformGrid PlatypusMidpointProfile
open scoped Topology ComplexOrder

noncomputable def densityKernel (f : ℝ → ℝ) (t : ℝ) : ℝ := (1-f t)*t^(-(3/2):ℝ)

noncomputable def classicalCurve (a : ℝ) (P Q : ℕ → ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  a + ∑ i ∈ range n, max (P i-t*Q i) 0

theorem classical_kernel (a : ℝ) (P Q : ℕ → ℝ) (n : ℕ)
    (hP : a+(∑ i ∈ range n, P i)=1) (t : ℝ) :
    densityKernel (classicalCurve a P Q n) t = ∑ i ∈ range n, kernel (P i) (Q i) t := by
  rw [densityKernel,classicalCurve,deficiency_eq_sum_min P Q a n hP t,sum_mul]
  rfl

theorem classical_integral (a : ℝ) (P Q : ℕ → ℝ) (n : ℕ)
    (hP : a+(∑ i ∈ range n, P i)=1) (hn : ∀ i, 0 ≤ P i ∧ 0 ≤ Q i) :
    IntegrableOn (densityKernel (classicalCurve a P Q n)) (Ioi 0) ∧
    (∫ t in Ioi 0, densityKernel (classicalCurve a P Q n) t) =
      4*(∑ i ∈ range n, Real.sqrt (P i*Q i)) := by
  have h := fun i => scalar_affinity (hn i).1 (hn i).2
  have hI : ∀ i ∈ range n, Integrable (kernel (P i) (Q i)) (volume.restrict (Ioi 0)) :=
    fun i _ => (h i).1
  have he := funext (classical_kernel a P Q n hP)
  rw [he]
  refine ⟨integrable_finsetSum _ hI,?_⟩
  rw [integral_finsetSum _ hI,mul_sum]
  exact sum_congr rfl (fun i _ => (h i).2)

theorem classical_dominated (a : ℝ) (P Q : ℕ → ℝ) (n : ℕ)
    (ha : 0 ≤ a) (hP : a+(∑ i ∈ range n, P i)=1)
    (hQ : (∑ i ∈ range n, Q i)=1) (hn : ∀ i, 0 ≤ P i ∧ 0 ≤ Q i)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖densityKernel (classicalCurve a P Q n) t‖ ≤ kernel 1 1 t := by
  have h := deficiency_bounds P Q a n ha hn hP hQ ht
  change 0 ≤ 1-classicalCurve a P Q n t ∧ 1-classicalCurve a P Q n t ≤ min t 1 at h
  have hp := Real.rpow_nonneg ht (-(3/2):ℝ)
  rw [Real.norm_eq_abs,densityKernel,abs_of_nonneg (mul_nonneg h.1 hp),kernel,mul_one,min_comm]
  exact mul_le_mul_of_nonneg_right h.2 hp

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Along a single sequence of finite classical pairs, the classical
Hellinger affinity tends to one quarter of the actual matrix testing integral. -/
theorem matrix_affinity_limit {A B : Matrix ι ι ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef)
    (ha : A.trace = 1) (hb : B.trace = 1) :
    let f := profile hA.isHermitian hB.isHermitian
    let n := fun m : ℕ => (m+1)*(m+1)
    ∃ P Q : ℕ → ℕ → ℝ,
      (∀ m i, 0 ≤ P m i ∧ 0 ≤ Q m i) ∧
      (∀ m, f (knot m (n m)) + (∑ i ∈ range (n m+1), P m i) = 1) ∧
      (∀ m, (∑ i ∈ range (n m+1), Q m i) = 1) ∧
      (∀ m, 0 ≤ f (knot m (n m))) ∧
      (∀ t ≥ 0, Tendsto (fun m => classicalCurve (f (knot m (n m))) (P m) (Q m) (n m+1) t)
        atTop (𝓝 (f t))) ∧
      Tendsto (fun m => ∑ i ∈ range (n m+1), Real.sqrt (P m i*Q m i))
        atTop (𝓝 ((∫ t in Ioi 0, densityKernel f t)/4)) := by
  dsimp only
  let f := profile hA.isHermitian hB.isHermitian
  let n := fun m : ℕ => (m+1)*(m+1)
  obtain ⟨P,Q,hn,hP,hQ,hA₀,hconv⟩ := uniform_grid_converges hA hB ha hb
  refine ⟨P,Q,hn,hP,hQ,hA₀,hconv,?_⟩
  let C := fun m => classicalCurve (f (knot m (n m))) (P m) (Q m) (n m+1)
  have hc := fun m => classical_integral (f (knot m (n m))) (P m) (Q m) (n m+1) (hP m) (hn m)
  have hm := (scalar_affinity (P := 1) (Q := 1) zero_le_one zero_le_one).1
  have hdom : ∀ m, ∀ᵐ t ∂(volume.restrict (Ioi (0:ℝ))), ‖densityKernel (C m) t‖ ≤ kernel 1 1 t := by
    intro m
    apply (ae_restrict_iff' measurableSet_Ioi).2
    exact Filter.Eventually.of_forall (fun t ht => classical_dominated _ _ _ _ (hA₀ m) (hP m) (hQ m) (hn m) ht.le)
  have hpt : ∀ᵐ t ∂(volume.restrict (Ioi (0:ℝ))),
      Tendsto (fun m => densityKernel (C m) t) atTop (𝓝 (densityKernel f t)) := by
    apply (ae_restrict_iff' measurableSet_Ioi).2
    refine Filter.Eventually.of_forall (fun t ht => ?_)
    exact ((tendsto_const_nhds.sub (hconv t ht.le)).mul_const (t^(-(3/2):ℝ)))
  have hv := tendsto_integral_of_dominated_convergence (kernel 1 1)
    (fun m => (hc m).1.aestronglyMeasurable) hm hdom hpt
  have he := hv.div_const 4
  apply he.congr'
  exact Filter.Eventually.of_forall (fun m => by dsimp only; rw [(hc m).2]; ring)

#print axioms classical_integral
#print axioms matrix_affinity_limit
end PlatypusAffinityLimit
end

/- PlatypusMidpointCorrectionBound -/
section
namespace PlatypusMidpointCorrectionBound
open PlatypusMatrixDeficiency PlatypusAffinityDeficiency PlatypusAffinityLimit PlatypusMidpointProfile
open scoped ComplexOrder

/-- A normalized testing curve correction is bounded at both endpoints,
uniformly for finite classical curves and the true matrix curve. -/
theorem correction_bounds {t v : ℝ}
    (hd : 0 ≤ 1-v ∧ 1-v ≤ min t 1) :
    0 ≤ v - max (1-t) 0 ∧ v - max (1-t) 0 ≤ min t 1 := by
  have h0 : 0 ≤ v := by linarith [hd.2.trans (min_le_right t 1)]
  have h1 : v ≤ 1 := by linarith [hd.1]
  have h2 : 1-t ≤ v := by linarith [hd.2.trans (min_le_left t 1)]
  refine ⟨sub_nonneg.mpr (max_le h2 h0), le_min ?_ ?_⟩
  · linarith [le_max_left (1-t) (0:ℝ)]
  · linarith [le_max_right (1-t) (0:ℝ)]

theorem matrix_correction_bounds {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef)
    (ha : A.trace = 1) (hb : B.trace = 1) {t : ℝ} (ht : 0 ≤ t) :
    let v := profile hA.isHermitian hB.isHermitian t
    0 ≤ v - max (1-t) 0 ∧ v - max (1-t) 0 ≤ min t 1 :=
  correction_bounds (matrix_deficiency_bounds hA hB ha hb ht)

theorem normalized_midpoint_weight_le_affinity_weight {t : ℝ} (ht : 0 < t) :
    1/(t*(1+t)^2) ≤ t^(-(3/2):ℝ) := by
  have hs : Real.sqrt t ≤ 1+t := by
    nlinarith [Real.sq_sqrt ht.le,sq_nonneg (Real.sqrt t-1/2)]
  have hx : Real.sqrt t ≤ (1+t)^2 := by
    nlinarith [sq_nonneg t]
  have hr : t^(-(3/2):ℝ)*(t*Real.sqrt t)=1 := by
    rw [Real.sqrt_eq_rpow]
    conv_lhs => rhs; lhs; rw [← Real.rpow_one t]
    rw [← Real.rpow_add ht,← Real.rpow_add ht]
    norm_num
  apply (div_le_iff₀ (by positivity)).2
  calc
    1 = t^(-(3/2):ℝ)*(t*Real.sqrt t) := hr.symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hx ht.le)
      (Real.rpow_nonneg ht.le _)

#print axioms matrix_correction_bounds
#print axioms normalized_midpoint_weight_le_affinity_weight
end PlatypusMidpointCorrectionBound
end

/- PlatypusNormalizedEntropyLimit -/
section
namespace PlatypusNormalizedEntropyLimit
open MeasureTheory Set Filter Finset
open PlatypusScalarAffinity PlatypusMidpointCorrectionBound PlatypusAffinityDeficiency
open PlatypusAffinityLimit PlatypusUniformGrid PlatypusMidpointProfile
open scoped Topology ComplexOrder

noncomputable def corrected (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  (f t-max (1-t) 0)/(t*(1+t)^2)

theorem corrected_dominated {t v : ℝ} (ht : 0 < t)
    (hd : 0 ≤ 1-v ∧ 1-v ≤ min t 1) :
    ‖(v-max (1-t) 0)/(t*(1+t)^2)‖ ≤ kernel 1 1 t := by
  have h := correction_bounds hd
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg h.1 (by positivity)),
    div_eq_mul_inv,← one_div, kernel,mul_one,min_comm]
  exact mul_le_mul h.2 (normalized_midpoint_weight_le_affinity_weight ht)
    (one_div_nonneg.mpr (by positivity)) (le_min ht.le zero_le_one)

theorem classical_measurable (a : ℝ) (P Q : ℕ → ℝ) (n : ℕ) :
    Measurable (classicalCurve a P Q n) := by
  unfold classicalCurve
  fun_prop

theorem corrected_measurable {f : ℝ → ℝ} (h : Measurable f) : Measurable (corrected f) := by
  unfold corrected
  fun_prop

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Corrected normalized entropy integrals converge on the *same* sequence
whose classical affinities converge. This is a statement about the rational
weight; the conversion from midpoint relative entropy is a separate step. -/
theorem simultaneous_limits {A B : Matrix ι ι ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef)
    (ha : A.trace = 1) (hb : B.trace = 1) :
    let f := profile hA.isHermitian hB.isHermitian
    let n := fun m : ℕ => (m+1)*(m+1)
    ∃ P Q : ℕ → ℕ → ℝ,
      (∀ m i, 0 ≤ P m i ∧ 0 ≤ Q m i) ∧
      (∀ m, f (knot m (n m)) + (∑ i ∈ range (n m+1), P m i) = 1) ∧
      (∀ m, (∑ i ∈ range (n m+1), Q m i) = 1) ∧
      (∀ m, 0 ≤ f (knot m (n m))) ∧
      Tendsto (fun m => ∑ i ∈ range (n m+1), Real.sqrt (P m i*Q m i))
        atTop (𝓝 ((∫ t in Ioi 0, densityKernel f t)/4)) ∧
      Tendsto (fun m => ∫ t in Ioi 0,
        corrected (classicalCurve (f (knot m (n m))) (P m) (Q m) (n m+1)) t)
        atTop (𝓝 (∫ t in Ioi 0, corrected f t)) := by
  dsimp only
  let f := profile hA.isHermitian hB.isHermitian
  let n := fun m : ℕ => (m+1)*(m+1)
  obtain ⟨P,Q,hn,hP,hQ,hA₀,hconv,haff⟩ := matrix_affinity_limit hA hB ha hb
  refine ⟨P,Q,hn,hP,hQ,hA₀,haff,?_⟩
  let C := fun m => classicalCurve (f (knot m (n m))) (P m) (Q m) (n m+1)
  have hm := (scalar_affinity (P := 1) (Q := 1) zero_le_one zero_le_one).1
  have hdom : ∀ m, ∀ᵐ t ∂(volume.restrict (Ioi (0:ℝ))), ‖corrected (C m) t‖ ≤ kernel 1 1 t := by
    intro m
    apply (ae_restrict_iff' measurableSet_Ioi).2
    refine Filter.Eventually.of_forall (fun t ht => ?_)
    exact corrected_dominated ht (deficiency_bounds (P m) (Q m) _ _ (hA₀ m) (hn m) (hP m) (hQ m) ht.le)
  have hpt : ∀ᵐ t ∂(volume.restrict (Ioi (0:ℝ))),
      Tendsto (fun m => corrected (C m) t) atTop (𝓝 (corrected f t)) := by
    apply (ae_restrict_iff' measurableSet_Ioi).2
    refine Filter.Eventually.of_forall (fun t ht => ?_)
    exact ((hconv t ht.le).sub_const (max (1-t) 0)).div_const (t*(1+t)^2)
  exact tendsto_integral_of_dominated_convergence (kernel 1 1)
    (fun m => (corrected_measurable (classical_measurable _ _ _ _)).aestronglyMeasurable) hm hdom hpt

#print axioms simultaneous_limits
end PlatypusNormalizedEntropyLimit
end

/- PlatypusMidpointTail -/
section
namespace PlatypusMidpointTail
open Matrix Set PlatypusSpectralEffects PlatypusHockeyScaling PlatypusFrenkelDPI
open PlatypusFrenkelEntropy PlatypusFrenkelMidpoint PlatypusMidpointProfile PlatypusMatrixLogWeights
open PlatypusFrenkelMeasurable PlatypusInertiaResolvent
open scoped ComplexOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem pairing_midpoint (A B P : CMat ι) :
    pairing (midpoint A B) P = (pairing A P + pairing B P) / 2 := by
  rw [PlatypusFrenkelMidpoint.midpoint, pairing_real_smul]
  have h : pairing (A + B) P = pairing A P + pairing B P := by
    simp only [pairing, Matrix.add_apply, add_mul, Finset.sum_add_distrib, Complex.add_re]
  rw [h]
  ring

theorem midpoint_profile_tail {A B : CMat ι} (hA : A.PosSemidef) (hB : B.PosSemidef)
    {t : ℝ} (ht : 2 ≤ t) :
    profile hA.isHermitian (midpoint_psd hA hB).isHermitian t = 0 := by
  unfold profile
  let H := hA.isHermitian.sub (smul_hermitian (midpoint_psd hA hB).isHermitian t)
  have hmax := positiveTrace_effectValues H
  obtain ⟨P,hP,hEq⟩ := hmax.1
  change positiveTrace H = pairing (A - (t : ℂ) • midpoint A B) P at hEq
  rw [pairing_sub, pairing_real_smul, pairing_midpoint] at hEq
  apply le_antisymm
  · have ha := pairing_psd_nonneg hA hP
    have hb := pairing_psd_nonneg hB hP
    have hh : 0 ≤ (t-2) * pairing A P := mul_nonneg (by linarith) ha
    have hh' : 0 ≤ t * pairing B P := mul_nonneg (by linarith) hb
    linarith
  · exact Finset.sum_nonneg (fun _ _ => le_max_left 0 _)

theorem midpoint_corrected_integrand_tail {A B : CMat ι}
    (hA : A.PosSemidef) (hB : B.PosSemidef) {t : ℝ} (ht : 2 ≤ t) :
    hockeyDifference A (midpoint A B) hA.isHermitian (midpoint_psd hA hB).isHermitian t = 0 := by
  rw [corrected_integrand hA (midpoint_psd hA hB).isHermitian (by linarith)]
  have hz := midpoint_profile_tail hA hB ht
  unfold profile at hz
  rw [hz, max_eq_left (show 1-t ≤ 0 by linarith)]
  simp

#print axioms midpoint_profile_tail
#print axioms midpoint_corrected_integrand_tail
end PlatypusMidpointTail
end

/- PlatypusNormalizedMidpoint -/
section
namespace PlatypusNormalizedMidpoint
open Set MeasureTheory Matrix
open PlatypusMidpointProfile PlatypusMidpointTail PlatypusFrenkelMidpoint
open PlatypusFrenkelEntropy PlatypusHockeyScaling PlatypusNormalizedEntropyLimit
open scoped ComplexOrder

noncomputable def subst (u : ℝ) : ℝ := 2*u/(1+u)

theorem subst_deriv {u : ℝ} (hu : 0 < u) :
    HasDerivAt subst (2/(1+u)^2) u := by
  unfold subst
  have h := ((hasDerivAt_const u (2:ℝ)).mul (hasDerivAt_id u)).div
    ((hasDerivAt_const u (1:ℝ)).add (hasDerivAt_id u)) (show 1+u ≠ 0 by positivity)
  change HasDerivAt (fun u : ℝ => 2*u/(1+u))
    (((0*u+2*1)*(1+u)-2*u*(0+1))/(1+u)^2) u at h
  convert h using 1; ring

theorem subst_image : subst '' Ioi (0:ℝ) = Ioo 0 2 := by
  ext t
  constructor
  · rintro ⟨u,hu,rfl⟩
    change 0 < u at hu
    exact ⟨by unfold subst; positivity, (div_lt_iff₀ (by positivity)).2 (by linarith)⟩
  · intro ht
    have hp : 0 < 2-t := sub_pos.mpr ht.2
    refine ⟨t/(2-t), div_pos ht.1 hp, ?_⟩
    unfold subst
    field_simp [hp.ne']; ring

theorem subst_inj : InjOn subst (Ioi (0:ℝ)) := by
  intro u hu v hv h
  change 0 < u at hu
  change 0 < v at hv
  have eq := (div_eq_div_iff (show 1+u ≠ 0 by positivity)
    (show 1+v ≠ 0 by positivity)).1 h
  nlinarith

theorem weight_identity (f : ℝ → ℝ) {u : ℝ} (hu : 0 < u) :
    2/(1+u)^2 * ((1-subst u/2)*f (subst u/(2-subst u))-max 0 (1-subst u)) /
      subst u = corrected f u := by
  have hd : 0 < 1+u := by positivity
  have h₂ : 0 < 2-subst u := sub_pos.mpr ((div_lt_iff₀ hd).2 (by linarith))
  have harg : subst u/(2-subst u) = u := by unfold subst; field_simp [hd.ne', h₂.ne']; ring
  have ha : 1-subst u/2 = 1/(1+u) := by unfold subst; field_simp [hd.ne']; ring
  have hb : 1-subst u = (1/(1+u))*(1-u) := by unfold subst; field_simp [hd.ne']; ring
  have hm : max 0 ((1/(1+u))*(1-u)) = (1/(1+u))*max 0 (1-u) := by
    simpa only [mul_zero] using (mul_max_of_nonneg (0:ℝ) (1-u) (show 0 ≤ 1/(1+u) by positivity)).symm
  rw [harg, ha, hb, hm]
  unfold corrected subst
  rw [max_comm 0 (1-u)]
  field_simp [hd.ne',hu.ne']

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem directed_entropy {A B : Matrix ι ι ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef)
    (ha : A.trace = 1) :
    entropyDifference A (midpoint A B) hA.isHermitian (midpoint_psd hA hB).isHermitian =
    ∫ u in Ioi (0:ℝ), corrected (profile hA.isHermitian hB.isHermitian) u := by
  let hM := midpoint_psd hA hB
  let g := correctedHockey hA.isHermitian hM.isHermitian
  have hF := frenkel_corrected_supported hA hM
    (fun i hi => (midpoint_kernel_weights hA hB i hi).1)
  change IntegrableOn g (Ioi 0) ∧ (∫ t in Ioi 0, g t) = _ at hF
  rw [← hF.2]
  have hz : ∀ t ∈ Ioi (0:ℝ) \ Ioo 0 2, g t = 0 := by
    intro t ht
    have hlt : 0 < t := ht.1
    have hge : 2 ≤ t := le_of_not_gt (fun h => ht.2 ⟨hlt,h⟩)
    simpa only [g, correctedHockey, corrected_integrand hA hM.isHermitian hlt] using
      (midpoint_corrected_integrand_tail hA hB hge)
  have hcut : (∫ t in Ioi (0:ℝ), g t) = ∫ t in Ioo (0:ℝ) 2, g t := by
    have hsub : Ioo (0:ℝ) 2 ⊆ Ioi 0 := fun _ h => h.1
    rw [← integral_add_compl measurableSet_Ioo (μ := volume.restrict (Ioi 0)) hF.1,
      Measure.restrict_restrict measurableSet_Ioo, inter_eq_left.mpr hsub,
      Measure.restrict_restrict measurableSet_Ioo.compl]
    rw [show (Ioo (0:ℝ) 2)ᶜ ∩ Ioi 0 = Ioi 0 \ Ioo 0 2 from inter_comm _ _,
      setIntegral_congr_fun (measurableSet_Ioi.diff measurableSet_Ioo) hz]
    simp
  rw [hcut, ← subst_image, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    (fun u hu => (subst_deriv hu).hasDerivWithinAt) subst_inj]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro u hu
  change 0 < u at hu
  have hp : 0 < subst u := by unfold subst; positivity
  have ht : subst u < 2 := (div_lt_iff₀ (by positivity)).2 (by linarith)
  have htr : A.trace.re = 1 := by rw [ha]; norm_num
  change |2/(1+u)^2| • g (subst u) = _
  rw [abs_of_nonneg (by positivity), smul_eq_mul]
  unfold g correctedHockey
  change 2/(1+u)^2 * ((profile hA.isHermitian hM.isHermitian (subst u) -
    max 0 (1-subst u)*A.trace.re)/subst u) = _
  rw [midpoint_profile hA hB ht, htr, mul_one, mul_div_assoc']
  exact weight_identity _ hu

#print axioms directed_entropy
end PlatypusNormalizedMidpoint
end

/- PlatypusReverseProfile -/
section
namespace PlatypusReverseProfile
open Matrix Set PlatypusSpectralEffects PlatypusFrenkelMajorant PlatypusFrenkelMeasurable
open PlatypusInertiaResolvent PlatypusFrenkelDPI PlatypusHockeyScaling PlatypusMatrixLogWeights PlatypusMidpointProfile

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem quad_identity (x : ι → ℂ) :
    (quad (1 : Matrix ι ι ℂ) x).re = sqNorm x := by
  unfold quad sqNorm
  rw [Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  have h : (∑ j, star (x i) * (1 : Matrix ι ι ℂ) i j * x j) =
      star (x i) * x i := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [Ne.symm hj]
    · simp
  rw [h]
  change ((star (x i)) * x i).re = Complex.normSq (x i)
  rw [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.normSq_apply]
  ring


theorem effect_complement {P : Matrix ι ι ℂ} (hp : Effect P) :
    Effect (1-P) := by
  intro x
  rw [quad_sub, Complex.sub_re, quad_identity]
  exact ⟨sub_nonneg.mpr (hp x).2, sub_le_self _ (hp x).1⟩

theorem pairing_complement (H P : Matrix ι ι ℂ) :
    pairing H (1-P) = H.trace.re - pairing H P := by
  simp only [pairing_trace, mul_sub, mul_one, Matrix.trace_sub, Complex.sub_re]

theorem inverse_profile {A B : Matrix ι ι ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (ha : A.trace = 1) (hb : B.trace = 1) {u : ℝ} (hu : 0 < u) :
    profile hB hA u = u * profile hA hB u⁻¹ + 1-u := by
  have hap : A.trace.re = 1 := by rw [ha]; norm_num
  have hbp : B.trace.re = 1 := by rw [hb]; norm_num
  have hid (P : Matrix ι ι ℂ) :
      pairing (B-(u:ℂ) • A) P =
        u * pairing (A-((u⁻¹:ℝ):ℂ) • B) (1-P) + 1-u := by
    rw [pairing_complement]
    simp only [pairing_sub, pairing_real_smul, Matrix.trace_sub, Matrix.trace_smul, Complex.sub_re,
      smul_eq_mul, Complex.re_ofReal_mul, hap, hbp]
    field_simp [hu.ne']; ring
  have hl := positiveTrace_effectValues (hB.sub (smul_hermitian hA u))
  have hr := positiveTrace_effectValues (hA.sub (smul_hermitian hB u⁻¹))
  unfold profile
  rcases hl.1 with ⟨P,hP,hPE⟩
  rcases hr.1 with ⟨Q,hQ,hQE⟩
  apply le_antisymm
  · rw [hPE, hid]
    have h := mul_le_mul_of_nonneg_left (hr.2 ⟨1-P,effect_complement hP,rfl⟩) hu.le
    linarith
  · have h := hl.2 ⟨1-Q,effect_complement hQ,rfl⟩
    change pairing (B-(u:ℂ) • A) (1-Q) ≤ _ at h
    rw [hid, sub_sub_cancel, ← hQE] at h
    exact h

#print axioms inverse_profile
end PlatypusReverseProfile
end

/- PlatypusSymmetricEntropyIntegral -/
section
namespace PlatypusSymmetricEntropyIntegral
open Set MeasureTheory Matrix Filter
open PlatypusMidpointProfile PlatypusFrenkelMidpoint PlatypusFrenkelEntropy
open PlatypusReverseProfile PlatypusNormalizedMidpoint PlatypusNormalizedEntropyLimit
open PlatypusMidpointCorrectionBound PlatypusMatrixDeficiency PlatypusScalarAffinity
open scoped ComplexOrder Topology

noncomputable def revCorrected (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  (f t - max (1-t) 0)/(1+t)^2

theorem inv_image : (fun t : ℝ => t⁻¹) '' Ioi 0 = Ioi 0 := by
  ext t
  constructor
  · rintro ⟨s,hs,rfl⟩
    exact inv_pos.mpr hs
  · intro ht
    exact ⟨t⁻¹, inv_pos.mpr ht, inv_inv _⟩

theorem inv_substitution (g : ℝ → ℝ) :
    (∫ t in Ioi (0:ℝ), g t) = ∫ t in Ioi (0:ℝ), (1/t^2)*g t⁻¹ := by
  calc
    _ = ∫ t in (fun t : ℝ => t⁻¹) '' Ioi 0, g t := by rw [inv_image]
    _ = ∫ t in Ioi (0:ℝ), |-(t^2)⁻¹| • g t⁻¹ :=
      integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
        (fun t ht => (hasDerivAt_inv (ne_of_gt ht)).hasDerivWithinAt)
        (fun _ _ _ _ h => inv_injective h) g
    _ = _ := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t _
      change |-(t^2)⁻¹| • g t⁻¹ = (1/t^2)*g t⁻¹
      rw [abs_neg, abs_of_nonneg (by positivity), smul_eq_mul, one_div]

theorem correction_inverse {t : ℝ} (ht : 0 < t) :
    max (1-t⁻¹) 0 = t⁻¹ * max (1-t) 0 + 1 - t⁻¹ := by
  have h : 0 < t⁻¹ := inv_pos.mpr ht
  by_cases h₁ : t ≤ 1
  · have h₂ : 1 ≤ t⁻¹ := (le_inv_comm₀ zero_lt_one ht).2 (by simpa using h₁)
    rw [max_eq_right (by linarith), max_eq_left (by linarith)]
    field_simp [ht.ne']; ring
  · have h₂ : t⁻¹ ≤ 1 := (inv_le_one₀ ht).2 (le_of_not_ge h₁)
    rw [max_eq_left (by linarith), max_eq_right (by linarith)]
    ring

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem reverse_directed_entropy {A B : Matrix ι ι ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) (ha : A.trace = 1) (hb : B.trace = 1) :
    entropyDifference B (midpoint A B) hB.isHermitian (midpoint_psd hA hB).isHermitian =
    ∫ t in Ioi (0:ℝ), revCorrected (profile hA.isHermitian hB.isHermitian) t := by
  have hm : midpoint B A = midpoint A B := by simp [PlatypusFrenkelMidpoint.midpoint, add_comm B A]
  have hd := directed_entropy hB hA hb
  have hEq : entropyDifference B (midpoint B A) hB.isHermitian (midpoint_psd hB hA).isHermitian =
      entropyDifference B (midpoint A B) hB.isHermitian (midpoint_psd hA hB).isHermitian := by
    congr 1
  rw [← hEq, hd, inv_substitution]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  change 0 < t at ht
  unfold corrected revCorrected
  dsimp only
  rw [inverse_profile hA.isHermitian hB.isHermitian ha hb (inv_pos.mpr ht), inv_inv,
    correction_inverse ht]
  have hn : 1+t ≠ 0 := by positivity
  have hni : 1+t⁻¹ ≠ 0 := by positivity
  field_simp [ht.ne',hn,hni]; ring

theorem rev_weight_bound {t : ℝ} (ht : 0 < t) :
    1/(1+t)^2 ≤ t^(-(3/2):ℝ) := by
  have hs : Real.sqrt t ≤ 1+t := by
    nlinarith [Real.sq_sqrt ht.le,sq_nonneg (Real.sqrt t-1/2)]
  have hr : t^(-(3/2):ℝ)*(t*Real.sqrt t)=1 := by
    rw [Real.sqrt_eq_rpow]
    conv_lhs => rhs; lhs; rw [← Real.rpow_one t]
    rw [← Real.rpow_add ht,← Real.rpow_add ht]
    norm_num
  apply (div_le_iff₀ (by positivity)).2
  calc
    1 = t^(-(3/2):ℝ)*(t*Real.sqrt t) := hr.symm
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (show t*Real.sqrt t ≤ (1+t)^2 by
        rw [pow_two]
        exact mul_le_mul (show t ≤ 1+t by linarith) hs (Real.sqrt_nonneg t) (by positivity))
      (Real.rpow_nonneg ht.le _)

theorem two_weights_integrable {f : ℝ → ℝ} (hf : AEStronglyMeasurable f (volume.restrict (Ioi (0:ℝ))))
    (hd : ∀ {t}, 0 < t → 0 ≤ 1-f t ∧ 1-f t ≤ min t 1) :
    IntegrableOn (corrected f) (Ioi (0:ℝ)) ∧ IntegrableOn (revCorrected f) (Ioi (0:ℝ)) := by
  have hm := (scalar_affinity (P := 1) (Q := 1) zero_le_one zero_le_one).1
  constructor
  · have hmeas : AEStronglyMeasurable (corrected f) (volume.restrict (Ioi (0:ℝ))) := by
      unfold corrected
      exact (hf.sub (by fun_prop)).div₀ (by fun_prop)
    apply hm.mono' hmeas
    apply (ae_restrict_iff' measurableSet_Ioi).2
    exact Filter.Eventually.of_forall (fun t ht => corrected_dominated ht (hd ht))
  · have hmeas : AEStronglyMeasurable (revCorrected f) (volume.restrict (Ioi (0:ℝ))) := by
      unfold revCorrected
      exact (hf.sub (by fun_prop)).div₀ (by fun_prop)
    apply hm.mono' hmeas
    apply (ae_restrict_iff' measurableSet_Ioi).2
    refine Filter.Eventually.of_forall (fun t ht => ?_)
    have h := correction_bounds (hd ht)
    rw [revCorrected, Real.norm_eq_abs, abs_of_nonneg (div_nonneg h.1 (by positivity)),
      div_eq_mul_inv, ← one_div, kernel, mul_one, min_comm]
    exact mul_le_mul h.2 (rev_weight_bound ht) (one_div_nonneg.mpr (by positivity))
      (le_min ht.le zero_le_one)

noncomputable def jsKernel (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  (f t - max (1-t) 0)/(2*t*(1+t))

theorem jsKernel_eq {f : ℝ → ℝ} {t : ℝ} (ht : 0 < t) :
    jsKernel f t = (corrected f t + revCorrected f t)/2 := by
  unfold jsKernel corrected revCorrected
  field_simp [ht.ne', show 1+t ≠ 0 by positivity]

theorem midpoint_js_entropy {A B : Matrix ι ι ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) (ha : A.trace = 1) (hb : B.trace = 1) :
    let hM := (midpoint_psd hA hB).isHermitian
    (entropyDifference A (midpoint A B) hA.isHermitian hM +
      entropyDifference B (midpoint A B) hB.isHermitian hM)/2 =
    ∫ t in Ioi (0:ℝ), jsKernel (profile hA.isHermitian hB.isHermitian) t := by
  dsimp only
  rw [directed_entropy hA hB ha, reverse_directed_entropy hA hB ha hb]
  obtain ⟨P,Q,_,_,_,_,hconv,_⟩ := PlatypusAffinityLimit.matrix_affinity_limit hA hB ha hb
  have hm : AEStronglyMeasurable (profile hA.isHermitian hB.isHermitian)
      (volume.restrict (Ioi (0:ℝ))) := by
    let n := fun m : ℕ => (m+1)*(m+1)
    let C := fun m => PlatypusAffinityLimit.classicalCurve
      (profile hA.isHermitian hB.isHermitian (PlatypusUniformGrid.knot m (n m))) (P m) (Q m) (n m+1)
    apply aestronglyMeasurable_of_tendsto_ae (atTop : Filter ℕ) (f := C)
    · exact fun m => (classical_measurable _ (P m) (Q m) _).aestronglyMeasurable
    · exact (ae_restrict_iff' measurableSet_Ioi).2
        (Eventually.of_forall (fun t ht => hconv t (show 0 < t from ht).le))
  obtain ⟨hf,hr⟩ := two_weights_integrable hm (fun ht => matrix_deficiency_bounds hA hB ha hb ht.le)
  rw [← integral_add hf hr, ← integral_div]
  exact setIntegral_congr_fun measurableSet_Ioi (fun t ht => (jsKernel_eq ht).symm)

#print axioms reverse_directed_entropy
#print axioms midpoint_js_entropy
end PlatypusSymmetricEntropyIntegral
end

/- PlatypusSymmetricEntropyLimit -/
section
namespace PlatypusSymmetricEntropyLimit
open Set MeasureTheory Matrix Filter Finset
open PlatypusFrenkelMidpoint PlatypusFrenkelEntropy PlatypusMidpointProfile
open PlatypusMidpointCorrectionBound PlatypusAffinityDeficiency PlatypusScalarAffinity
open PlatypusAffinityLimit PlatypusUniformGrid PlatypusNormalizedEntropyLimit
open PlatypusSymmetricEntropyIntegral
open scoped ComplexOrder Topology

theorem js_weight_bound {t : ℝ} (ht : 0 < t) :
    1/(2*t*(1+t)) ≤ t^(-(3/2):ℝ) := by
  have hs : Real.sqrt t ≤ 1+t := by
    nlinarith [Real.sq_sqrt ht.le,sq_nonneg (Real.sqrt t-1/2)]
  have hr : t^(-(3/2):ℝ)*(t*Real.sqrt t)=1 := by
    rw [Real.sqrt_eq_rpow]
    conv_lhs => rhs; lhs; rw [← Real.rpow_one t]
    rw [← Real.rpow_add ht,← Real.rpow_add ht]
    norm_num
  apply (div_le_iff₀ (by positivity)).2
  calc
    1 = t^(-(3/2):ℝ)*(t*Real.sqrt t) := hr.symm
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (show t*Real.sqrt t ≤ 2*t*(1+t) by
        have hg := mul_le_mul_of_nonneg_left hs ht.le
        nlinarith [sq_nonneg t])
      (Real.rpow_nonneg ht.le _)

theorem js_dominated {f : ℝ → ℝ} {t : ℝ} (ht : 0 < t)
    (hd : 0 ≤ 1-f t ∧ 1-f t ≤ min t 1) : ‖jsKernel f t‖ ≤ kernel 1 1 t := by
  have h := correction_bounds hd
  rw [jsKernel, Real.norm_eq_abs, abs_of_nonneg (div_nonneg h.1 (by positivity)),
      div_eq_mul_inv, ← one_div, kernel, mul_one, min_comm]
  exact mul_le_mul h.2 (js_weight_bound ht) (one_div_nonneg.mpr (by positivity))
    (le_min ht.le zero_le_one)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem simultaneous_js_affinity {A B : Matrix ι ι ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) (ha : A.trace = 1) (hb : B.trace = 1) :
    let f := profile hA.isHermitian hB.isHermitian
    let hM := (midpoint_psd hA hB).isHermitian
    let n := fun m : ℕ => (m+1)*(m+1)
    ∃ P Q : ℕ → ℕ → ℝ,
      (∀ m i, 0 ≤ P m i ∧ 0 ≤ Q m i) ∧
      (∀ m, f (knot m (n m)) + (∑ i ∈ range (n m+1), P m i) = 1) ∧
      (∀ m, (∑ i ∈ range (n m+1), Q m i) = 1) ∧
      (∀ m, 0 ≤ f (knot m (n m))) ∧
      Tendsto (fun m => ∑ i ∈ range (n m+1), Real.sqrt (P m i*Q m i))
        atTop (𝓝 ((∫ t in Ioi 0, densityKernel f t)/4)) ∧
      Tendsto (fun m => ∫ t in Ioi 0,
        jsKernel (classicalCurve (f (knot m (n m))) (P m) (Q m) (n m+1)) t)
        atTop (𝓝 ((entropyDifference A (midpoint A B) hA.isHermitian hM +
          entropyDifference B (midpoint A B) hB.isHermitian hM)/2)) := by
  dsimp only
  rw [midpoint_js_entropy hA hB ha hb]
  let f := profile hA.isHermitian hB.isHermitian
  let n := fun m : ℕ => (m+1)*(m+1)
  obtain ⟨P,Q,hn,hP,hQ,hA₀,hconv,haff⟩ := matrix_affinity_limit hA hB ha hb
  refine ⟨P,Q,hn,hP,hQ,hA₀,haff,?_⟩
  let C := fun m => classicalCurve (f (knot m (n m))) (P m) (Q m) (n m+1)
  have hmeas (m : ℕ) : Measurable (jsKernel (C m)) := by
    have h := classical_measurable (f (knot m (n m))) (P m) (Q m) (n m+1)
    change Measurable (C m) at h
    unfold jsKernel
    fun_prop
  have hm := (scalar_affinity (P := 1) (Q := 1) zero_le_one zero_le_one).1
  have hdom : ∀ m, ∀ᵐ t ∂(volume.restrict (Ioi (0:ℝ))), ‖jsKernel (C m) t‖ ≤ kernel 1 1 t := by
    intro m
    apply (ae_restrict_iff' measurableSet_Ioi).2
    refine Eventually.of_forall (fun t ht => ?_)
    exact js_dominated ht (deficiency_bounds (P m) (Q m) _ _ (hA₀ m) (hn m) (hP m) (hQ m) ht.le)
  have hpt : ∀ᵐ t ∂(volume.restrict (Ioi (0:ℝ))),
      Tendsto (fun m => jsKernel (C m) t) atTop (𝓝 (jsKernel f t)) := by
    apply (ae_restrict_iff' measurableSet_Ioi).2
    refine Eventually.of_forall (fun t ht => ?_)
    exact ((hconv t ht.le).sub_const (max (1-t) 0)).div_const (2*t*(1+t))
  exact tendsto_integral_of_dominated_convergence (kernel 1 1)
    (fun m => (hmeas m).aestronglyMeasurable) hm hdom hpt

#print axioms simultaneous_js_affinity
end PlatypusSymmetricEntropyLimit
end

/- PlatypusDiagonalFunctional -/
section
namespace PlatypusDiagonalFunctional
open Matrix Finset PlatypusMatrixLogWeights PlatypusUnitaryTesting PlatypusHockeyScaling
open PlatypusFrenkelEntropy PlatypusFrenkelMidpoint PlatypusMidpointProfile PlatypusInertiaResolvent
open scoped ComplexOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def rd (p : ι → ℝ) : Matrix ι ι ℂ := diagonal (fun i => (p i : ℂ))

omit [Fintype ι] in
theorem rd_psd {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i) : (rd p).PosSemidef := by
  exact Matrix.posSemidef_diagonal_iff.mpr (fun i => Complex.zero_le_real.mpr (hp i))

theorem rd_trace (p : ι → ℝ) : (rd p).trace = ∑ i, (p i : ℂ) := by
  simp [rd]

theorem rd_trace_mul (p q : ι → ℝ) : (rd p * rd q).trace.re = ∑ i, p i * q i := by
  rw [show rd p * rd q = rd (fun i => p i*q i) by simp [rd, Complex.ofReal_mul], rd_trace]
  simp

theorem spectral_diagonal (p : ι → ℝ) (h : (rd p).IsHermitian) (f : ℝ → ℝ) :
    spectralMatrix h f = rd (f ∘ p) := by
  let U : Matrix ι ι ℂ := h.eigenvectorUnitary
  let D (g : ℝ → ℝ) : Matrix ι ι ℂ := rd (g ∘ h.eigenvalues)
  have hU : Uᴴ * U = 1 := by
    simpa only [U, Unitary.coe_star, Matrix.star_eq_conjTranspose] using
      Unitary.coe_star_mul_self h.eigenvectorUnitary
  have hU' : U * Uᴴ = 1 := by
    simpa only [U, Unitary.coe_star, Matrix.star_eq_conjTranspose] using
      Unitary.coe_mul_star_self h.eigenvectorUnitary
  have hv (g : ℝ → ℝ) : spectralMatrix h g = U * D g * Uᴴ :=
    expansion_eq_conjugate U _
  have hp : rd p * U = U * D id := by
    conv_lhs => lhs; rw [← spectralMatrix_id h, hv]
    simp [mul_assoc, hU]
  have hentry (i j : ι) : (p i : ℂ) * U i j = U i j * (h.eigenvalues j : ℂ) := by
    have he := congrArg (fun X : Matrix ι ι ℂ => X i j) hp
    simpa [D,rd,diagonal_mul,mul_diagonal] using he
  have he : U * D f = rd (f ∘ p) * U := by
    ext i j
    simp only [D,rd,diagonal_mul,mul_diagonal,Function.comp_apply]
    by_cases hu : U i j = 0
    · simp [hu]
    · have heq : (p i : ℂ) = (h.eigenvalues j : ℂ) := by
        apply mul_right_cancel₀ hu
        simpa only [mul_comm (U i j) _] using hentry i j
      have hr := Complex.ofReal_injective heq
      rw [hr,mul_comm]
      rfl
  rw [hv, he, mul_assoc,hU',mul_one]

theorem positiveTrace_diagonal (p : ι → ℝ) (h : (rd p).IsHermitian) :
    positiveTrace h = ∑ i, max 0 (p i) := by
  have hc := congrArg (fun M : Matrix ι ι ℂ => M.trace.re)
    (spectral_diagonal p h (fun x => max 0 x))
  rw [rd_trace] at hc
  simp only [Complex.re_sum,Complex.ofReal_re] at hc
  change _ = ∑ i, max 0 (p i) at hc
  rw [← hc]
  let U : Matrix ι ι ℂ := h.eigenvectorUnitary
  have hU : Uᴴ * U = 1 := by
    simpa only [U, Unitary.coe_star, Matrix.star_eq_conjTranspose] using
      Unitary.coe_star_mul_self h.eigenvectorUnitary
  have hv : spectralMatrix h (fun x => max 0 x) =
      U * rd (fun i => max 0 (h.eigenvalues i)) * Uᴴ :=
    expansion_eq_conjugate U _
  rw [hv, Matrix.trace_mul_comm, ← mul_assoc, hU, one_mul,rd_trace]
  simp [positiveTrace, PlatypusTestingCurve.posTrace]

#print axioms spectral_diagonal
#print axioms positiveTrace_diagonal
end PlatypusDiagonalFunctional
end
