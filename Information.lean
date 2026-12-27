module
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
public import Mathlib.Algebra.FreeMonoid.Basic
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NoncommRing
public import MatrixDPI
public import MemoryCore

@[expose] public section

/- Spectral -/
section
namespace RotationMemory
open Finset Real
noncomputable section
variable {ι : Type} [Fintype ι] {n : ℕ} (G : Graph ι n)

def energy (x : ι → ℝ) := ∑ i, G.score x i
def spherePlus (ι : Type) [Fintype ι] := {x : ι → ℝ | (∀ j, 0 ≤ x j) ∧ ∑ j, x j ^ 2 = 1}

theorem sumQuot {α : Type} [Fintype α] (f : α → ℝ) (s : ℝ) :
    (∑ i, f i) / s = ∑ i, f i / s := by simp only [div_eq_mul_inv,sum_mul]

theorem walkRayleigh (p : Fin n → ι → ℝ) (q : ι → ℝ) (h : Walk G p q)
    (r : ℝ) (hr : 0 < r)
    (top : ∀ x ∈ spherePlus ι, energy G x ≤ r) : cond p q ≤ log r := by
  let u := fun j => √(q j)
  have hq (j) : 0 ≤ q j := (sum_nonneg fun i _ => h.pos i j).trans_eq (h.marg j)
  have sqr (j) : u j ^ 2 = q j := sq_sqrt (hq j)
  have pos (i j) (hp : p i j ≠ 0) : 0 < q j :=
    (lt_of_le_of_ne (h.pos i j) (Ne.symm hp)).trans_le
      ((single_le_sum (f:=fun k => p k j) (fun k _ => h.pos k j) (mem_univ i)).trans_eq (h.marg j))
  let z := fun j i => G.a i j * u j * u (G.t i j) / r
  have tot : (∑ j, ∑ i, z j i) ≤ 1 := by
    unfold z
    simp_rw [← sumQuot]
    rw [div_le_iff₀ hr,one_mul,sum_comm]
    exact top u ⟨fun _ => sqrt_nonneg _,by simp_rw [sqr]; exact h.mass⟩
  let L := fun j i => p i j * (log r + log (u j) - log (u (G.t i j)))
  have bound (j i) : p i j * (log (q j) - log (p i j)) ≤ L j i + (z j i - p i j) := by
    by_cases hp : p i j = 0
    · have nn : 0 ≤ z j i := div_nonneg (mul_nonneg (mul_nonneg (G.pos i j)
        (sqrt_nonneg _)) (sqrt_nonneg _)) hr.le
      simpa [hp,L] using nn
    have a : 0 < u j := sqrt_pos.2 (pos i j hp)
    have b : 0 < u (G.t i j) := sqrt_pos.2 (pos i _ (by rwa [h.symm]))
    have eq : z j i = q j*u (G.t i j)/(r*u j) := by
      unfold z
      rw [h.support i j hp,one_mul,← sqr j]
      field_simp
    rw [eq]
    exact budgetLog _ _ _ _ _ (h.pos i j) (pos i j hp) a b hr
  have c : (∑ j, ∑ i, L j i) = log r := cancelLogs G p q h (fun j => log (u j)) _
  unfold cond
  apply (sum_le_sum (s:=univ) fun j _ => sum_le_sum (s:=univ) fun i _ => bound j i).trans
  simp_rw [sum_add_distrib,sum_sub_distrib,h.marg,h.mass,c]
  linarith

def rms (x y : ℝ) := √((x^2+y^2)/2)
theorem rmsSq (x y : ℝ) : rms x y ^ 2 = (x^2+y^2)/2 := sq_sqrt (by positivity)
theorem rmsPair (x y a b : ℝ) : x*a+y*b ≤ 2*rms x y*rms a b := by
  have k : (x*a+y*b)^2 ≤ (2*rms x y*rms a b)^2 := by
    rw [mul_pow,mul_pow,rmsSq,rmsSq]
    nlinarith only [sq_nonneg (x*b-y*a)]
  have p : 0 ≤ 2*rms x y*rms a b := by unfold rms; positivity
  nlinarith

theorem uniqueTop [Nonempty ι] :
    ∃ w ∈ spherePlus ι, (∀ x ∈ spherePlus ι, energy G x ≤ energy G w) ∧
      ∀ x ∈ spherePlus ι, energy G x = energy G w → (∑ j, x j) = ∑ j, w j → x = w := by
  classical
  have c : IsCompact (spherePlus ι) := by
    apply (isCompact_Icc (a:=(0 : ι → ℝ)) (b:=fun _ => 1)).of_isClosed_subset
    · unfold spherePlus
      simp only [Set.ofPred_and,Set.ofPred_forall]
      exact IsClosed.inter (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i))
        (isClosed_eq (by fun_prop) continuous_const)
    rintro x ⟨hx,e⟩
    refine ⟨hx,fun j => ?_⟩
    have k := (single_le_sum (f:=fun i => x i ^ 2) (fun i _ => sq_nonneg _) (mem_univ j)).trans_eq e
    change x j ≤ 1
    nlinarith
  let j := Classical.arbitrary ι
  have ne : (spherePlus ι).Nonempty :=
    ⟨fun k => if k = j then 1 else 0,fun k => by dsimp; split <;> simp,by simp [ite_pow]⟩
  have ce : Continuous (energy G) := by unfold energy Graph.score; fun_prop
  obtain ⟨v,hv,m⟩ := c.exists_isMaxOn ne ce.continuousOn
  obtain ⟨w,⟨hw,ew⟩,l⟩ := (c.inter_right (isClosed_eq ce (continuous_const (y:=energy G v)))).exists_isMaxOn
    ⟨v,hv,rfl⟩ (f:=fun x => ∑ k, x k) (by fun_prop)
  change energy G w = energy G v at ew
  refine ⟨w,hw,fun x hx => (m hx).trans_eq ew.symm,?_⟩
  intro x hx ex sx
  let y := fun k => rms (x k) (w k)
  have hy : y ∈ spherePlus ι := by
    refine ⟨fun _ => sqrt_nonneg _,?_⟩
    unfold y
    simp_rw [rmsSq,← sumQuot,sum_add_distrib,hx.2,hw.2]
    norm_num
  have e : energy G x + energy G w ≤ 2*energy G y := by
    unfold energy Graph.score
    rw [← sum_add_distrib,mul_sum]
    apply sum_le_sum
    intro i _
    rw [← sum_add_distrib,mul_sum]
    apply sum_le_sum
    intro k _
    unfold y
    linarith only [mul_le_mul_of_nonneg_left (rmsPair (x k) (w k) (x (G.t i k)) (w (G.t i k))) (G.pos i k)]
  have ey : energy G y = energy G v := le_antisymm (m hy) (by linarith)
  have sy : ∑ k, y k ≤ ∑ k, w k := l (show y ∈ spherePlus ι ∩ {x | energy G x = energy G v} from ⟨hy,ey⟩)
  have a (k) : 0 ≤ 2*y k - (x k+w k) := by
    have z : 0 ≤ y k := hy.1 k
    have u : y k ^ 2 = _ := rmsSq (x k) (w k)
    nlinarith [sq_nonneg (x k-w k)]
  have eq : ∑ k, (2*y k - (x k+w k)) = 0 := by
    apply le_antisymm _ (sum_nonneg fun k _ => a k)
    rw [sum_sub_distrib,← mul_sum,sum_add_distrib,sx]
    linarith
  funext k
  have z := (sum_eq_zero_iff_of_nonneg (fun k _ => a k)).mp eq k (mem_univ k)
  have u : y k ^ 2 = _ := rmsSq (x k) (w k)
  nlinarith [congrArg (fun t : ℝ => t^2) (sub_eq_zero.mp z)]

def applyA (x : ι → ℝ) (j : ι) := ∑ i, G.a i j * x (G.t i j)

theorem topEigen (w : ι → ℝ) (hw : w ∈ spherePlus ι) (r : ℝ) (hr : 0 < r)
    (ew : energy G w = r) (top : ∀ x ∈ spherePlus ι, energy G x ≤ r) :
    ∀ j, applyA G w j = r*w j := by
  classical
  have upper (j : ι) : applyA G w j ≤ r*w j := by
    by_contra! bad
    let t := (applyA G w j - r*w j)/r
    have ht : 0 < t := div_pos (sub_pos.mpr bad) hr
    let d := fun k => if k = j then t else 0
    let x := fun k => w k + d k
    have hd (k) : 0 ≤ d k := by unfold d; split <;> positivity
    let s := 1 + 2*t*w j + t^2
    have hs : 0 < s := by have := hw.1 j; unfold s; positivity
    have norm : ∑ k, x k ^ 2 = s := by
      have h (k) : x k ^ 2 = w k ^ 2 + (if k = j then 2*t*w j+t^2 else 0) := by
        unfold x d; split <;> subst_vars <;> ring
      simp_rw [h,sum_add_distrib,hw.2]
      simp [s,add_assoc]
    have hy : (fun k => x k / √s) ∈ spherePlus ι := by
      refine ⟨fun k => div_nonneg (add_nonneg (hw.1 k) (hd k)) (sqrt_nonneg _),?_⟩
      simp_rw [div_pow,sq_sqrt hs.le,← sumQuot,norm,div_self hs.ne']
    have e := top _ hy
    have scale : energy G (fun k => x k / √s) = energy G x / s := by
      unfold energy Graph.score
      simp_rw [sumQuot]
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro k _
      rw [← mul_div_assoc (G.a i k),div_mul_div_comm,← sq,sq_sqrt hs.le]
    rw [scale,div_le_iff₀ hs] at e
    have gain : energy G w + 2*t*applyA G w j ≤ energy G x := by
      unfold energy applyA
      rw [mul_sum,← sum_add_distrib]
      apply sum_le_sum
      intro i _
      let f := fun k => G.a i k*d k*w (G.t i k)
      have a : ∑ k, f k = t*(G.a i j*w (G.t i j)) := by
        simp [f,d,mul_ite,ite_mul]; ring
      have b := (Equiv.sum_comp (G.t i) f).trans a
      unfold Graph.score
      rw [show 2*t*(G.a i j*w (G.t i j)) = (∑ k, f k) + ∑ k, f (G.t i k) by rw [a,b]; ring,
          ← sum_add_distrib,← sum_add_distrib]
      apply sum_le_sum
      intro k _
      unfold f x
      rw [G.sym,G.inv]
      linarith only [mul_nonneg (mul_nonneg (G.pos i k) (hd k)) (hd (G.t i k))]
    have te : t*r = applyA G w j - r*w j := div_mul_cancel₀ _ hr.ne'
    rw [ew] at gain
    unfold s at e
    linarith only [gain,e,congrArg (fun a => t*a) te,mul_pos (sq_pos_of_pos ht) hr]
  have eq : ∑ k, (r*w k-applyA G w k)*w k = 0 := by
    have a : ∑ k, applyA G w k*w k = energy G w := by
      unfold energy Graph.score applyA
      rw [sum_comm (f:=fun i k => G.a i k*w k*w (G.t i k))]
      simp_rw [sum_mul]
      apply sum_congr rfl
      intro k _
      apply sum_congr rfl
      intro i _
      ring
    simp_rw [sub_mul,sum_sub_distrib,a,ew,mul_assoc,← sq,← mul_sum,hw.2,mul_one,sub_self]
  intro j
  have z := (sum_eq_zero_iff_of_nonneg (fun k _ => mul_nonneg (sub_nonneg.mpr (upper k))
    (hw.1 k))).mp eq j (mem_univ j)
  rcases mul_eq_zero.mp z with h|h
  · exact (sub_eq_zero.mp h).symm
  apply le_antisymm (upper j)
  rw [h,mul_zero]
  exact sum_nonneg fun i _ => mul_nonneg (G.pos i j) (hw.1 _)

/-- Relabeling vertices preserves total energy and exchanges the requested scores. -/
def labelSymmetric : Prop := ∀ i k : Fin n, ∃ σ : Equiv.Perm ι, ∀ x : ι → ℝ,
  energy G (x ∘ σ) = energy G x ∧ G.score (x ∘ σ) i = G.score x k

theorem spectralEndpoints [Nonempty ι] (hn : 0 < n)
    (binary : ∀ i j, G.a i j = 0 ∨ G.a i j = 1)
    (edge : ∃ i j, G.a i j = 1) (sym : labelSymmetric G) :
    ∃ r : ℝ, 0 < r ∧
      IsGreatest (energy G '' spherePlus ι) r ∧
      IsGreatest {v | G.feasible v} (r/n) ∧
      IsLeast {b | ∃ p q, ExactTable G p q ∧ (∀ i k, ∑ j, p i j = ∑ j, p k j) ∧ b = bits p q}
        (log ((n:ℝ)/r) / log 2) := by
  obtain ⟨w,hw,top,uniq⟩ := uniqueTop G
  let r := energy G w
  have hr : 0 < r := by
    obtain ⟨i,j,hij⟩ := edge
    let c := 1/√(Fintype.card ι : ℝ)
    have cp : 0 < c := by unfold c; positivity
    have hc : (fun _ : ι => c) ∈ spherePlus ι := by
      refine ⟨fun _ => cp.le,?_⟩
      simp [c,sq_sqrt,show (Fintype.card ι:ℝ) ≠ 0 by positivity]
    apply lt_of_lt_of_le _ (top _ hc)
    unfold energy Graph.score
    have nn (a b) : 0 ≤ G.a a b*c*c := mul_nonneg (mul_nonneg (G.pos a b) cp.le) cp.le
    exact sum_pos' (fun a _ => sum_nonneg fun b _ => nn a b)
      ⟨i,mem_univ _,sum_pos' (fun b _ => nn i b) ⟨j,mem_univ _,by rw [hij]; positivity⟩⟩
  have bal (i k) : G.score w i = G.score w k := by
    obtain ⟨σ,h⟩ := sym i k
    have p : w ∘ σ ∈ spherePlus ι :=
      ⟨fun j => hw.1 _,(Equiv.sum_comp σ (fun j => w j ^ 2)).trans hw.2⟩
    have e := uniq _ p (h w).1 (Equiv.sum_comp σ w)
    exact (congrArg (fun x => G.score x i) e).symm.trans (h w).2
  have eig := topEigen G w hw r hr rfl top
  refine ⟨r,hr,⟨⟨w,hw,rfl⟩,?_⟩,⟨?_,?_⟩,?_,?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    exact top x hx
  · refine ⟨w,hw.1,hw.2,fun i => ?_⟩
    have e : r = n * G.score w i := by
      unfold r energy
      exact (sum_congr rfl (fun k _ => bal k i)).trans (by simp)
    rw [e,mul_div_cancel_left₀ _ (by positivity : (n:ℝ) ≠ 0)]
  · rintro v ⟨x,hx,u,h⟩
    rw [le_div_iff₀ (by positivity : (0:ℝ) < n),mul_comm]
    simpa using privateAverage (G.score x) v r h (top x ⟨hx,u⟩)
  · obtain ⟨p,q,h,c,b⟩ := entropyAchieved G r w hr hw.1 hw.2 binary eig bal
    refine ⟨p,q,(exactIffWalk G binary p q).mpr h,b,?_⟩
    unfold bits
    rw [c,log_div (by positivity) hr.ne']
  · rintro _ ⟨p,q,h,_,rfl⟩
    unfold bits
    rw [log_div (by positivity) hr.ne']
    exact div_le_div_of_nonneg_right (sub_le_sub_left
      (walkRayleigh G p q ((exactIffWalk G binary p q).mp h) r hr top) _) (log_nonneg (by norm_num))
end
end RotationMemory
end

/- LayerGraph -/
section
namespace RotationMemory
open Finset Real
noncomputable section
variable {n : ℕ}

def bitFlip (i : Fin n) (S : Finset (Fin n)) :=
  if i ∈ S then S.erase i else insert i S

theorem flipBack (i : Fin n) : Function.Involutive (bitFlip i) := by
  intro S
  by_cases h : i ∈ S <;> simp [bitFlip,h]

/-- Vertices outside the selected layers remain isolated. -/
def layers (n : ℕ) (L : Finset ℕ) : Graph (Finset (Fin n)) n where
  t := fun i => (flipBack i).toPerm
  inv := fun i => flipBack i
  a := fun i S => if S.card ∈ L ∧ (bitFlip i S).card ∈ L then 1 else 0
  pos := by intros; split <;> norm_num
  sym := by
    intro i S
    change (if (bitFlip i S).card ∈ L ∧ (bitFlip i (bitFlip i S)).card ∈ L then (1:ℝ) else 0) = _
    simp only [flipBack i S,and_comm]

theorem layersSym (L : Finset ℕ) : labelSymmetric (layers n L) := by
  intro i k
  let e := Equiv.swap i k
  let f := fun S : Finset (Fin n) => S.map e.toEmbedding
  have mem (j : Fin n) (S) : e j ∈ f S ↔ j ∈ S := by simp [f]
  have inv : Function.Involutive f := by
    intro S
    ext j
    have a := (mem (e j) (f S)).trans (mem j S)
    simpa [e] using a
  have comm (j : Fin n) (S) : f (bitFlip j S) = bitFlip (e j) (f S) := by
    ext a
    obtain ⟨b,rfl⟩ := e.surjective a
    rw [mem]
    by_cases h : j ∈ S <;> simp [bitFlip,mem,h]
  refine ⟨inv.toPerm,fun x => ?_⟩
  have eq (j) : (layers n L).score (x ∘ inv.toPerm) j = (layers n L).score x (e j) := by
    unfold Graph.score
    conv_rhs => rw [← Equiv.sum_comp inv.toPerm]
    apply sum_congr rfl
    intro S _
    have card (A) : (f A).card = A.card := card_map _
    change (if S.card ∈ L ∧ (bitFlip j S).card ∈ L then (1:ℝ) else 0)*x (f S)*x (f (bitFlip j S)) =
      (if (f S).card ∈ L ∧ (bitFlip (e j) (f S)).card ∈ L then (1:ℝ) else 0)*x (f S)*x (bitFlip (e j) (f S))
    rw [← comm,card,card]
  refine ⟨?_,by simpa [e] using eq i⟩
  unfold energy
  simp_rw [eq]
  exact Equiv.sum_comp e _

theorem layerEndpoints (L : Finset ℕ) (i : Fin n) (S : Finset (Fin n))
    (left : S.card ∈ L) (right : (bitFlip i S).card ∈ L) :
    ∃ r : ℝ, 0 < r ∧
      IsGreatest (energy (layers n L) '' spherePlus _) r ∧
      IsGreatest {v | (layers n L).feasible v} (r/n) ∧
      IsLeast {b | ∃ p q, ExactTable (layers n L) p q ∧ (∀ j k, ∑ a, p j a = ∑ a, p k a) ∧
        b = bits p q} (log ((n:ℝ)/r) / log 2) := by
  apply spectralEndpoints _ (Nat.zero_lt_of_lt i.isLt) _ _ (layersSym L)
  · intro j A
    simp only [layers]
    split <;> simp
  · exact ⟨i,S,by simp [layers,left,right]⟩
end
end RotationMemory

namespace RotationMemory
open Real Finset
noncomputable section

def hasLink (n : ℕ) (L : Finset ℕ) :=
  ∃ (i : Fin n) (S : Finset (Fin n)), S.card ∈ L ∧ (bitFlip i S).card ∈ L

def exactCosts (n : ℕ) (L : Finset ℕ) :=
  {b | ∃ p q, ExactTable (layers n L) p q ∧ (∀ j k, ∑ a, p j a = ∑ a, p k a) ∧
        b = bits p q}

/-- The same support optimizes both problems, even if the maximum is tied. -/
theorem bestSupport (n : ℕ) (F : Finset (Finset ℕ)) (ne : F.Nonempty)
    (ok : ∀ L ∈ F, hasLink n L) :
    ∃ L ∈ F, ∃ r : ℝ, 0 < r ∧ IsGreatest (energy (layers n L) '' spherePlus _) r ∧
      IsGreatest {v | ∃ K ∈ F, (layers n K).feasible v} (r/n) ∧
      IsLeast {b | ∃ K ∈ F, b ∈ exactCosts n K} (log ((n:ℝ)/r) / log 2) := by
  classical
  have ex (K : ↥F) : ∃ r : ℝ, 0 < r ∧ IsGreatest (energy (layers n K.val) '' spherePlus _) r ∧
      IsGreatest {v | (layers n K.val).feasible v} (r/n) ∧
      IsLeast (exactCosts n K.val) (log ((n:ℝ)/r) / log 2) := by
    obtain ⟨i,S,h,k⟩ := ok K.val K.property
    exact layerEndpoints _ i S h k
  choose r h using ex
  obtain ⟨K,hK⟩ := ne
  obtain ⟨L,_,mx⟩ := exists_max_image (univ : Finset ↥F) r ⟨⟨K,hK⟩,mem_univ _⟩
  obtain ⟨hp,top,v,c⟩ := h L
  obtain ⟨i,_⟩ := ok L.val L.property
  have hn : 0 < (n:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt i.isLt
  refine ⟨L.val,L.property,r L,hp,top,⟨⟨L.val,L.property,v.1⟩,?_⟩,⟨L.val,L.property,c.1⟩,?_⟩
  · rintro x ⟨A,hA,hx⟩
    let B : ↥F := ⟨A,hA⟩
    exact ((h B).2.2.1.2 hx).trans (div_le_div_of_nonneg_right (mx B (mem_univ _)) hn.le)
  · rintro x ⟨A,hA,hx⟩
    let B : ↥F := ⟨A,hA⟩
    apply le_trans _ ((h B).2.2.2.2 hx)
    exact div_le_div_of_nonneg_right (log_le_log (div_pos hn hp)
      (div_le_div_of_nonneg_left hn.le (h B).1 (mx B (mem_univ _)))) (log_nonneg (by norm_num))

def affordable (n D : ℕ) : Finset (Finset ℕ) := by
  classical
  exact (range (n+1)).powerset.filter fun L => (∑ j ∈ L, n.choose j) ≤ D ∧ hasLink n L

theorem affordableLink (n D : ℕ) (hd : n+1 ≤ D) (hn : 0 < n) :
    (affordable n D).Nonempty ∧ ∀ L ∈ affordable n D, hasLink n L := by
  classical
  unfold affordable
  refine ⟨⟨{0,1},mem_filter.mpr ⟨mem_powerset.mpr ?_,?_,?_⟩⟩,fun L h => (mem_filter.mp h).2.2⟩
  · intro a ha
    simp only [mem_insert,mem_singleton] at ha
    exact mem_range.mpr (by omega)
  · simpa [add_comm] using hd
  · exact ⟨⟨0,hn⟩,∅,by simp,by simp [bitFlip]⟩

theorem budgetEndpoints (n D : ℕ) (hd : n+1 ≤ D) (hn : 0 < n) :
    ∃ L ∈ affordable n D, ∃ r : ℝ, 0 < r ∧ IsGreatest (energy (layers n L) '' spherePlus _) r ∧
      IsGreatest {v | ∃ K ∈ affordable n D, (layers n K).feasible v} (r/n) ∧
      IsLeast {b | ∃ K ∈ affordable n D, b ∈ exactCosts n K} (log ((n:ℝ)/r) / log 2) :=
  bestSupport n _ (affordableLink n D hd hn).1 (affordableLink n D hd hn).2
end
end RotationMemory
end

/- LowLayers -/
section
namespace RotationMemory
open Finset Real
noncomputable section

def lowSupports (n D : ℕ) := (affordable n D).filter fun L => ∀ j ∈ L, 2*j < n

theorem lowBudgetEndpoints (n D : ℕ) (hd : n+1 ≤ D) (hn : 3 ≤ n) :
    ∃ L ∈ lowSupports n D, ∃ r : ℝ, 0 < r ∧ IsGreatest (energy (layers n L) '' spherePlus _) r ∧
      IsGreatest {v | ∃ K ∈ lowSupports n D, (layers n K).feasible v} (r/n) ∧
      IsLeast {b | ∃ K ∈ lowSupports n D, b ∈ exactCosts n K} (log ((n:ℝ)/r) / log 2) := by
  classical
  apply bestSupport
  · refine ⟨{0,1},mem_filter.mpr ⟨?_,?_⟩⟩
    · unfold affordable
      refine mem_filter.mpr ⟨mem_powerset.mpr ?_,?_,?_⟩
      · intro a ha
        simp only [mem_insert,mem_singleton] at ha
        exact mem_range.mpr (by omega)
      · simpa [add_comm] using hd
      · exact ⟨⟨0,by omega⟩,∅,by simp,by simp [bitFlip]⟩
    · intro j hj
      simp only [mem_insert,mem_singleton] at hj
      omega
  · exact fun L h => (affordableLink n D hd (by omega)).2 L (mem_filter.mp h).1
end
end RotationMemory
end

/- Mirror -/
section
namespace RotationMemory
open Submodule
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
def mirror (v : E) := (ℝ ∙ v)ᗮ.reflection

theorem mirrorMove (v : E) (u : E ≃ₗᵢ[ℝ] E) :
    mirror (u v) = u * mirror v * u⁻¹ := by
  have h := Submodule.reflection_map u (ℝ ∙ v)ᗮ
  have a : (ℝ ∙ v)ᗮ.map (u.toLinearEquiv : E →ₗ[ℝ] E) = (ℝ ∙ u v)ᗮ := by
    rw [map_orthogonal_equiv,Submodule.map_span,Set.image_singleton]
    rfl
  exact (congrArg (fun K : Submodule ℝ E => K.reflection) a).symm.trans h

theorem mirrorDet (v : E) (hv : v ≠ 0) : (mirror v).det = -1 := by
  unfold mirror
  rw [linearEquiv_det_reflection,orthogonal_orthogonal,finrank_span_singleton hv,pow_one]

omit [FiniteDimensional ℝ E] in
theorem rotMul (x y : E ≃ₗᵢ[ℝ] E) : (x*y).det = x.det*y.det :=
  map_mul LinearEquiv.det x.toLinearEquiv y.toLinearEquiv

omit [FiniteDimensional ℝ E] in
theorem rotOne : (1 : E ≃ₗᵢ[ℝ] E).det = 1 :=
  map_one LinearEquiv.det

theorem mirrorSquare (v w : E) (hv : v ≠ 0) (h : ‖v‖ = ‖w‖) :
    ∃ u : E ≃ₗᵢ[ℝ] E, u.det = 1 ∧ mirror v * mirror w = u * u := by
  by_cases q : v = w
  · subst w
    refine ⟨1,rotOne,?_⟩
    unfold mirror
    simp
  refine ⟨mirror v * mirror (v-w),?_,?_⟩
  · rw [rotMul,mirrorDet v hv,mirrorDet _ (sub_ne_zero.mpr q)]
    simp
  have m := mirrorMove v (mirror (v-w))
  rw [show mirror (v-w) v = w from reflection_sub h,
      show (mirror (v-w))⁻¹ = mirror (v-w) from reflection_inv] at m
  rw [m]
  simp only [mul_assoc]
theorem pairSquare (v w : E) (hv : v ≠ 0) (hw : w ≠ 0) :
    ∃ u : E ≃ₗᵢ[ℝ] E, u.det = 1 ∧ mirror v * mirror w = u * u := by
  have a := norm_pos_iff.mpr hv
  have b := norm_pos_iff.mpr hw
  have c : 0 < ‖v‖ / ‖w‖ := div_pos a b
  have h : ‖v‖ = ‖(‖v‖ / ‖w‖) • w‖ := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos c,div_mul_cancel₀ _ b.ne']
  have e : mirror ((‖v‖ / ‖w‖) • w) = mirror w :=
    congrArg (fun K : Submodule ℝ E => Kᗮ.reflection)
      (span_singleton_smul_eq (isUnit_iff_ne_zero.mpr c.ne') w)
  rw [← e]
  exact mirrorSquare _ _ hv h

theorem rotationInduction (P : (E ≃ₗᵢ[ℝ] E) → Prop)
    (sq : ∀ u : E ≃ₗᵢ[ℝ] E, u.det = 1 → P (u*u))
    (mul : ∀ u v, P u → P v → P (u*v))
    (x : E ≃ₗᵢ[ℝ] E) (hx : x.det = 1) : P x := by
  let R := fun y : E ≃ₗᵢ[ℝ] E => (y.det = 1 ∧ P y) ∨
    (y.det = -1 ∧ ∃ v : E, v ≠ 0 ∧ ∃ z, P z ∧ y = mirror v * z)
  have aux (l : List E) : R (l.map mirror).prod := by
    induction l with
    | nil =>
      exact Or.inl ⟨rotOne, by simpa using sq 1 rotOne⟩
    | cons v l ih =>
      rw [List.map_cons,List.prod_cons]
      by_cases h : v = 0
      · subst v
        have z : mirror (0 : E) = 1 := by
          apply LinearIsometryEquiv.ext
          intro a
          apply reflection_mem_subspace_eq_self
          simp
        rw [z,one_mul]
        exact ih
      rcases ih with ⟨a,b⟩ | ⟨a,w,hw,z,hz,t⟩
      · exact Or.inr ⟨by rw [rotMul,mirrorDet v h,a,mul_one],v,h,_,b,rfl⟩
      obtain ⟨u,hu,e⟩ := pairSquare v w h hw
      left
      refine ⟨by rw [rotMul,mirrorDet v h,a]; simp,?_⟩
      rw [t,← mul_assoc,e]
      exact mul _ _ (sq _ hu) hz
  obtain ⟨l,_,hl⟩ := x.reflections_generate_dim
  have p : R x := by rw [hl]; exact aux l
  rcases p with ⟨_,b⟩|⟨a,_⟩
  · exact b
  rw [hx] at a
  have t := congrArg (fun z : ℝˣ => (z : ℝ)) a
  norm_num at t
end
end RotationMemory
end

/- Measurement -/
section
/- Density -/
namespace RotationMemory
open Matrix Finset
open scoped MatrixOrder ComplexOrder Matrix.Norms.Operator
noncomputable section
variable {α : Type} [Fintype α] [DecidableEq α]

def reprState (φ : CMat α →ₗ[ℂ] ℂ) : CMat α :=
  Matrix.of fun i j => φ (Matrix.single j i 1)

theorem reprPair (φ : CMat α →ₗ[ℂ] ℂ) (X : CMat α) :
    trace (reprState φ*X)=φ X := by
  have t (i j : α) (a : ℂ) : trace (reprState φ * Matrix.single i j a) =
      φ (Matrix.single i j a) := by
    rw [trace_mul_single]
    change φ (Matrix.single i j 1) * a = _
    rw [mul_comm,← smul_eq_mul,← map_smul,Matrix.smul_single,smul_eq_mul,mul_one]
  rw [matrix_eq_sum_single X]
  simp only [Finset.mul_sum,trace_sum,t,map_sum]

theorem reprPositive (φ : CMat α →ₗ[ℂ] ℂ) (pos : ∀ X, 0 ≤ X → 0 ≤ φ X)
    (adj : ∀ X, φ (star X) = star (φ X)) : 0 ≤ reprState φ := by
  apply nonneg_iff_posSemidef.mpr
  rw [posSemidef_iff_dotProduct_mulVec]
  constructor
  · apply Matrix.IsHermitian.ext
    intro i j
    simp [reprState,← adj,Matrix.star_eq_conjTranspose]
  · intro x
    have a := pos (vecMulVec x (star x)) (nonneg_iff_posSemidef.mpr (posSemidef_vecMulVec_self_star x))
    rw [← reprPair,Matrix.mul_vecMulVec,trace_vecMulVec,dotProduct_comm] at a
    exact a

theorem reprUnique (X Y : CMat α) (test : ∀ A, trace (X*A) = trace (Y*A)) : X=Y := by
  ext i j
  simpa [trace_mul_single] using test (Matrix.single j i 1)

def stateVia (P : CMat α →ₗ[ℂ] CMat α) (ρ : CMat α) : CMat α :=
  reprState ((Matrix.traceLinearMap α ℂ ℂ).comp ((LinearMap.mulLeft ℂ ρ).comp P))

theorem viaPair (P : CMat α →ₗ[ℂ] CMat α) (ρ X : CMat α) :
    trace (stateVia P ρ*X)=trace (ρ*P X) := reprPair _ _

theorem viaPositive (P : CMat α →ₗ[ℂ] CMat α) (mono : Monotone P)
    (adj : ∀ X, P (star X)=star (P X)) (ρ : CMat α) (a : 0 ≤ ρ) :
    0 ≤ stateVia P ρ := by
  apply reprPositive
  · intro X h
    have p : 0 ≤ P X := by simpa using mono h
    let S := CFC.sqrt ρ
    have s : star S=S := adjPos (CFC.sqrt_nonneg ρ)
    have t : S*S=ρ := CFC.sqrt_mul_sqrt_self ρ a
    have e := (nonneg_iff_posSemidef.mp (star_left_conjugate_nonneg p S)).trace_nonneg
    rw [s,trace_mul_cycle,t] at e
    exact e
  intro X
  change trace (ρ*P (star X)) = star (trace (ρ*P X))
  rw [adj,← trace_conjTranspose,← Matrix.star_eq_conjTranspose,star_mul,adjPos a,trace_mul_comm]
end
end RotationMemory

/- Hardware -/
namespace RotationMemory
open Matrix Finset
open scoped MatrixOrder ComplexOrder Matrix.Norms.Operator
noncomputable section
variable {α : Type} [Fintype α] [DecidableEq α]

theorem carrier (R : CMat α) (h : 0 ≤ R) :
    ∃ Q : CMat α, star Q=Q ∧ Q*Q=Q ∧
      ∀ X : CMat α, trace (R*(star X*X))=0 ↔ X*Q=0 := by
  let S := CFC.sqrt R
  have s : 0 ≤ S := CFC.sqrt_nonneg R
  have a := adjPos s
  have ss : S*S=R := CFC.sqrt_mul_sqrt_self R h
  obtain ⟨T,t,b⟩ := innerInverse S s
  let Q := T*S
  have q : Q*Q=Q := by unfold Q; rw [mul_assoc,← mul_assoc S,t]
  have self : star Q=Q := by
    have e := killLeft Q _ (sub_nonneg.mpr b)
      (by change Q*(1-Q*star Q)*star Q=0; rw [mul_sub,mul_one,← mul_assoc,q,sub_mul,
        mul_assoc Q (star Q) (star Q),← star_mul,q,sub_self])
    change Q*(1-Q*star Q)=0 at e
    rw [mul_sub,mul_one,← mul_assoc,q,sub_eq_zero] at e
    calc
      star Q = star (Q*star Q) := congrArg star e
      _ = Q := by rw [star_mul,star_star,← e]
  have qs : Q*S=S := by
    have z : S*Q=S := by unfold Q; rw [← mul_assoc,t]
    simpa only [star_mul,self,a] using congrArg star z
  refine ⟨Q,self,q,fun X => ?_⟩
  have f : trace (R*(star X*X))=trace (star (X*S)*(X*S)) := by
    rw [star_mul,a,← mul_assoc (S*star X) X S,trace_mul_cycle (S*star X) X S,← mul_assoc S S,ss,mul_assoc]
  rw [f,(nonneg_iff_posSemidef.mp (star_mul_self_nonneg (X*S))).trace_eq_zero_iff,
    star_mul_self_eq_zero]
  constructor
  · intro e
    have u : Q = S*star T := by rw [← self]; unfold Q; rw [star_mul,a]
    rw [u,← mul_assoc,e,zero_mul]
  · intro e
    rw [← qs,← mul_assoc,e,zero_mul]
end
end RotationMemory
namespace RotationMemory
open Matrix Finset Rotation
open scoped MatrixOrder ComplexOrder Matrix.Norms.Operator
noncomputable section
variable {α : Type} [Fintype α] [DecidableEq α]

structure Retract (α : Type) [Fintype α] [DecidableEq α] where
  P : CMat α →ₗ[ℂ] CMat α
  mono : Monotone P
  unit : P 1=1
  adj : ∀ X, P (star X)=star (P X)
  idem : ∀ X, P (P X)=P X
  schwarz : ∀ X, star (P X)*P X ≤ P (star X*X)

namespace Retract
variable (R : Retract α)

theorem left (X Y : CMat α) (x : R.P X=X) (y : R.P Y=0) : R.P (star X*Y)=0 :=
  (Rotation.vanish matrixRay R.P R.mono R.idem R.schwarz X Y x y).1

theorem right (X Y : CMat α) (x : R.P X=X) (y : R.P Y=0) : R.P (Y*X)=0 := by
  have a := (Rotation.vanish matrixRay R.P R.mono R.idem R.schwarz X (star Y) x
    (by rw [R.adj,y,star_zero])).2
  rwa [star_star] at a

theorem support :
    ∃ Q : CMat α, star Q=Q ∧ Q*Q=Q ∧ ∀ X, R.P (star X*X)=0 ↔ X*Q=0 := by
  obtain ⟨Q,s,t,h⟩ := carrier _ (viaPositive R.P R.mono R.adj 1 zero_le_one)
  refine ⟨Q,s,t,fun X => ?_⟩
  have p : 0 ≤ R.P (star X*X) := by simpa using R.mono (star_mul_self_nonneg X)
  rw [← h,viaPair,one_mul,(nonneg_iff_posSemidef.mp p).trace_eq_zero_iff]

structure Cut (Q : CMat α) : Prop where
  self : star Q=Q
  sq : Q*Q=Q
  zero : ∀ X, R.P (star X*X)=0 ↔ X*Q=0

variable {R} {Q : CMat α}
theorem Cut.nullMap (h : R.Cut Q) {X : CMat α} (e : X*Q=0) : R.P X=0 := by
  have t := R.schwarz X
  rw [(h.zero X).mpr e] at t
  exact star_mul_self_eq_zero.mp (le_antisymm t (star_mul_self_nonneg _))

theorem Cut.pull (h : R.Cut Q) (X : CMat α) : R.P (X*Q)=R.P X := by
  apply sub_eq_zero.mp
  rw [← map_sub]
  apply h.nullMap
  rw [sub_mul,mul_assoc,h.sq,sub_self]

theorem Cut.reduce (h : R.Cut Q) (X : CMat α) (x : R.P X=X) : Q*X*Q=X*Q := by
  have e : R.P (1-Q)=0 := h.nullMap (by rw [sub_mul,one_mul,h.sq,sub_self])
  have a := R.left X ((1-Q)*X) x (R.right X _ x e)
  have p : star (1-Q)*(1-Q)=1-Q := by
    rw [star_sub,star_one,h.self,sub_mul,one_mul,mul_sub,mul_one,h.sq,sub_self,sub_zero]
  have k : (1-Q)*X*Q=0 := (h.zero _).mp (by rw [star_mul,mul_assoc,← mul_assoc (star (1-Q)),p]; exact a)
  rw [sub_mul,one_mul,sub_mul,sub_eq_zero] at k
  exact k.symm

theorem Cut.comm (h : R.Cut Q) (X : CMat α) (x : R.P X=X) : Q*X=X*Q := by
  have a := congrArg star (h.reduce (star X) (by rw [R.adj,x]))
  rw [star_mul,star_mul,star_mul,h.self,star_star,← mul_assoc,h.reduce X x] at a
  exact a.symm

theorem Cut.product (h : R.Cut Q) (X Y : CMat α) (x : R.P X=X) (y : R.P Y=Y) :
    R.P (X*Y)*Q=X*Q*(Y*Q) := by
  have e : R.P (X*Y-R.P (X*Y))=0 := by rw [map_sub,R.idem,sub_self]
  have k := R.left Y _ y (R.left X _ x e)
  have z := R.left _ _ (R.idem (X*Y)) e
  have a : (X*Y-R.P (X*Y))*Q=0 := (h.zero _).mp (by
    rw [star_sub,sub_mul,star_mul,map_sub,mul_assoc,k,z,sub_self])
  rw [sub_mul,sub_eq_zero] at a
  rw [← a,mul_assoc X Q,← mul_assoc Q,h.reduce Y y,mul_assoc]
end Retract
end
end RotationMemory

/- ActionCut -/
namespace RotationMemory
open Rotation Matrix Finset
open scoped MatrixOrder ComplexOrder Matrix.Norms.Operator
noncomputable section
variable {α : Type} [Fintype α] [DecidableEq α]
variable {G : Type} [Group G] [TopologicalSpace G] [CompactSpace G] [T2Space G] [ContinuousMul G]

structure ActionCut (G α : Type) [Group G] [TopologicalSpace G] [Fintype α] [DecidableEq α] where
  F : G → Op (Mat α)
  cont : Continuous F
  good : ∀ g, Admissible (F g)
  mul : ∀ g h X, F g (F h X)=F (g*h) X
  R : Retract α
  eq : ∀ X, R.P X=F 1 X
  Q : CMat α
  cut : R.Cut Q
  product : ∀ g X Y, R.P X=X → R.P Y=Y → F g (X*Y)*Q=F g X*Q*(F g Y*Q)

theorem fromHardware {W I : Type} [Monoid W] (π : W →* G)
    (T : W →* Op (Mat α)) (dense : DenseRange π)
    (letters : Set W) (gen : Submonoid.closure letters = ⊤)
    (channels : ∀ w ∈ letters, HasKraus (T w))
    (B : Mat α) (ρ : I → Mat α →L[ℝ] ℝ) (ideal : I → G → ℝ)
    (target : ∀ i, Continuous (ideal i)) (δ : ℝ)
    (word : ∀ w i, |ρ i (T w B) - ideal i (π w)| ≤ δ) :
    ∃ A : ActionCut G α, ∀ g i, |ρ i (A.F g B) - ideal i g| ≤ δ := by
  obtain ⟨F,c,a,e,m,_,p⟩ := krausReduction π T dense letters gen channels B ρ ideal target δ word
  let R : Retract α := ⟨complexify _ (a 1),fun _ _ => (a 1).2.2.2.1 _ _,
    (a 1).2.1,(a 1).2.2.1,fun X => by change F 1 (F 1 X)=F 1 X; rw [m,one_mul],toSchwarz _ (a 1)⟩
  obtain ⟨Q,s,t,z⟩ := R.support
  have h : R.Cut Q := ⟨s,t,z⟩
  have fx (g : G) (X : Mat α) : R.P (F g X)=F g X := by change F 1 (F g X)=F g X; rw [m,one_mul]
  refine ⟨⟨F,c,a,m,R,fun _ => rfl,Q,h,?_⟩,e⟩
  intro g X Y x y
  rw [← h.product _ _ (fx g X) (fx g Y)]
  change _ = F 1 (F g X*F g Y)*Q
  rw [p g X Y x y,m,mul_one]

omit [CompactSpace G] [T2Space G] [ContinuousMul G] in
theorem ActionCut.fixed (A : ActionCut G α) (g : G) (X : Mat α) :
    A.R.P (A.F g X)=A.F g X := by rw [A.eq,A.mul,one_mul]

omit [CompactSpace G] [T2Space G] [ContinuousMul G] in
theorem ActionCut.erase (A : ActionCut G α) (g : G) (X : Mat α) :
    A.F g (X*A.Q)=A.F g X := by
  have t (Y : Mat α) : A.F g (A.R.P Y)=A.F g Y := by rw [A.eq,A.mul,mul_one]
  rw [← t (X*A.Q),A.cut.pull,t]
end
end RotationMemory

/- Born -/
namespace RotationMemory
open Rotation Matrix Finset
open scoped MatrixOrder ComplexOrder Matrix.Norms.Operator
noncomputable section
variable {α : Type} [Fintype α] [DecidableEq α]

variable {R : Retract α} {Q : CMat α}
def born (ρ B : CMat α) : ℝ := (trace (ρ*B)).re

def component (R : Retract α) (ρ P : CMat α) : HS α :=
  vecM α (P*CFC.sqrt (stateVia R.P ρ))

theorem entry (R : Retract α) (ρ X Y B : CMat α) (p : 0 ≤ ρ) (x : star X=X) :
    inner ℝ (component R ρ X) (both 1 B (component R ρ Y)) =
    born ρ (R.P (X*B*Y)) := by
  let S := CFC.sqrt (stateVia R.P ρ)
  have s : star S=S := adjPos (CFC.sqrt_nonneg _)
  have t : S*S=stateVia R.P ρ := CFC.sqrt_mul_sqrt_self _ (viaPositive _ R.mono R.adj ρ p)
  change inner ℝ (vecM α (X*S)) (both 1 B (vecM α (Y*S))) = _
  rw [bothApply,mul_one,hsPair,star_mul,s,x,← mul_assoc B,← mul_assoc,trace_mul_cycle,
    ← mul_assoc S S,t,mul_assoc,← mul_assoc X,viaPair]
  rfl

theorem weight (R : Retract α) (ρ X : CMat α) (p : 0 ≤ ρ) (x : star X=X) (e : X*X=X) :
    ‖component R ρ X‖^2=born ρ (R.P X) := by
  have a := entry R ρ X X 1 p x
  have b (v : HS α) : both 1 1 v=v := by
    obtain ⟨Y,rfl⟩ := (vecM α).surjective v
    rw [bothApply,one_mul,mul_one]
  rwa [b,real_inner_self_eq_norm_sq,mul_one,e] at a

def midpointLaw (ρ σ M : CMat α) := (born ρ M + born σ M)/2

theorem bornSum {J : Type} [Fintype J] (ρ : CMat α) (X : J → CMat α) :
    ∑ j, born ρ (R.P (X j)) = born ρ (R.P (∑ j, X j)) := by
  simp [born,map_sum,Finset.mul_sum,trace_sum,Complex.re_sum]

theorem sumEntries {J : Type} [Fintype J] (h : R.Cut Q) (B : CMat α) (b : R.P B=B)
    (ρ : CMat α) (X : J → CMat α) (t : ∑ j, X j=Q) :
    ∑ j, ∑ k, born ρ (R.P (X j*B*X k)) = born ρ B := by
  simp only [bornSum,← Finset.mul_sum,← Finset.sum_mul,t]
  rw [h.reduce B b,h.pull,b]

theorem pullUnit (h : R.Cut Q) : R.P Q=1 := by simpa [R.unit] using h.pull 1
end
end RotationMemory
namespace RotationMemory
open Rotation Matrix Finset
open scoped MatrixOrder ComplexOrder Matrix.Norms.Operator
noncomputable section
variable {α : Type} [Fintype α] [DecidableEq α]

variable {R : Retract α} {Q : CMat α} {J : Type} [Fintype J]
structure Resolution (Q : CMat α) (X : J → CMat α) : Prop where
  total : ∑ j, X j=Q
  adj : ∀ j, star (X j)=X j
  sq : ∀ j, X j*X j=X j

variable {X : J → CMat α}

theorem Resolution.mass (d : Resolution Q X) (R : Retract α)
    (ρ σ : CMat α) (p : 0 ≤ ρ) (q : 0 ≤ σ) (j : J) :
    ‖component R ρ (X j)‖^2+‖component R σ (X j)‖^2=2*midpointLaw ρ σ (R.P (X j)) := by
  rw [weight _ _ _ p (d.adj j) (d.sq j),weight _ _ _ q (d.adj j) (d.sq j)]
  unfold midpointLaw
  ring

theorem Resolution.nn (d : Resolution Q X) (R : Retract α)
    (ρ σ : CMat α) (p : 0 ≤ ρ) (q : 0 ≤ σ) (j : J) :
    0 ≤ midpointLaw ρ σ (R.P (X j)) := by
  linarith only [d.mass R ρ σ p q j,sq_nonneg ‖component R ρ (X j)‖,sq_nonneg ‖component R σ (X j)‖]

theorem Resolution.gain (d : Resolution Q X) (h : R.Cut Q)
    (ρ σ : CMat α) (p : 0 ≤ ρ) (q : 0 ≤ σ) (B : CMat α) (b : R.P B=B)
    (lo : -1 ≤ B) (hi : B ≤ 1) (t : J → J)
    (off : ∀ j k, k ≠ t j → X j*B*X k=0)
    (v : ℝ) (test : 2*v ≤ born ρ B-born σ B) :
    v ≤ ∑ j, Real.sqrt (midpointLaw ρ σ (R.P (X j))) *
      Real.sqrt (midpointLaw ρ σ (R.P (X (t j)))) := by
  classical
  have hc (x : HS α) : ‖both 1 B x‖ ≤ ‖x‖ := by
    obtain ⟨Y,rfl⟩ := (vecM α).surjective x
    rw [bothApply,mul_one]
    exact hsLeft B (contractionSquare B lo hi).1 (contractionSquare B lo hi).2 Y
  have w (j : J) : ‖component R ρ (X j)‖^2+‖component R σ (X j)‖^2=
      2*(Real.sqrt (midpointLaw ρ σ (R.P (X j))))^2 := by
    rw [Real.sq_sqrt (d.nn R ρ σ p q j),d.mass R ρ σ p q]
  apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ)<2)
  apply test.trans
  rw [← sumEntries h B b ρ X d.total,← sumEntries h B b σ X d.total,
    ← sum_sub_distrib,Finset.mul_sum]
  apply sum_le_sum
  intro j _
  rw [← sum_sub_distrib,sum_eq_single (t j),← mul_assoc]
  · have a := blockEstimate _ hc _ _ _ _ _ _ (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (w j) (w (t j))
    rw [entry _ _ _ _ _ p (d.adj j),entry _ _ _ _ _ q (d.adj j)] at a
    exact a
  · intro k _ ne
    simp [off j k ne,born]
  · simp
end
end RotationMemory

/- Sectors -/
namespace RotationMemory
open Rotation Matrix Finset
open scoped MatrixOrder ComplexOrder Matrix.Norms.Operator
noncomputable section
variable {α : Type} [Fintype α] [DecidableEq α]

theorem projectionCount {J : Type} [Fintype J] (X : J → CMat α)
    (sq : ∀ j, X j*X j=X j) (orth : ∀ j k, j ≠ k → X j*X k=0)
    (nz : ∀ j, X j≠0) : Fintype.card J ≤ Fintype.card α := by
  classical
  have ex (j : J) : ∃ x : α → ℂ, X j *ᵥ x ≠ 0 := by
    by_contra! h
    apply nz j
    ext a b
    simpa using congrFun (h (Pi.single b 1)) a
  choose u hu using ex
  have li : LinearIndependent ℂ (fun j => X j *ᵥ u j) := by
    rw [Fintype.linearIndependent_iff]
    intro f h j
    have a := congrArg (Matrix.toLin' (X j)) h
    rw [map_sum,map_zero] at a
    simp only [map_smul,Matrix.toLin'_apply,Matrix.mulVec_mulVec] at a
    rw [sum_eq_single j,sq] at a
    · exact (smul_eq_zero.mp a).resolve_right (hu j)
    · intro k _ ne
      rw [orth j k ne.symm,zero_mulVec,smul_zero]
    · simp
  simpa using li.fintype_card_le_finrank

variable {n : ℕ}
structure Sectors (Q : CMat α) (L : Finset ℕ) (X : Lab n → CMat α) extends Resolution Q X where
  orth : ∀ j k, j ≠ k → X j*X k=0
  layers : ∀ S, X S ≠ 0 ↔ S.card ∈ L
  small : ∀ j ∈ L, 4*j<n

variable {Q : CMat α} {L : Finset ℕ} {X : Lab n → CMat α}
theorem Sectors.cost (d : Sectors Q L X) (o : Fin n) :
    ∑ j ∈ L, n.choose j ≤ Fintype.card α := by
  rw [← maskCard o L,← Fintype.card_coe]
  exact projectionCount (fun S : ↥(active (mask (n:=n) L)) => X S.val)
    (fun S => d.sq _) (fun S T h => d.orth _ _ (fun eq => h (Subtype.ext eq)))
    (fun S => (d.layers _).mpr ((maskSpec o L _).mp S.property))

theorem Sectors.selection (d : Sectors Q L X) (hn : 3 ≤ n) (i : Fin n)
    (B : CMat α) (cov : ∀ S T h, pairSign {i} h • (X S*B*X T) =
      (pairSign S h * pairSign T h) • (X S*B*X T)) :
    ∀ S T, T ≠ switch i S → X S*B*X T=0 := by
  intro S T ne
  by_contra nz
  have a : X S ≠ 0 := fun eq => nz (by rw [eq,zero_mul,zero_mul])
  have b : X T ≠ 0 := fun eq => nz (by rw [eq,mul_zero])
  have sw := detectToggle i S T (d.small _ ((d.layers _).mp a)) (d.small _ ((d.layers _).mp b))
    hn (fun h => smul_left_injective ℝ nz (cov S T h))
  exact ne (Finset.ext fun j => (sw j).trans (switchMem i j S).symm)
end
end RotationMemory

/- AxisAvg -/
namespace RotationMemory
open Rotation Matrix Finset
open scoped MatrixOrder ComplexOrder Matrix.Norms.Operator
noncomputable section
variable {α : Type} [Fintype α] [DecidableEq α]
variable {G : Type} [Group G] [TopologicalSpace G]

variable {H : Type} [Group H] [Fintype H]

theorem detectorAxis (A : ActionCut G α) (e : H →* G) (χ : H →* ℝ)
    (sq : ∀ h, χ h * χ h = 1) (g : G) (B : Mat α) (lo : -1 ≤ B) (hi : B ≤ 1)
    (r : Mat α →L[ℝ] ℝ) (v : ℝ) (test : ∀ h, v ≤ χ h * r (A.F (e h*g) B)) :
    ∃ D : Mat α, A.R.P D=D ∧ -1 ≤ D ∧ D ≤ 1 ∧ v ≤ r D ∧
      ∀ k, A.F (e k) D=χ k • D := by
  let Y (h : H) := χ h • A.F (e h*g) B
  let c := (Fintype.card H : ℝ)⁻¹
  let D := c • ∑ h, Y h
  have sum : ∑ _h : H, c = 1 := by simp [c,Fintype.card_ne_zero]
  have cn : 0 ≤ c := by unfold c; positivity
  have bd (h : H) : Y h ∈ Set.Icc (-1 : Mat α) 1 := by
    have a := A.good (e h*g)
    have l := a.2.2.2.1 _ _ lo
    have u := a.2.2.2.1 _ _ hi
    rw [map_neg,a.2.1] at l
    rw [a.2.1] at u
    have s : χ h=1 ∨ χ h= -1 := by
      apply eq_or_eq_neg_of_sq_eq_sq
      simpa [pow_two] using sq h
    rcases s with t|t
    · simpa [Y,t] using (show A.F (e h*g) B ∈ Set.Icc (-1 : Mat α) 1 from ⟨l,u⟩)
    · simp only [Y,t,neg_smul,one_smul]
      exact ⟨neg_le_neg u,by simpa using neg_le_neg l⟩
  have a : D ∈ Set.Icc (-1 : Mat α) 1 := by
    unfold D
    rw [smul_sum]
    exact (convex_Icc _ _).sum_mem (fun _ _ => cn) sum (fun i _ => bd i)
  refine ⟨D,?_,a.1,a.2,?_,?_⟩
  · rw [A.eq]
    simp only [D,Y,map_smul,map_sum,A.mul,one_mul]
  · have b := sum_le_sum (s:=univ) fun h _ => mul_le_mul_of_nonneg_left (test h) cn
    rw [← sum_mul,sum,one_mul,← mul_sum] at b
    simpa only [D,Y,map_smul,map_sum,smul_eq_mul] using b
  intro k
  have eq (h : H) : A.F (e k) (Y h)=χ k • Y (k*h) := by
    simp only [Y,map_smul,A.mul,map_mul,mul_assoc,smul_smul,← mul_assoc (χ k),sq,one_mul]
  unfold D
  rw [map_smul,map_sum,smul_comm (χ k) c]
  congr 1
  rw [smul_sum]
  exact (sum_congr rfl (fun h _ => eq h)).trans
    (Equiv.sum_comp (Equiv.mulLeft k) (fun h => χ k • Y h))
end
end RotationMemory

/- MeasureCut -/
namespace RotationMemory
open Rotation Matrix Finset
open scoped MatrixOrder ComplexOrder Matrix.Norms.Operator
noncomputable section
variable {α : Type} [Fintype α] [DecidableEq α]
variable {G : Type} [Group G] [TopologicalSpace G] [CompactSpace G] [T2Space G] [ContinuousMul G]

variable {H : Type} [Group H] [Fintype H] {n : ℕ}

def meter (ρ : Mat α) : Mat α →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    (show Mat α →ₗ[ℝ] ℝ from
      { toFun := born ρ
        map_add' := by simp [born,mul_add]
        map_smul' := by simp [born] })

def Catalog (A : ActionCut G α) (e : H →* G) (χ : Fin n → H →* ℝ) : Prop :=
  ∃ (L : Finset ℕ) (X : Lab n → Mat α), Sectors A.Q L X ∧
    ∀ (i : Fin n) (D : Mat α), A.R.P D=D → (∀ k, A.F (e k) D=χ i k • D) →
      ∀ S T h, pairSign {i} h • (X S*D*X T) = (pairSign S h * pairSign T h) • (X S*D*X T)

theorem hardwareMeasurement {W : Type} [Monoid W] (π : W →* G)
    (T : W →* Op (Mat α)) (dense : DenseRange π)
    (letters : Set W) (gen : Submonoid.closure letters = ⊤)
    (channels : ∀ w ∈ letters, HasKraus (T w))
    (hn : 3 ≤ n) (B : Mat α) (lo : -1 ≤ B) (hi : B ≤ 1)
    (ρ : Fin n → Bool → Mat α) (pos : ∀ i s, 0 ≤ ρ i s) (unit : ∀ i s, trace (ρ i s)=1)
    (ideal : Fin n → G → ℝ) (cont : ∀ i, Continuous (ideal i)) (v : ℝ)
    (word : ∀ w i s, |born (ρ i s) (T w B) - (if s then ideal i (π w) else -ideal i (π w))| ≤ 1-v)
    (e : H →* G) (χ : Fin n → H →* ℝ) (sq : ∀ i h, χ i h * χ i h = 1)
    (g : Fin n → G) (target : ∀ i h, ideal i (e h*g i)=χ i h)
    (labels : ∀ A : ActionCut G α, Catalog A e χ) :
    ∃ (L : Finset ℕ) (M : Lab n → Mat α), (∀ S, 0 ≤ M S) ∧ ∑ S, M S=1 ∧
      (∀ j ∈ L, 4*j<n) ∧ (∑ j ∈ L, n.choose j) ≤ Fintype.card α ∧
      (∀ S, S.card ∉ L → M S=0) ∧
      ∀ i, let p := fun S => midpointLaw (ρ i true) (ρ i false) (M S)
           (∀ S, 0 ≤ p S) ∧ ∑ S, p S=1 ∧ v ≤ ∑ S, Real.sqrt (p S)*Real.sqrt (p (switch i S)) := by
  let goal (a : Fin n × Bool) (x : G) := if a.2 then ideal a.1 x else -ideal a.1 x
  have c (a : Fin n × Bool) : Continuous (goal a) := by
    unfold goal
    cases h : a.2 <;> simp only [Bool.false_eq_true,↓reduceIte] <;> first | exact cont _ | exact (cont _).neg
  obtain ⟨A,ok⟩ := fromHardware π T dense letters gen channels B
    (fun a : Fin n × Bool => meter (ρ a.1 a.2)) goal c (1-v) (fun w a => word w a.1 a.2)
  obtain ⟨L,X,d,cov⟩ := labels A
  have total : ∑ S, A.R.P (X S)=1 := by rw [← map_sum,d.total,pullUnit A.cut]
  refine ⟨L,fun S => A.R.P (X S),?_,total,d.small,d.cost ⟨0,by omega⟩,?_,?_⟩
  · intro S
    have a := star_mul_self_nonneg (X S)
    rw [d.adj,d.sq] at a
    simpa using A.R.mono a
  · intro S no
    change A.R.P (X S)=0
    rw [show X S=0 from Classical.byContradiction fun nz => no ((d.layers S).mp nz),map_zero]
  intro i
  refine ⟨d.toResolution.nn _ _ _ (pos _ _) (pos _ _),?_,?_⟩
  · have u (s : Bool) : ∑ S, born (ρ i s) (A.R.P (X S))=1 := by
      rw [bornSum,d.total,pullUnit A.cut]
      simp [born,unit]
    simp only [midpointLaw,← sum_div,sum_add_distrib,u]
    norm_num
  let r := meter (ρ i true) - meter (ρ i false)
  have test (h : H) : 2*v ≤ χ i h * r (A.F (e h*g i) B) := by
    have p := abs_le.mp (ok (e h*g i) (i,true))
    have q := abs_le.mp (ok (e h*g i) (i,false))
    simp only [goal,Bool.false_eq_true,↓reduceIte,target] at p q
    have s : χ i h=1 ∨ χ i h= -1 := by
      apply eq_or_eq_neg_of_sq_eq_sq
      simpa [pow_two] using sq i h
    simp only [r,sub_apply]
    rcases s with t|t <;> rw [t] <;> linarith
  obtain ⟨D,b,l,u,a,k⟩ := detectorAxis A e (χ i) (sq i) (g i) B lo hi r (2*v) test
  exact d.toResolution.gain A.cut _ _ (pos _ _) (pos _ _) D b l u (switch i)
    (d.selection hn i D (cov i D b k)) v a
end
end RotationMemory

/- PairFrame -/
namespace RotationMemory
open Rotation Matrix Finset
open scoped MatrixOrder ComplexOrder Matrix.Norms.Operator
noncomputable section
variable {α : Type} [Fintype α] [DecidableEq α]
variable {G : Type} [Group G] [TopologicalSpace G]

variable {H : Type} [Group H] {n : ℕ}

/-- Ordinary pair flips on the live part. A sector X may also contain
a silent part. Only Y must be an eigenspace of the implementer. -/
structure PairFrame (A : ActionCut G α) (e : H →* G) (χ : Fin n → H →* ℝ) where
  L : Finset ℕ
  X : Lab n → CMat α
  Y : Lab n → CMat α
  res : Resolution A.Q X
  orth : ∀ S T, S ≠ T → X S*X T=0
  layers : ∀ S, X S ≠ 0 ↔ S.card ∈ L
  half : ∀ j ∈ L, 2*j ≤ n
  right : ∀ S, A.Q*Y S=Y S
  silent : ∀ (i : Fin n) (D : CMat α), A.R.P D=D → (∀ k, A.F (e k) D=χ i k • D) →
    ∀ S, (X S-Y S)*D=0 ∧ D*(X S-Y S)=0
  pair : Fin n × Fin n → H
  sign : ∀ i h, χ i (pair h)=pairSign {i} h
  U : Fin n × Fin n → CMat α
  implement : ∀ h D, A.R.P D=D → A.F (e (pair h)) D*A.Q=U h*(D*A.Q)*star (U h)
  row : ∀ S h, Y S*U h=pairSign S h • Y S
  col : ∀ S h, star (U h)*Y S=pairSign S h • Y S

theorem frameCatalog (o : Fin n) (below : Fintype.card α < 2^(n/2))
    (A : ActionCut G α) (e : H →* G) (χ : Fin n → H →* ℝ) (f : PairFrame A e χ) :
    Catalog A e χ := by
  have cost : ∑ j ∈ f.L, n.choose j ≤ Fintype.card α := by
    rw [← maskCard o f.L,← Fintype.card_coe]
    exact projectionCount (fun S : ↥(active (mask (n:=n) f.L)) => f.X S.val)
      (fun S => f.res.sq _) (fun S T ne => f.orth _ _ (fun eq => ne (Subtype.ext eq)))
      (fun S => (f.layers _).mpr ((maskSpec o _ _).mp S.property))
  have small (j) (hj : j ∈ f.L) : 4*j<n :=
    strictList _ _ _ below (f.half j hj)
      ((single_le_sum (f:=fun k => n.choose k) (fun _ _ => Nat.zero_le _) hj).trans cost)
  refine ⟨f.L,f.X,⟨f.res,f.orth,f.layers,small⟩,?_⟩
  intro i D d k S T h
  have a := (f.silent i D d k S).1
  have b := (f.silent i D d k T).2
  rw [sub_mul,sub_eq_zero] at a
  rw [mul_sub,sub_eq_zero] at b
  have replaceEntry : f.X S*D*f.X T=f.Y S*(D*A.Q)*f.Y T := by
    rw [a,mul_assoc,b,mul_assoc (f.Y S) (D*A.Q),mul_assoc D,f.right]
  have u := f.implement h D d
  rw [k,f.sign,smul_mul_assoc] at u
  rw [replaceEntry,← smul_mul_assoc,← mul_smul_comm,u,
    ← mul_assoc (f.Y S) _ (star _),← mul_assoc (f.Y S) (f.U h),
    mul_assoc _ (star _),f.row,f.col,smul_mul_assoc,smul_mul_assoc,mul_smul_comm,smul_smul]
end
end RotationMemory
namespace RotationMemory
open Rotation Matrix Finset
open scoped MatrixOrder ComplexOrder Matrix.Norms.Operator
noncomputable section
variable {α : Type} [Fintype α] [DecidableEq α]
variable {G : Type} [Group G] [TopologicalSpace G] [CompactSpace G] [T2Space G] [ContinuousMul G]

variable {H : Type} [Group H] [Fintype H] {n : ℕ}
theorem hardwareShell {W : Type} [Monoid W] (π : W →* G)
    (T : W →* Op (Mat α)) (dense : DenseRange π)
    (letters : Set W) (gen : Submonoid.closure letters = ⊤)
    (channels : ∀ w ∈ letters, HasKraus (T w))
    (hn : 3 ≤ n) (B : Mat α) (lo : -1 ≤ B) (hi : B ≤ 1)
    (ρ : Fin n → Bool → Mat α) (pos : ∀ i s, 0 ≤ ρ i s) (unit : ∀ i s, trace (ρ i s)=1)
    (ideal : Fin n → G → ℝ) (cont : ∀ i, Continuous (ideal i)) (v : ℝ)
    (word : ∀ w i s, |born (ρ i s) (T w B) - (if s then ideal i (π w) else -ideal i (π w))| ≤ 1-v)
    (e : H →* G) (χ : Fin n → H →* ℝ) (sq : ∀ i h, χ i h * χ i h = 1)
    (g : Fin n → G) (target : ∀ i h, ideal i (e h*g i)=χ i h)
    (below : Fintype.card α < 2^(n/2))
    (frames : ∀ A : ActionCut G α, Nonempty (PairFrame A e χ)) :
    ∃ M : Lab n → Mat α, (∀ S, 0 ≤ M S) ∧ ∑ S, M S=1 ∧
      ∃ s : Shell n (Fintype.card α) v, s.cost ≤
        information (fun i S => midpointLaw (ρ i true) (ρ i false) (M S)/n) := by
  have label (A : ActionCut G α) := frameCatalog ⟨0,by omega⟩ below A e χ (Classical.choice (frames A))
  obtain ⟨L,M,p,u,small,budget,z,law⟩ := hardwareMeasurement π T dense letters gen channels
    hn B lo hi ρ pos unit ideal cont v word e χ sq g target label
  refine ⟨M,p,u,?_⟩
  apply measuredLower (n:=n) (by omega) (fun i S => midpointLaw (ρ i true) (ρ i false) (M S))
    (fun i => (law i).1) (fun i => (law i).2) L (fun j hj => by have := small j hj; omega) budget
  intro i S no
  simp [z S no,midpointLaw,born]
end
end RotationMemory
end

/- RotationAction -/
section
/- Clasp -/
namespace RotationMemory
open Rotation Matrix Finset
open scoped MatrixOrder ComplexOrder Matrix.Norms.Operator
noncomputable section
variable {α : Type} [Fintype α] [DecidableEq α]
variable {G : Type} [Group G] [TopologicalSpace G]
variable (A : ActionCut G α)

def sliceMap (g : G) : CMat α →ₗ[ℂ] CMat α :=
  (LinearMap.mulRight ℂ A.Q).comp (complexify _ (A.good g))

theorem sliceVal (g : G) (X : CMat α) : sliceMap A g X=A.F g X*A.Q := rfl

theorem sliceAdj (g : G) (X : CMat α) :
    sliceMap A g (star X)=star (sliceMap A g X) := by
  rw [sliceVal,sliceVal,star_mul,A.cut.self,← (A.good g).2.2.1,A.cut.comm _ (A.fixed _ _)]

theorem sliceZero (X : CMat α) (x : A.R.P X=0) (g : G) : sliceMap A g X=0 := by
  rw [A.eq] at x
  rw [sliceVal,← mul_one g,← A.mul,x,map_zero,zero_mul]

theorem sliceLeft (g : G) (X Y : CMat α) (x : A.R.P X=X) :
    sliceMap A g (X*Y)=sliceMap A g X*sliceMap A g Y := by
  have z := A.R.left (star X) (Y-A.R.P Y) (by rw [A.R.adj,x]) (by rw [map_sub,A.R.idem,sub_self])
  rw [star_star,mul_sub] at z
  have k := sliceZero A _ z g
  rw [map_sub,sub_eq_zero] at k
  rw [k,sliceVal,A.product _ _ _ x (A.R.idem Y),A.eq,A.mul,mul_one]
  rfl

theorem sliceRight (g : G) (X Y : CMat α) (x : A.R.P X=X) :
    sliceMap A g (Y*X)=sliceMap A g Y*sliceMap A g X := by
  apply star_injective
  rw [← sliceAdj,star_mul,sliceLeft A _ _ _ (by rw [A.R.adj,x]),sliceAdj,sliceAdj,star_mul]

theorem sliceUnit (g : G) : sliceMap A g 1=A.Q := by rw [sliceVal,(A.good g).2.1,one_mul]

theorem sliceR (g : G) (X : CMat α) : sliceMap A g X*A.Q=sliceMap A g X := by
  rw [sliceVal,mul_assoc,A.cut.sq]

theorem sliceL (g : G) (X : CMat α) : A.Q*sliceMap A g X=sliceMap A g X := by
  rw [sliceVal,← mul_assoc,A.cut.reduce _ (A.fixed _ _)]

def clasp (g : G) : CMat α :=
  (∑ i : α, ∑ j : α, sliceMap A g (Matrix.single i j 1) *
    sliceMap A 1 (Matrix.single j i 1)) + (1-A.Q)

theorem claspMove (g : G) (X : CMat α) (x : A.R.P X=X) :
    sliceMap A g X*clasp A g=clasp A g*sliceMap A 1 X := by
  have l (i j : α) : X*Matrix.single i j 1=∑ k, X k i • Matrix.single k j 1 := by
    ext a b
    simp [Matrix.mul_apply,Matrix.single_apply,Matrix.sum_apply,ite_and]
  have r (i j : α) : Matrix.single j i 1*X=∑ k, X i k • Matrix.single j k 1 := by
    ext a b
    simp [Matrix.mul_apply,Matrix.single_apply,Matrix.sum_apply,ite_and]
  unfold clasp
  rw [mul_add,add_mul,mul_sub,sub_mul,mul_one,one_mul,sliceR,sliceL]
  simp only [sub_self,add_zero,Finset.mul_sum,Finset.sum_mul]
  simp only [← mul_assoc,← sliceLeft A g X _ x]
  simp only [mul_assoc,← sliceRight A 1 X _ x,l,r,map_sum,Finset.sum_mul,Finset.mul_sum,
    map_smul,smul_mul_assoc,mul_smul_comm]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_comm]
end
end RotationMemory
namespace RotationMemory
open Rotation Matrix Finset
open scoped MatrixOrder ComplexOrder Matrix.Norms.Operator
noncomputable section
variable {α : Type} [Fintype α] [DecidableEq α]
variable {G : Type} [Group G] [TopologicalSpace G]
variable (A : ActionCut G α)

set_option maxHeartbeats 900000 in
theorem claspUnit : IsUnit (clasp A 1) := by
  let B (i j : α) := sliceMap A 1 (Matrix.single i j 1)
  have st (i j) : star (B i j)=B j i := by
    unfold B
    rw [← sliceAdj]
    simp [Matrix.star_eq_conjTranspose]
  have pos (i j) : 0 ≤ B i j*B j i := by rw [← st i j]; exact mul_star_self_nonneg _
  have q : (1-A.Q)*star (1-A.Q)=1-A.Q := by
    rw [star_sub,star_one,A.cut.self,mul_sub,mul_one,sub_mul,one_mul,A.cut.sq,sub_self,sub_zero]
  have p : 0 ≤ 1-A.Q := by simpa only [q] using mul_star_self_nonneg (1-A.Q)
  have ker (T : CMat α) (zero : T*clasp A 1=0) : T=0 := by
    have kill (Y : CMat α) (h : Y*star Y ≤ clasp A 1) : T*Y=0 := by
      have z := star_left_conjugate_le_conjugate h (star T)
      rw [star_star,zero,zero_mul,← mul_assoc T,mul_assoc (T*Y),← star_mul] at z
      exact mul_star_self_eq_zero.mp (le_antisymm z (mul_star_self_nonneg _))
    have f (i : α) : T*B i i=0 := by
      apply kill
      rw [st]
      have np (i : α) : 0 ≤ ∑ j, B i j*B j i := sum_nonneg fun _ _ => pos _ _
      exact (single_le_sum (fun j _ => pos i j) (mem_univ i)).trans
        ((single_le_sum (fun j _ => np j) (mem_univ i)).trans (le_add_of_nonneg_right p))
    have e := kill (1-A.Q) (by
      rw [q]
      exact le_add_of_nonneg_left (sum_nonneg fun i _ => sum_nonneg fun j _ => pos i j))
    have a : T*A.Q=0 := by
      rw [← sliceUnit A 1,← Matrix.sum_single_one,map_sum,Finset.mul_sum]
      exact sum_eq_zero fun i _ => f i
    rwa [mul_sub,mul_one,a,sub_zero] at e
  rw [IsArtinianRing.isUnit_iff_isRightRegular]
  intro X Y h
  change X*clasp A 1=Y*clasp A 1 at h
  exact sub_eq_zero.mp (ker (X-Y) (by rw [sub_mul,h,sub_self]))
end
end RotationMemory
namespace RotationMemory
open Rotation Matrix Finset
open scoped MatrixOrder ComplexOrder Matrix.Norms.Operator
noncomputable section
variable {α : Type} [Fintype α] [DecidableEq α]
variable {G : Type} [Group G] [TopologicalSpace G]
variable (A : ActionCut G α)

open Filter Topology

def Inside (Z : CMat α) : Prop :=
  ∀ Y : CMat α, (∀ g X, Commute (sliceMap A g X) Y) → Commute Z Y

def Implements (g : G) (Z : CMat α) : Prop :=
  ∀ h X, Z*sliceMap A h X=sliceMap A (g*h) X*Z

theorem claspInside (g : G) : Inside A (clasp A g) := by
  intro Y y
  have q := y 1 1
  rw [sliceUnit] at q
  unfold clasp
  apply Commute.add_left _ ((Commute.one_left Y).sub_left q)
  exact Commute.sum_left _ _ _ fun _ _ => Commute.sum_left _ _ _ fun _ _ =>
    (y _ _).mul_left (y _ _)

theorem claspImplements (g : G) : Implements A g (clasp A g) := by
  intro h X
  have a := claspMove A g (A.F h X) (A.fixed h X)
  simp only [sliceVal,A.mul,one_mul] at a
  exact a.symm

def realized : Subgroup G where
  carrier := {g | ∃ u : (CMat α)ˣ, Inside A u.val ∧ Implements A g u.val}
  one_mem' := ⟨1,fun Y _ => Commute.one_left Y,fun h X => by simp⟩
  mul_mem' := by
    rintro g h ⟨u,p,x⟩ ⟨v,q,y⟩
    refine ⟨u*v,fun Y c => (p Y c).mul_left (q Y c),?_⟩
    intro k X
    rw [Units.val_mul,mul_assoc,y,← mul_assoc,x,mul_assoc,mul_assoc g]
  inv_mem' := by
    rintro g ⟨u,p,x⟩
    refine ⟨u⁻¹,fun Y c => (p Y c).units_inv_left,?_⟩
    intro k X
    have z := x (g⁻¹*k) X
    rw [mul_inv_cancel_left] at z
    apply u.mul_right_inj.mp
    rw [← mul_assoc,Units.mul_inv,one_mul,← mul_assoc,z,mul_assoc,Units.mul_inv,mul_one]

theorem continuousClasp : Continuous (clasp A) := by
  have f (X : CMat α) : Continuous (fun g => sliceMap A g X) :=
    (A.cont.clm_apply continuous_const).mul continuous_const
  unfold clasp
  exact (continuous_finsetSum _ (fun i _ => continuous_finsetSum _ (fun j _ =>
    (f _).mul continuous_const))).add continuous_const

theorem connectedLift [ContinuousMul G] [PreconnectedSpace G] (g : G) :
    ∃ u : (CMat α)ˣ, Inside A u.val ∧ Implements A g u.val := by
  have d : (clasp A 1).det ≠ 0 := isUnit_iff_ne_zero.mp
    ((Matrix.isUnit_iff_isUnit_det _).mp (claspUnit A))
  have n : (realized A : Set G) ∈ 𝓝 (1:G) := by
    filter_upwards [((continuousClasp A).matrix_det.continuousAt.eventually_ne d)] with k hk
    have u : IsUnit (clasp A k) := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hk)
    exact ⟨u.unit,claspInside A k,claspImplements A k⟩
  have o := (realized A).isOpen_of_mem_nhds n
  have e : IsClopen (realized A : Set G) := ⟨(realized A).isClosed_of_isOpen o,o⟩
  change g ∈ (realized A : Set G)
  rw [e.eq_univ ⟨1,(realized A).one_mem⟩]
  trivial
end
end RotationMemory

/- Polar -/
namespace RotationMemory
open Rotation Matrix Finset
open scoped MatrixOrder ComplexOrder Matrix.Norms.Operator
noncomputable section
variable {α : Type} [Fintype α] [DecidableEq α]
variable {G : Type} [Group G] [TopologicalSpace G]
variable (A : ActionCut G α)

theorem insideStar {Z : CMat α} (a : Inside A Z) : Inside A (star Z) := by
  intro Y y
  have b (g : G) (X : CMat α) : Commute (sliceMap A g X) (star Y) := by
    have h := commute_star_star.mpr (y g (star X))
    rwa [sliceAdj,star_star] at h
  simpa only [star_star] using commute_star_star.mpr (a _ b)

theorem sqrtComm {X Y : CMat α} (a : 0 ≤ X) (h : Commute X Y) :
    Commute (CFC.sqrt X) Y := by
  rw [CFC.sqrt_eq_cfc,cfc_nnreal_eq_real _ X a]
  exact h.cfc (by rw [adjPos a]; exact h) _

theorem polarLift (g : G) (Z : CMat α) (u : IsUnit Z) (a : Inside A Z)
    (m : Implements A g Z) :
    ∃ U : CMat α, Inside A U ∧ Implements A g U ∧ star U*U=1 ∧ U*star U=1 ∧
      (star Z=Z → star U=U) := by
  let P := star Z*Z
  have p : 0 ≤ P := star_mul_self_nonneg _
  have pu : IsUnit P := u.star.mul u
  let s := ((CFC.isUnit_sqrt_iff P p).mpr pu).unit
  have st : star s.val=s.val := adjPos (CFC.sqrt_nonneg P)
  have ss : s.val*s.val=P := CFC.sqrt_mul_sqrt_self _ p
  have si : star (↑s⁻¹ : CMat α)=↑s⁻¹ := by
    apply s.mul_right_inj.mp
    have k := congrArg star (Units.inv_mul s)
    rw [star_mul,st,star_one] at k
    rw [Units.mul_inv s]
    exact k
  have ii : Inside A (↑s⁻¹ : CMat α) := by
    intro Y y
    have z : Commute s.val Y := sqrtComm p (((insideStar A a) Y y).mul_left (a Y y))
    exact z.units_inv_left
  let U : CMat α := Z*↑s⁻¹
  have left : star U*U=1 := by
    unfold U
    rw [star_mul,si,← mul_assoc,mul_assoc _ (star Z) Z,← show s.val*s.val=star Z*Z from ss,
      ← mul_assoc,Units.inv_mul s,one_mul,Units.mul_inv s]
  refine ⟨U,fun Y y => (a Y y).mul_left (ii Y y),?_,left,mul_eq_one_comm.mp left,?_⟩
  · intro h X
    have k := congrArg star (m h (star X))
    rw [star_mul,star_mul,sliceAdj,sliceAdj,star_star,star_star] at k
    have z : Commute s.val (sliceMap A h X) := by
      apply sqrtComm p
      unfold Commute SemiconjBy P
      rw [mul_assoc,m,← mul_assoc,← k,mul_assoc]
    unfold U
    rw [mul_assoc,z.units_inv_left.eq,← mul_assoc,m,mul_assoc]
  intro r
  have z : Commute s.val Z := sqrtComm p (by unfold P; rw [r]; exact (Commute.refl Z).mul_left (.refl Z))
  unfold U
  rw [star_mul,si,r,z.units_inv_left.eq]
end
end RotationMemory
namespace RotationMemory
open Rotation Matrix Finset
open scoped MatrixOrder ComplexOrder Matrix.Norms.Operator
noncomputable section
variable {α : Type} [Fintype α] [DecidableEq α]
variable {G : Type} [Group G] [TopologicalSpace G]
variable (A : ActionCut G α)


theorem phaseAvoid (V : CMat α) :
    ∃ z : ℂ, star z ≠ 0 ∧ IsUnit (algebraMap ℂ (CMat α) (z/star z) - V) := by
  let f (x : ℝ) : ℂ := x + Complex.I
  have nz (x) : star (f x) ≠ 0 := by
    intro h
    have q := congrArg Complex.im h
    simp [f] at q
  have inj : Function.Injective (fun x => f x/star (f x)) := by
    intro x y h
    have b := congrArg Complex.im ((div_eq_div_iff (nz x) (nz y)).mp h)
    simp [f,Complex.mul_im] at b
    linarith
  obtain ⟨x,h⟩ := (V.finite_spectrum.preimage inj.injOn).exists_notMem
  exact ⟨f x,nz x,spectrum.notMem_iff.mp h⟩

theorem selfCombination (u : (CMat α)ˣ) :
    ∃ z : ℂ, IsUnit (z • u.val + star z • star u.val) := by
  obtain ⟨z,nz,a⟩ := phaseAvoid (-(star u.val * (u⁻¹).val))
  have s := ((isUnit_iff_ne_zero.mpr nz).map (algebraMap ℂ (CMat α))).mul (a.mul u.isUnit)
  refine ⟨z,?_⟩
  rw [← Algebra.smul_def,sub_neg_eq_add,add_mul,mul_assoc,Units.inv_mul,mul_one,
    ← Algebra.smul_def,smul_add,smul_smul,mul_div_cancel₀ _ nz] at s
  exact s

variable [ContinuousMul G] [PreconnectedSpace G]

theorem unitaryAction (g : G) :
    ∃ U : CMat α, Inside A U ∧ Implements A g U ∧ star U*U=1 ∧ U*star U=1 := by
  obtain ⟨u,p,m⟩ := connectedLift A g
  obtain ⟨U,a,b,c,d,_⟩ := polarLift A g u u.isUnit p m
  exact ⟨U,a,b,c,d⟩

theorem flipAction (g : G) (gg : g*g=1) :
    ∃ U : CMat α, Inside A U ∧ Implements A g U ∧ star U=U ∧ U*U=1 := by
  obtain ⟨u,p,m⟩ := connectedLift A g
  obtain ⟨z,h⟩ := selfCombination u
  have k : Implements A g (star u.val) := by
    intro b X
    have r := congrArg star (m (g*b) (star X))
    rw [← mul_assoc g,gg,one_mul,star_mul,star_mul,sliceAdj,sliceAdj,star_star,star_star] at r
    exact r.symm
  let Z := z • u.val + star z • star u.val
  have iz : Inside A Z := by
    intro Y y
    unfold Commute SemiconjBy Z
    rw [add_mul,mul_add,smul_mul_assoc,smul_mul_assoc,mul_smul_comm,mul_smul_comm,
      (p Y y).eq,(insideStar A p Y y).eq]
  have mz : Implements A g Z := by
    intro b X
    unfold Z
    rw [add_mul,mul_add,smul_mul_assoc,smul_mul_assoc,mul_smul_comm,mul_smul_comm,m,k]
  obtain ⟨U,a,b,c,_,s⟩ := polarLift A g Z h iz mz
  have t := s (by unfold Z; rw [star_add,star_smul,star_smul,star_star,star_star,add_comm])
  rw [t] at c
  exact ⟨U,a,b,t,c⟩
end
end RotationMemory

/- Projective -/
namespace RotationMemory
open Rotation Matrix Finset
open scoped MatrixOrder ComplexOrder Matrix.Norms.Operator
noncomputable section
variable {α : Type} [Fintype α] [DecidableEq α]
variable {G : Type} [Group G] [TopologicalSpace G]
variable (A : ActionCut G α)

structure Symmetry (g : G) (U : CMat α) : Prop where
  inside : Inside A U
  act : Implements A g U
  adj : star U=U
  sq : U*U=1

variable {A} {g h k : G} {U V W : CMat α}
theorem Inside.times (u : Inside A U) (v : Inside A V) : Inside A (U*V) :=
  fun Y y => (u Y y).mul_left (v Y y)

theorem Implements.times (u : Implements A g U) (v : Implements A h V) :
    Implements A (g*h) (U*V) := by
  intro b X
  rw [mul_assoc,v,← mul_assoc,u,mul_assoc,mul_assoc g]

theorem Implements.central (u : Implements A 1 U) (v : Inside A V) : V*U=U*V :=
  (v U (fun b X => by
    have z := u b X
    rw [one_mul] at z
    exact z.symm)).eq

theorem Implements.back (u : Implements A g U) : Implements A g⁻¹ (star U) := by
  intro b X
  have z := congrArg star (u (g⁻¹*b) (star X))
  rw [mul_inv_cancel_left,star_mul,star_mul,sliceAdj,sliceAdj,star_star,star_star] at z
  exact z.symm

theorem projSwap (a : Symmetry A g U) (b : Symmetry A h V)
    (gg : g*g=1) (hh : h*h=1) (c : Commute g h) :
    Implements A 1 (U*V*U*V) := by
  have d := ((a.act.times b.act).times a.act).times b.act
  rwa [mul_assoc g h g,← c.eq,← mul_assoc g g,gg,one_mul,hh] at d

theorem projReverse (a : Symmetry A g U) (b : Symmetry A h V)
    (gg : g*g=1) (hh : h*h=1) (c : Commute g h) : U*V*U*V=V*U*V*U := by
  have z := (projSwap a b gg hh c).central a.inside
  have q := congrArg (fun X => U*X) z
  change U*(U*(U*V*U*V))=U*(U*V*U*V*U) at q
  simp only [← mul_assoc,a.sq,one_mul] at q
  exact q

theorem projUnique (a : Symmetry A g U) (a' : Symmetry A g W)
    (gg : g*g=1) (v : Inside A V) : U*V*U=W*V*W := by
  have z := a.act.times a'.act
  rw [gg] at z
  have t := congrArg (fun X => U*X*W) (z.central v)
  change U*(V*(U*W))*W=U*(U*W*V)*W at t
  rwa [← mul_assoc V,← mul_assoc U (V*U),mul_assoc _ W W,a'.sq,mul_one,
    ← mul_assoc U (U*W),← mul_assoc U U,a.sq,one_mul,← mul_assoc] at t

theorem projSame (a : Symmetry A g U) (b : Symmetry A h V)
    {g' h' : G} {U' V' : CMat α} (a' : Symmetry A g' U') (b' : Symmetry A h' V')
    (gg : g*g=1) (hh : h*h=1) (c : Commute g h)
    (kg : k*g*k⁻¹=g') (kh : k*h*k⁻¹=h')
    (w : Inside A W) (m : Implements A k W) (l : star W*W=1) (r : W*star W=1) :
    U*V*U*V=U'*V'*U'*V' := by
  let f (X : CMat α) := W*X*star W
  have fm (X Y) : f (X*Y)=f X*f Y := by
    unfold f
    rw [mul_assoc (W*X) (star W),← mul_assoc (star W),← mul_assoc (star W),l,one_mul]; simp only [mul_assoc]
  have fs {x : G} {X : CMat α} (a : Symmetry A x X) :
      Symmetry A (k*x*k⁻¹) (f X) := by
    refine ⟨(w.times a.inside).times (insideStar A w),(m.times a.act).times m.back,?_,?_⟩
    · unfold f; rw [star_mul,star_mul,star_star,a.adj,mul_assoc]
    · rw [← fm,a.sq];unfold f;rw [mul_one,r]
  have aa := fs a
  have bb := fs b
  rw [kg] at aa
  rw [kh] at bb
  have z := (projSwap a b gg hh c).central w
  have fix : f (U*V*U*V)=U*V*U*V := by unfold f;rw [z,mul_assoc,r,mul_one]
  have x : g'*g'=1 := by rw [← kg];rw [mul_assoc (k*g) k⁻¹,← mul_assoc k⁻¹,inv_mul_cancel_left,← mul_assoc (k*g),mul_assoc k g g,gg,mul_one,mul_inv_cancel]
  have y : h'*h'=1 := by rw [← kh];rw [mul_assoc (k*h) k⁻¹,← mul_assoc k⁻¹,inv_mul_cancel_left,← mul_assoc (k*h),mul_assoc k h h,hh,mul_one,mul_inv_cancel]
  rw [← fix,fm,fm,fm,projUnique aa a' x bb.inside,mul_assoc (U'*f V),mul_assoc U',
    ← mul_assoc (f V),projUnique bb b' y a'.inside,← mul_assoc,← mul_assoc]
end
end RotationMemory

/- Silent -/
namespace RotationMemory
open Rotation Matrix Finset
open scoped MatrixOrder ComplexOrder Matrix.Norms.Operator
noncomputable section
variable {α : Type} [Fintype α] [DecidableEq α]
variable {G : Type} [Group G] [TopologicalSpace G]


open Module
theorem silentPart (n : ℕ) (hn : 3 ≤ n) (below : Fintype.card α < 2^(n/2))
    (M X : CMat α) (C : ℕ → CMat α)
    (inv : ∀ i, i < n-1 → C i*C i=1)
    (stable : ∀ i, C i*M=M*C i) (keep : X*M=M*X)
    (anti : ∀ i, i < n-1 → ∀ j, j < n-1 → i ≠ j → C i*C j*M= -(C j*C i*M))
    (comm : ∀ i, i < n-2 → X*C i=C i*X) (flip : X*C (n-2)= -(C (n-2)*X)) :
    X*M=0 := by
  let S := LinearMap.range (Matrix.toLin' M)
  have st (Y : CMat α) (h : Y*M=M*Y) : ∀ x ∈ S, Matrix.toLin' Y x ∈ S := by
    rintro _ ⟨v,rfl⟩
    refine ⟨Matrix.toLin' Y v,?_⟩
    simp only [Matrix.toLin'_apply,Matrix.mulVec_mulVec,h]
  let B := fun i => (Matrix.toLin' (C i)).restrict (st _ (stable i))
  let D := (Matrix.toLin' X).restrict (st _ keep)
  have a : Anti B (n-1) := by
    constructor
    · intro i hi v
      apply Subtype.ext
      change C i *ᵥ (C i *ᵥ v.val)=v.val
      rw [Matrix.mulVec_mulVec,inv i hi,one_mulVec]
    intro i hi j hj ne v
    apply Subtype.ext
    change C i *ᵥ (C j *ᵥ v.val)= -(C j *ᵥ (C i *ᵥ v.val))
    obtain ⟨t,e⟩ := v.property
    change M *ᵥ t=v.val at e
    rw [← e]
    simp only [Matrix.mulVec_mulVec,← mul_assoc,anti i hi j hj ne,neg_mulVec]
  have z : D=0 := by
    by_contra nz
    have : Nontrivial S := by
      by_contra h
      have := not_nontrivial_iff_subsingleton.mp h
      exact nz (Subsingleton.elim _ _)
    have c (i : ℕ) (hi : i < n-2) (v : S) : D (B i v)=B i (D v) := by
      apply Subtype.ext
      change X *ᵥ (C i *ᵥ v.val)= C i *ᵥ (X *ᵥ v.val)
      rw [Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,comm i hi]
    have f (v : S) : D (B (n-2) v)= -B (n-2) (D v) := by
      apply Subtype.ext
      change X *ᵥ (C (n-2) *ᵥ v.val)= -(C (n-2) *ᵥ (X *ᵥ v.val))
      rw [Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,flip,neg_mulVec]
    exact (not_le.mpr below) ((spinCost n hn B a D nz c f).trans (by simpa using S.finrank_le))
  apply Matrix.toLin'.injective
  apply LinearMap.ext
  intro v
  funext i
  let w : S := ⟨M *ᵥ v,⟨v,rfl⟩⟩
  have t := congrArg (fun y : S => y.val i) (DFunLike.congr_fun z w)
  rw [map_zero]
  change ((X*M) *ᵥ v) i=0
  rw [← Matrix.mulVec_mulVec]
  exact t
end
end RotationMemory
namespace RotationMemory
open Rotation Matrix Finset
open scoped MatrixOrder ComplexOrder Matrix.Norms.Operator
noncomputable section
variable {α : Type} [Fintype α] [DecidableEq α]
variable {G : Type} [Group G] [TopologicalSpace G]
variable (A : ActionCut G α)

variable {H : Type} [Group H] {n : ℕ}

/-- A reference pair of overlapping half turns, and a fan based away
from each queried axis with the distinguished turn ordered last. -/
structure Fan (e : H →* G) (χ : Fin n → H →* ℝ) where
  p : G
  q : G
  pp : p*p=1
  qq : q*q=1
  commute : Commute p q
  edge : Fin n → ℕ → H
  sq : ∀ i j, e (edge i j)*e (edge i j)=1
  joint : ∀ i j, j < n-1 → ∀ k, k < n-1 → j ≠ k →
    ∃ t : G, t*p*t⁻¹=e (edge i j) ∧ t*q*t⁻¹=e (edge i k)
  avoid : ∀ i j, j < n-2 → χ i (edge i j)=1
  hit : ∀ i, χ i (edge i (n-2))= -1

variable [ContinuousMul G] [PreconnectedSpace G]
theorem makeSym (g : G) (gg : g*g=1) : ∃ U, Symmetry A g U := by
  obtain ⟨U,u,m,a,b⟩ := flipAction A g gg
  exact ⟨U,u,m,a,b⟩

theorem fanSilence (hn : 3 ≤ n) (below : Fintype.card α < 2^(n/2))
    {e : H →* G} {χ : Fin n → H →* ℝ} (f : Fan e χ)
    {U V : CMat α} (a : Symmetry A f.p U) (b : Symmetry A f.q V)
    (i : Fin n) (D : CMat α) (d : A.R.P D=D) (eig : ∀ k, A.F (e k) D=χ i k • D) :
    (1-U*V*U*V)*(D*A.Q)=0 ∧ (D*A.Q)*(1-U*V*U*V)=0 := by
  let Z := U*V*U*V
  let M := 1-Z
  have z : Implements A 1 Z := projSwap a b f.pp f.qq f.commute
  choose C s using fun j => makeSym A _ (f.sq i j)
  have st (j) : C j*M=M*C j := by
    unfold M
    rw [mul_sub,sub_mul,one_mul,mul_one,z.central (s j).inside]
  have val : sliceMap A 1 D=D*A.Q := by rw [sliceVal,← A.eq,d]
  have keep : D*A.Q*M=M*(D*A.Q) := by
    have r := z 1 D
    rw [one_mul,val] at r
    unfold M
    rw [mul_sub,sub_mul,one_mul,mul_one,r]
  suffices t : D*A.Q*M=0 from ⟨keep.symm.trans t,t⟩
  have anti (j) (hj : j<n-1) (k) (hk : k<n-1) (ne : j≠k) :
      C j*C k*M= -(C k*C j*M) := by
    have pair (u v) (hu : u<n-1) (hv : v<n-1) (h : u≠v) : C u*C v*Z=C v*C u := by
      obtain ⟨t,l,r⟩ := f.joint i v hv u hu h.symm
      obtain ⟨W,w,m,x,y⟩ := unitaryAction A t
      have eq : Z=C v*C u*C v*C u := projSame a b (s v) (s u) f.pp f.qq f.commute l r w m x y
      rw [eq,← mul_assoc,← mul_assoc,← mul_assoc,mul_assoc (C u) (C v) (C v),
        (s v).sq,mul_one,(s u).sq,one_mul]
    unfold M
    rw [mul_sub,mul_sub,mul_one,mul_one,pair j k hj hk ne,pair k j hk hj ne.symm,neg_sub]
  have scale (j) : C j*(D*A.Q)=χ i (f.edge i j) • (D*A.Q)*C j := by
    have h := (s j).act 1 D
    rw [val,mul_one,sliceVal,eig,smul_mul_assoc] at h
    exact h
  apply silentPart n hn below M _ C (fun j _ => (s j).sq) st keep anti
  · intro j hj
    rw [scale,f.avoid i j hj,one_smul]
  rw [scale,f.hit,neg_one_smul,neg_mul,neg_neg]
end
end RotationMemory

/- Geometry -/
namespace RotationMemory
open Rotation Matrix Finset
open scoped MatrixOrder ComplexOrder Matrix.Norms.Operator
noncomputable section
variable {G H : Type} [Group G] [Group H] {n : ℕ}
variable (e : H →* G) (χ : Fin n → H →* ℝ)

structure PairGeometry where
  pair : Fin n × Fin n → H
  sign : ∀ i h, χ i (pair h)=pairSign {i} h
  sq : ∀ h, e (pair h)*e (pair h)=1
  commute : ∀ x y, Commute (e (pair x)) (e (pair y))
  transport : ∀ a b c : Fin n, a≠b → a≠c → b≠c →
    ∀ x y z : Fin n, x≠y → x≠z → y≠z →
      ∃ t : G, t*e (pair (a,b))*t⁻¹=e (pair (x,y)) ∧ t*e (pair (a,c))*t⁻¹=e (pair (x,z))

variable {e χ}
def makeFan (d : PairGeometry e χ) (hn : 3 ≤ n) : Fan e χ :=
  let a : Fin n := ⟨0,by omega⟩
  let b : Fin n := ⟨1,by omega⟩
  let c : Fin n := ⟨2,by omega⟩
  let last : Fin n := ⟨n-1,by omega⟩
  let v (j : ℕ) : Fin n := if h : j<n-1 then ⟨j+1,by omega⟩ else b
  let σ (i : Fin n) := Equiv.swap last i
  { p := e (d.pair (a,b))
    q := e (d.pair (a,c))
    pp := d.sq _
    qq := d.sq _
    commute := d.commute _ _
    edge := fun i j => d.pair (σ i a,σ i (v j))
    sq := fun _ _ => d.sq _
    joint := by
      intro i j hj k hk ne
      apply d.transport a b c (by simp [a,b]) (by simp [a,c]) (by simp [b,c])
      · apply (σ i).injective.ne
        simp [v,hj,a]
      · apply (σ i).injective.ne
        simp [v,hk,a]
      · apply (σ i).injective.ne
        simp [v,hj,hk,ne]
    avoid := by
      intro i j hj
      have r : σ i last=i := Equiv.swap_apply_left _ _
      have t : σ i a≠i := fun eq => (show a≠last by simp [a,last];omega)
        ((σ i).injective (eq.trans r.symm))
      have u : σ i (v j)≠i := fun eq => (show v j≠last by
        simp [v,show j<n-1 by omega,last];omega) ((σ i).injective (eq.trans r.symm))
      simp [d.sign,pairSign,t,u]
    hit := by
      intro i
      have r : σ i last=i := Equiv.swap_apply_left _ _
      have t : σ i a≠i := fun eq => (show a≠last by simp [a,last];omega)
        ((σ i).injective (eq.trans r.symm))
      have u : v (n-2)=last := by simp [v,show n-2<n-1 by omega,last];omega
      simp [d.sign,pairSign,t,u,r] }
end
end RotationMemory

/- SplitLive -/
namespace RotationMemory
open Rotation Matrix Finset
open scoped MatrixOrder ComplexOrder Matrix.Norms.Operator
noncomputable section
variable {α : Type} [Fintype α] [DecidableEq α]
variable {G : Type} [Group G] [TopologicalSpace G]
variable (A : ActionCut G α)

variable {H : Type} [Group H] {n : ℕ} {e : H →* G} {χ : Fin n → H →* ℝ}
variable {A}

theorem qCentral {W : CMat α} (w : Inside A W) : W*A.Q=A.Q*W := by
  exact w _ (fun g X => (sliceR A g X).trans (sliceL A g X).symm)

theorem symmetryConj {g : G} {U : CMat α} (u : Symmetry A g U)
    (D : CMat α) (d : A.R.P D=D) :
    A.F g D*A.Q=U*(D*A.Q)*star U := by
  have h := u.act 1 D
  rw [mul_one,sliceVal,sliceVal,← A.eq,d] at h
  rw [h,u.adj,mul_assoc,u.sq,mul_one]

structure SplitLive (A : ActionCut G α) (e : H →* G) (χ : Fin n → H →* ℝ)
    (f : Fan e χ) (P : CMat α) : Prop where
  adj : star P=P
  sq : P*P=P
  sub : A.Q*P=P
  central : ∀ W, Inside A W → W*P=P*W
  silent : ∀ i D, A.R.P D=D → (∀ k, A.F (e k) D=χ i k • D) →
    (A.Q-P)*D=0 ∧ D*(A.Q-P)=0
  live : ∀ x y U V, Symmetry A x U → Symmetry A y V →
    (∃ t : G, t*f.p*t⁻¹=x ∧ t*f.q*t⁻¹=y) → P*U*V=P*V*U

variable [ContinuousMul G] [PreconnectedSpace G]
set_option maxHeartbeats 950000 in
theorem splitLive (A : ActionCut G α) (hn : 3 ≤ n) (below : Fintype.card α < 2^(n/2))
    (f : Fan e χ) : ∃ P, SplitLive A e χ f P := by
  obtain ⟨U,a⟩ := makeSym A f.p f.pp
  obtain ⟨V,b⟩ := makeSym A f.q f.qq
  let Z := U*V*U*V
  have z : Implements A 1 Z := projSwap a b f.pp f.qq f.commute
  have iz : Inside A Z := ((a.inside.times b.inside).times a.inside).times b.inside
  have adj : star Z=Z := by
    unfold Z
    rw [star_mul,star_mul,star_mul,a.adj,b.adj,← mul_assoc,← mul_assoc,projReverse a b f.pp f.qq f.commute]
  have zz : Z*Z=1 := by
    have t : Z=V*U*V*U := projReverse a b f.pp f.qq f.commute
    calc
      Z*Z = U*V*U*V*(V*U*V*U) := congrArg (Z*·) t
      _ = 1 := by
        rw [← mul_assoc,← mul_assoc,← mul_assoc,mul_assoc (U*V*U) V V,b.sq,mul_one,
          mul_assoc (U*V) U U,a.sq,mul_one,mul_assoc U V V,b.sq,mul_one,a.sq]
  let P := (1/2:ℂ) • (A.Q + Z*A.Q)
  have qz := qCentral iz
  have sub : A.Q*P=P := by
    unfold P
    rw [mul_smul_comm,mul_add,A.cut.sq,← mul_assoc,← qz,mul_assoc,A.cut.sq]
  have zp : Z*P=P := by
    unfold P
    rw [mul_smul_comm,mul_add,← mul_assoc Z Z,zz,one_mul,add_comm]
  have central (W) (w : Inside A W) : W*P=P*W := by
    unfold P
    rw [mul_smul_comm,smul_mul_assoc,mul_add,add_mul,qCentral w,← mul_assoc,z.central w,
      mul_assoc,qCentral w,← mul_assoc Z]
  refine ⟨P,?_,?_,sub,central,?_,?_⟩
  · unfold P
    rw [star_smul,star_add,star_mul,adj,A.cut.self,qz]
    norm_num
  · calc
      P*P = (1/2:ℂ) • ((A.Q + Z*A.Q)*P) := smul_mul_assoc _ _ _
      _ = P := by rw [add_mul,mul_assoc,sub,zp,← two_smul ℂ P,smul_smul];norm_num
  · intro i D d eig
    obtain ⟨l,r⟩ := fanSilence A hn below f a b i D d eig
    change (1-Z)*(D*A.Q)=0 at l
    change D*A.Q*(1-Z)=0 at r
    rw [sub_mul,one_mul,sub_eq_zero] at l
    rw [mul_sub,mul_one,sub_eq_zero] at r
    constructor
    · unfold P
      rw [sub_mul,smul_mul_assoc,add_mul,mul_assoc,A.cut.comm D d,← l,← two_smul ℂ,smul_smul]
      norm_num
    unfold P
    rw [mul_sub,mul_smul_comm,mul_add,qz,← mul_assoc D _ Z,← r,← two_smul ℂ,smul_smul]
    norm_num
  · rintro x y S T s t ⟨k,hx,hy⟩
    obtain ⟨W,w,m,l,r⟩ := unitaryAction A k
    have st : Z=S*T*S*T := projSame a b s t f.pp f.qq f.commute hx hy w m l r
    calc
      P*S*T = P*(S*T*S*T)*(T*S) := by
        rw [mul_assoc P (S*T*S*T),mul_assoc (S*T*S) T,← mul_assoc T T,t.sq,one_mul,
          mul_assoc (S*T) S,s.sq,mul_one,mul_assoc]
      _ = P*T*S := by rw [← st,← central Z iz,zp,mul_assoc]
end
end RotationMemory

/- Cube -/
namespace RotationMemory
open Rotation Matrix Finset
open scoped MatrixOrder ComplexOrder Matrix.Norms.Operator
noncomputable section
variable {α : Type} [Fintype α] [DecidableEq α]

variable {n : ℕ}
def bit (i : Fin n) (S : Lab n) : ℝ := if i ∈ S then -1 else 1

structure Cube (P : CMat α) (C : Fin n → CMat α) : Prop where
  adj : star P=P
  sq : P*P=P
  self : ∀ i, star (C i)=C i
  sub : ∀ i, P*C i=C i
  inv : ∀ i, C i*C i=P
  comm : ∀ i j, C i*C j=C j*C i

variable {C : Fin n → CMat α} {P : CMat α}
set_option maxHeartbeats 900000 in
theorem Cube.stage (a : Cube P C) (L : Lab n) :
    ∃ Y : Lab n → CMat α, (∑ S, Y S)=P ∧ (∀ S, star (Y S)=Y S) ∧
      (∀ S, P*Y S=Y S) ∧ (∀ S j, C j*Y S=Y S*C j) ∧
      ∀ S j, j ∈ L → C j*Y S=bit j S • Y S := by
  classical
  have right (i) : C i*P=C i := by simpa only [star_mul,a.adj,a.self] using congrArg star (a.sub i)
  induction L using Finset.induction_on with
  | empty =>
    refine ⟨fun S => if S=∅ then P else 0,by simp,?_,?_,?_,by simp⟩
    · intro S; dsimp only; split <;> simp [a.adj]
    · intro S; dsimp only; split <;> simp [a.sq]
    intro S j; dsimp only; split <;> simp [right,a.sub]
  | @insert i L hi ih =>
    obtain ⟨Y,t,h,p,c,w⟩ := ih
    let Z (S : Lab n) := Y S+Y (switch i S)
    have z (S) : P*Z S=Z S := by simp [Z,mul_add,p]
    have k (S j) : C j*Z S=Z S*C j := by simp [Z,mul_add,add_mul,c]
    let W (S : Lab n) := (1/2:ℝ) • (Z S+bit i S • (C i*Z S))
    refine ⟨W,?_,?_,?_,?_,?_⟩
    · have e : Function.Involutive (switch i) := (wedge n).rev i
      have s : ∑ S, Y (switch i S)=P := (Equiv.sum_comp (Function.Involutive.toPerm _ e) Y).trans t
      have b (S) : bit i (switch i S)= -bit i S := by
        by_cases t : i ∈ S <;> simp [bit,switchMem,t]
      let V (S : Lab n) := bit i S • (C i*Z S)
      have neg (S) : V ((Function.Involutive.toPerm _ e) S)= -V S := by
        change V (switch i S)=_
        simp [V,b,Z,e S,add_comm]
      have eq := Equiv.sum_comp (Function.Involutive.toPerm _ e) V
      simp only [neg,sum_neg_distrib] at eq
      have zero : ∑ S, V S=0 := by
        apply (smul_eq_zero.mp (show (2:ℝ) • (∑ S, V S)=0 by
          rw [two_smul]; exact neg_eq_iff_add_eq_zero.mp eq)).resolve_left
        norm_num
      change ∑ S, (1/2:ℝ) • (Z S+V S)=P
      rw [← Finset.smul_sum,sum_add_distrib,zero,add_zero]
      unfold Z
      rw [sum_add_distrib,t,s,← two_smul ℝ,smul_smul]
      norm_num
    · intro S
      have q : star (Z S)=Z S := by simp [Z,h]
      simp only [W,star_smul,star_trivial,star_add,star_mul,q,a.self,k]
    · intro S
      unfold W
      rw [mul_smul_comm,mul_add,z,mul_smul_comm,← mul_assoc,a.sub]
    · intro S j
      unfold W
      rw [mul_smul_comm,smul_mul_assoc,mul_add,add_mul,k,mul_smul_comm,smul_mul_assoc,
        ← mul_assoc,a.comm j i,mul_assoc,k,mul_assoc]
    intro S j hj
    rcases mem_insert.mp hj with rfl|hj
    · unfold W
      rw [mul_smul_comm,mul_add,mul_smul_comm,← mul_assoc,a.inv,z]
      by_cases b : j ∈ S <;> simp [bit,b,smul_add] <;> abel
    have ne : j≠i := by rintro rfl; contradiction
    have b : bit j (switch i S)=bit j S := by simp [bit,switchMem,ne]
    have m : C j*Z S=bit j S • Z S := by simp [Z,mul_add,w _ _ hj,b,smul_add]
    unfold W
    rw [mul_smul_comm,mul_add,m,mul_smul_comm,← mul_assoc,a.comm j i,mul_assoc,m,mul_smul_comm,
      smul_comm (bit i S) (bit j S),← smul_add,smul_comm]
end
end RotationMemory

/- JointSigns -/
namespace RotationMemory
open Rotation Matrix Finset
open scoped MatrixOrder ComplexOrder Matrix.Norms.Operator
noncomputable section
variable {α : Type} [Fintype α] [DecidableEq α]

variable {n : ℕ} {C : Fin n → CMat α} {P : CMat α}
theorem bitInj (S T : Lab n) (eq : ∀ i, bit i S=bit i T) : S=T := by
  ext i
  have h := eq i
  by_cases s : i ∈ S <;> by_cases t : i ∈ T <;> norm_num [bit,s,t] at *

theorem Cube.joint (a : Cube P C) :
    ∃ Y : Lab n → CMat α, Resolution P Y ∧ (∀ S, P*Y S=Y S) ∧
      (∀ S T, S≠T → Y S*Y T=0) ∧ (∀ S i, C i*Y S=bit i S • Y S) ∧
      ∀ S i, Y S*C i=bit i S • Y S := by
  obtain ⟨Y,t,h,p,c,w⟩ := a.stage univ
  have l (S i) := w S i (mem_univ i)
  have r (S i) := (c S i).symm.trans (l S i)
  have ort (S T : Lab n) (ne : S≠T) : Y S*Y T=0 := by
    by_contra nz
    apply ne
    apply bitInj
    intro i
    apply smul_left_injective ℝ nz
    dsimp only
    rw [← smul_mul_assoc,← r,mul_assoc,l,mul_smul_comm]
  refine ⟨Y,⟨t,h,?_⟩,p,ort,l,r⟩
  intro S
  have u := p S
  rw [← t,Finset.sum_mul,sum_eq_single S] at u
  · exact u
  · exact fun T _ ne => ort T S ne
  · simp

theorem pairBit (S : Lab n) (x y : Fin n) : pairSign S (x,y)=bit x S*bit y S := rfl
theorem bitOpp (S : Lab n) (i : Fin n) : bit i Sᶜ= -bit i S := by
  by_cases h : i ∈ S <;> simp [bit,h]

theorem samePairs (o : Fin n) (S T : Lab n) (eq : ∀ h, pairSign S h=pairSign T h) :
    S=T ∨ S=Tᶜ := by
  have a (j : Fin n) := eq (o,j)
  by_cases h : bit o S=bit o T
  · left
    apply bitInj
    intro j
    have b := a j
    rw [pairBit,pairBit,h] at b
    exact mul_left_cancel₀ (by unfold bit;split <;> norm_num) b
  right
  have k : bit o S= -bit o T := by unfold bit at h ⊢; split_ifs at h ⊢ <;> norm_num at *
  apply bitInj
  intro j
  have b := a j
  rw [pairBit,pairBit,k,neg_mul,neg_eq_iff_eq_neg,← mul_neg] at b
  rw [bitOpp]
  exact mul_left_cancel₀ (by unfold bit;split <;> norm_num) b
end
end RotationMemory
namespace RotationMemory
open Rotation Matrix Finset
open scoped MatrixOrder ComplexOrder Matrix.Norms.Operator
noncomputable section
variable {α : Type} [Fintype α] [DecidableEq α]

variable {n : ℕ}
theorem permOfSize (S T : Lab n) (size : S.card=T.card) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i, σ i ∈ T ↔ i ∈ S := by
  classical
  let a : Set (Fin n) := S
  let b : Set (Fin n) := T
  have h : Fintype.card a=Fintype.card b := by simpa [a,b] using size
  let f := Fintype.equivOfCardEq h
  have h' : Fintype.card ↥(aᶜ : Set (Fin n))=Fintype.card ↥(bᶜ : Set (Fin n)) := by
    rw [Fintype.card_compl_set,Fintype.card_compl_set,h]
  let g := Fintype.equivOfCardEq h'
  refine ⟨(Equiv.Set.sumCompl a).symm.trans ((Equiv.sumCongr f g).trans
    (Equiv.Set.sumCompl b)),?_⟩
  intro i
  change _ ∈ b ↔ i ∈ a
  by_cases e : i ∈ a
  · simp only [Equiv.trans_apply,Equiv.Set.sumCompl_symm_apply_of_mem e]
    exact iff_of_true (f ⟨i,e⟩).property e
  simp only [Equiv.trans_apply,Equiv.Set.sumCompl_symm_apply_of_notMem e]
  exact iff_of_false (g ⟨i,e⟩).property e

def Transports (P : CMat α) (C : Fin n → CMat α) : Prop :=
  ∀ σ : Equiv.Perm (Fin n), ∃ W : CMat α, star W*W=1 ∧ W*P=P*W ∧
    ∀ i j, W*(C i*C j)=(C (σ i)*C (σ j))*W

structure JointSpace (P : CMat α) (C : Fin n → CMat α) (Y : Lab n → CMat α) extends
    Resolution P Y where
  sub : ∀ S, P*Y S=Y S
  orth : ∀ S T, S ≠ T → Y S*Y T=0
  col : ∀ S i, C i*Y S=bit i S • Y S
  row : ∀ S i, Y S*C i=bit i S • Y S

variable {C : Fin n → CMat α} {P : CMat α} {Y : Lab n → CMat α}
theorem JointSpace.orbit (a : JointSpace P C Y) (move : Transports P C)
    (o : Fin n) (S T : Lab n) (s : Y S≠0) (sz : S.card=T.card) :
    Y T≠0 ∨ Y Tᶜ≠0 := by
  obtain ⟨σ,p⟩ := permOfSize S T sz
  obtain ⟨W,u,w,r⟩ := move σ
  have nz : W*Y S≠0 := by
    intro z
    apply s
    rw [← one_mul (Y S),← u,mul_assoc,z,mul_zero]
  have ex : ∃ R, Y R*(W*Y S)≠0 := by
    by_contra! h
    apply nz
    calc
      _ = P*(W*Y S) := by rw [← mul_assoc,← w,mul_assoc,a.sub]
      _ = 0 := by rw [← a.total,Finset.sum_mul];exact sum_eq_zero fun i _ => h i
  obtain ⟨R,q⟩ := ex
  have b (i j) : pairSign R (σ i,σ j)=pairSign S (i,j) := by
    apply smul_left_injective ℝ q
    dsimp only
    have k := congrArg (fun Z => Y R*(Z*Y S)) (r i j)
    change Y R*(W*(C i*C j)*Y S)=Y R*(C (σ i)*C (σ j)*W*Y S) at k
    rw [mul_assoc W,mul_assoc (C i),a.col,mul_smul_comm,a.col,smul_smul,mul_comm (bit j S),
      mul_smul_comm,mul_smul_comm,mul_assoc _ W,← mul_assoc (Y R) (C (σ i)*C (σ j)),← mul_assoc (Y R) (C (σ i)),
      a.row,smul_mul_assoc,a.row,smul_smul,smul_mul_assoc] at k
    exact k.symm
  have eq (h) : pairSign R h=pairSign T h := by
    obtain ⟨i,j⟩ := h
    obtain ⟨i,rfl⟩ := σ.surjective i
    obtain ⟨j,rfl⟩ := σ.surjective j
    rw [b]
    simp [pairSign,p]
  have nzr : Y R≠0 := fun z => q (by rw [z,zero_mul])
  rcases samePairs o R T eq with rfl'|rfl' <;> rw [rfl'] at nzr
  · exact Or.inl nzr
  · exact Or.inr nzr
end
end RotationMemory

/- OrbitCount -/
namespace RotationMemory
open Rotation Matrix Finset
open scoped MatrixOrder ComplexOrder Matrix.Norms.Operator
noncomputable section
variable {α : Type} [Fintype α] [DecidableEq α]

variable {n : ℕ} {C : Fin n → CMat α} {P : CMat α} {Y : Lab n → CMat α}
theorem sizeComp (S : Lab n) : Sᶜ.card=n-S.card := by
  rw [compl_eq_univ_sdiff,card_sdiff_of_subset (subset_univ S),card_univ,Fintype.card_fin]

theorem JointSpace.orbitBound (a : JointSpace P C Y) (move : Transports P C)
    (o : Fin n) (S : Lab n) (s : Y S≠0) :
    n.choose S.card ≤ 2*Fintype.card α ∧
    (2*S.card≠n → n.choose S.card ≤ Fintype.card α) := by
  classical
  let Z := univ.filter (fun T => Y T≠0)
  have b : Z.card ≤ Fintype.card α := by
    rw [← Fintype.card_coe]
    exact projectionCount (fun t : ↥Z => Y t.val) (fun t => a.sq _)
      (fun t u ne => a.orth _ _ (fun e => ne (Subtype.ext e)))
      (fun t => (mem_filter.mp t.property).2)
  let L (m : ℕ) := powersetCard m (univ : Lab n)
  have card (m) : (L m).card=n.choose m := by simp [L,card_powersetCard]
  let F := Z ∪ Z.image (fun t => tᶜ)
  have limit : F.card ≤ 2*Fintype.card α :=
    (card_union_le _ _).trans (by rw [two_mul];exact Nat.add_le_add b (card_image_le.trans b))
  have inc : L S.card ⊆ F := by
    intro T ht
    have eq := (mem_powersetCard.mp ht).2
    rcases a.orbit move o S T s eq.symm with u|u
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,u⟩)
    exact mem_union_right _ (mem_image.mpr ⟨Tᶜ,mem_filter.mpr ⟨mem_univ _,u⟩,compl_compl _⟩)
  constructor
  · rw [← card]
    exact (card_le_card inc).trans limit
  intro diff
  have inc' : L (n-S.card) ⊆ F := by
    intro T ht
    have e := (mem_powersetCard.mp ht).2
    have u := inc (show Tᶜ ∈ L S.card from mem_powersetCard.mpr ⟨subset_univ _,by
      rw [sizeComp,e,Nat.sub_sub_self (by simpa using card_le_univ S)]⟩)
    rcases mem_union.mp u with v|v
    · exact mem_union_right _ (mem_image.mpr ⟨Tᶜ,v,compl_compl _⟩)
    obtain ⟨R,r,t⟩ := mem_image.mp v
    have eq : R=T := compl_injective t
    exact mem_union_left _ (eq ▸ r)
  have dis : Disjoint (L S.card) (L (n-S.card)) := by
    apply disjoint_left.mpr
    intro T h k
    have x := (mem_powersetCard.mp h).2
    have y := (mem_powersetCard.mp k).2
    have u : S.card ≤ n := by simpa using card_le_univ S
    omega
  have z := (card_le_card (union_subset inc inc')).trans limit
  rw [card_union_of_disjoint dis,card,card,Nat.choose_symm (by simpa using card_le_univ S)] at z
  omega

theorem JointSpace.noMiddle (a : JointSpace P C Y) (move : Transports P C)
    (o : Fin n) (hn : 3 ≤ n) (four : n≠4) (below : Fintype.card α < 2^(n/2))
    (S : Lab n) (eq : 2*S.card=n) : Y S=0 := by
  by_contra h
  have b := (a.orbitBound move o S h).1
  have m := middleCost S.card (by omega)
  rw [eq,show S.card=n/2 by omega] at m
  rw [show S.card=n/2 by omega] at b
  omega
end
end RotationMemory

/- FoldSigns -/
namespace RotationMemory
open Rotation Matrix Finset
open scoped MatrixOrder ComplexOrder Matrix.Norms.Operator
noncomputable section
variable {α : Type} [Fintype α] [DecidableEq α]

variable {n : ℕ} {C : Fin n → CMat α} {P : CMat α} {Y : Lab n → CMat α}

def shortPart (Y : Lab n → CMat α) (S : Lab n) :=
  if 2*S.card<n then Y S+Y Sᶜ else 0

theorem flipLab (o : Fin n) (S : Lab n) : S≠Sᶜ := by
  intro e
  have k := mem_compl (a:=o) (s:=S)
  rw [← e] at k
  tauto

theorem JointSpace.combine (a : JointSpace P C Y) (o : Fin n)
    (mid : ∀ S : Lab n, 2*S.card=n → Y S=0) :
    Resolution P (shortPart Y) ∧
      (∀ S, P*shortPart Y S=shortPart Y S) ∧
      (∀ S T, S≠T → shortPart Y S*shortPart Y T=0) ∧
      (∀ S, shortPart Y S≠0 ↔ 2*S.card<n ∧ (Y S≠0 ∨ Y Sᶜ≠0)) := by
  have t : ∑ S, shortPart Y S=P := by
    let f (S : Lab n) := if 2*S.card<n then Y S else 0
    let g (S : Lab n) := if n<2*S.card then Y S else 0
    have h (S) : shortPart Y S=f S+g Sᶜ := by
      have q : S.card ≤ n := by simpa using card_le_univ S
      unfold shortPart f g
      rw [sizeComp];split_ifs <;> first | omega | simp
    have k (S) : f S+g S=Y S := by
      unfold f g
      split_ifs <;> first | omega | simp
      exact (mid S (by omega)).symm
    let e : Equiv.Perm (Lab n) := ⟨fun S => Sᶜ,fun S => Sᶜ,compl_compl,compl_compl⟩
    have b : ∑ S, g Sᶜ=∑ S, g S := Equiv.sum_comp e g
    simp only [h,sum_add_distrib,b]
    rw [← sum_add_distrib];simp only [k,a.total]
  have sq (S) : shortPart Y S*shortPart Y S=shortPart Y S := by
    unfold shortPart
    split
    · rw [add_mul,mul_add,mul_add,a.sq,a.sq,a.orth _ _ (flipLab o S),
        a.orth _ _ (flipLab o S).symm,add_zero,zero_add]
    · simp
  refine ⟨⟨t,?_,sq⟩,?_,?_,?_⟩
  · intro S;unfold shortPart;split <;> simp [a.adj]
  · intro S;unfold shortPart;split <;> simp [mul_add,a.sub]
  · intro S T ne
    unfold shortPart
    split_ifs with s r
    · have k : S≠Tᶜ := fun e => by have v := sizeComp T;rw [← e] at v;omega
      have u : Sᶜ≠T := fun e => by have v := sizeComp S;rw [e] at v;omega
      rw [add_mul,mul_add,mul_add,a.orth _ _ ne,a.orth _ _ k,a.orth _ _ u,
        a.orth _ _ (fun h => ne (compl_injective h)),add_zero,add_zero]
    all_goals simp
  intro S
  unfold shortPart
  split
  · rename_i h
    rw [and_iff_right h]
    constructor
    · intro ne;by_contra! e;rw [e.1,e.2,zero_add] at ne;contradiction
    rintro (k|k) eq
    · have w := congrArg (fun Z => Y S*Z) eq
      change Y S*(Y S+Y Sᶜ)=Y S*0 at w
      rw [mul_add,a.sq,a.orth _ _ (flipLab o S),add_zero,mul_zero] at w
      contradiction
    have w := congrArg (fun Z => Y Sᶜ*Z) eq
    change Y Sᶜ*(Y S+Y Sᶜ)=Y Sᶜ*0 at w
    rw [mul_add,a.sq,a.orth _ _ (flipLab o S).symm,zero_add,mul_zero] at w
    contradiction
  · rename_i h;simp [h]

theorem JointSpace.pairRow (a : JointSpace P C Y) (S : Lab n) (i j : Fin n) :
    shortPart Y S*(C i*C j)=pairSign S (i,j) • shortPart Y S := by
  have k (T : Lab n) : Y T*(C i*C j)=pairSign T (i,j) • Y T := by
    rw [← mul_assoc,a.row,smul_mul_assoc,a.row,smul_smul,pairBit]
  unfold shortPart
  split
  · rw [add_mul,k,k,pairBit,pairBit,bitOpp,bitOpp,neg_mul_neg,smul_add]
  simp
end
end RotationMemory
namespace RotationMemory
open Rotation Matrix Finset
open scoped MatrixOrder ComplexOrder Matrix.Norms.Operator
noncomputable section
variable {α : Type} [Fintype α] [DecidableEq α]
variable {G : Type} [Group G] [TopologicalSpace G]
variable (A : ActionCut G α)

variable {n : ℕ} {H : Type} [Group H] {e : H →* G} {χ : Fin n → H →* ℝ}
variable {A : ActionCut G α} {P : CMat α} {f : Fan e χ}

def enlarge (Z : Lab n → CMat α) (s : Lab n) (R : CMat α) (S : Lab n) :=
  Z S + if S=s then R else 0

theorem addSilent (l : SplitLive A e χ f P) (Z : Lab n → CMat α)
    (d : Resolution P Z) (p : ∀ S, P*Z S=Z S) (ort : ∀ S T, S≠T → Z S*Z T=0)
    (s : Lab n) :
    let X := enlarge Z s (A.Q-P)
    Resolution A.Q X ∧ (∀ S T, S≠T → X S*X T=0) ∧
      ∀ S, X S≠0 ↔ Z S≠0 ∨ (S=s ∧ A.Q-P≠0) := by
  let R := A.Q-P
  have rp : P*A.Q=P := by simpa only [star_mul,l.adj,A.cut.self] using congrArg star l.sub
  have r : star R=R := by rw [show R=A.Q-P from rfl,star_sub,A.cut.self,l.adj]
  have sq : R*R=R := by unfold R;rw [sub_mul,mul_sub,mul_sub,A.cut.sq,l.sub,rp,l.sq,sub_self,sub_zero]
  have z (S) : R*Z S=0 := by
    have q : A.Q*Z S=Z S := by rw [← p S,← mul_assoc,l.sub]
    unfold R;rw [sub_mul,q,p,sub_self]
  have u (S) : Z S*R=0 := by simpa only [star_mul,r,d.adj,star_zero] using congrArg star (z S)
  change Resolution A.Q (enlarge Z s R) ∧ _ ∧ _
  refine ⟨⟨?_,?_,?_⟩,?_,?_⟩
  · simp [enlarge,sum_add_distrib,d.total,R]
  · intro S;unfold enlarge;split <;> simp [d.adj,r]
  · intro S;unfold enlarge;split <;> simp [add_mul,mul_add,d.sq,z,u,sq]
  · intro S T ne
    change enlarge Z s R S*enlarge Z s R T=0
    unfold enlarge
    split_ifs <;> first | solve | simp [add_mul,mul_add,z,u,ort S T ne] | grind
  intro S
  change enlarge Z s R S≠0 ↔ Z S≠0 ∨ (S=s ∧ R≠0)
  unfold enlarge
  by_cases e : S=s
  · rw [ite_eq_left e,and_iff_right e]
    constructor
    · intro ne;by_contra! h;exact ne (by rw [h.1,h.2,zero_add])
    intro h eq
    have b : R=0 := by
      have t := congrArg (R*·) eq
      simpa only [mul_add,z,sq,zero_add,mul_zero] using t
    rw [b,add_zero] at eq
    exact h.elim (fun ne => ne eq) (fun ne => ne b)
  simp [e]
end
end RotationMemory
namespace RotationMemory
open Rotation Matrix Finset
open scoped MatrixOrder ComplexOrder Matrix.Norms.Operator
noncomputable section
variable {α : Type} [Fintype α] [DecidableEq α]
variable {G : Type} [Group G] [TopologicalSpace G]
variable (A : ActionCut G α)

variable {n : ℕ} {H : Type} [Group H] {e : H →* G} {χ : Fin n → H →* ℝ}
variable {A : ActionCut G α} {P : CMat α} {f : Fan e χ}

structure Motion (A : ActionCut G α) (x : G) (U : CMat α) : Prop where
  inside : Inside A U
  act : Implements A x U
  left : star U*U=1
  right : U*star U=1

theorem Motion.conj {x : G} {U : CMat α} (u : Motion A x U)
    (D : CMat α) (d : A.R.P D=D) :
    A.F x D*A.Q=U*(D*A.Q)*star U := by
  have h := u.act 1 D
  rw [mul_one,sliceVal,sliceVal,← A.eq,d] at h
  rw [h,mul_assoc,u.right,mul_one]

theorem frameFromShort (l : SplitLive A e χ f P) (g : PairGeometry e χ)
    (Z : Lab n → CMat α) (d : Resolution P Z) (p : ∀ S, P*Z S=Z S)
    (ort : ∀ S T, S≠T → Z S*Z T=0)
    (half : ∀ S, Z S≠0 → 2*S.card ≤ n)
    (whole : ∀ S T : Lab n, Z S≠0 → S.card=T.card → Z T≠0)
    (U : Fin n × Fin n → CMat α) (sym : ∀ h, Motion A (e (g.pair h)) (U h))
    (row : ∀ S h, Z S*U h=pairSign S h • Z S) :
    Nonempty (PairFrame A e χ) := by
  classical
  let s : Lab n := ∅
  let X := enlarge Z s (A.Q-P)
  obtain ⟨res,oo,nz⟩ := addSilent l Z d p ort s
  let L := (univ.filter fun S => X S≠0).image Finset.card
  refine ⟨⟨L,X,Z,res,oo,?_,?_,?_,?_,g.pair,g.sign,U,
    fun h => (sym h).conj,row,?_⟩⟩
  · intro S
    constructor
    · intro h;exact mem_image.mpr ⟨S,mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩
    intro h
    obtain ⟨T,t,eq⟩ := mem_image.mp h
    have k := (mem_filter.mp t).2
    apply (nz S).mpr
    rcases (nz T).mp k with v|⟨rfl',r⟩
    · exact Or.inl (whole T S v eq)
    subst T
    exact Or.inr ⟨card_eq_zero.mp eq.symm,r⟩
  · intro j hj
    obtain ⟨T,t,rfl⟩ := mem_image.mp hj
    rcases (nz T).mp (mem_filter.mp t).2 with v|⟨rfl',_⟩
    · exact half _ v
    subst T
    simp [s]
  · intro S;rw [← p S,← mul_assoc,l.sub]
  · intro i D q eig S
    change (enlarge Z s (A.Q-P) S-Z S)*D=0 ∧ D*(enlarge Z s (A.Q-P) S-Z S)=0
    rw [enlarge,add_sub_cancel_left]
    split
    · exact l.silent i D q eig
    simp
  intro S h
  simpa only [star_mul,d.adj,star_smul,star_trivial] using congrArg star (row S h)

structure Axes (A : ActionCut G α) (g : PairGeometry e χ) (P : CMat α) where
  C : Fin n → CMat α
  cube : Cube P C
  move : Transports P C
  U : Fin n × Fin n → CMat α
  sym : ∀ h, Motion A (e (g.pair h)) (U h)
  pair : ∀ i j, P*U (i,j)=C i*C j
end
end RotationMemory
namespace RotationMemory
open Rotation Matrix Finset
open scoped MatrixOrder ComplexOrder Matrix.Norms.Operator
noncomputable section
variable {α : Type} [Fintype α] [DecidableEq α]
variable {G : Type} [Group G] [TopologicalSpace G]
variable (A : ActionCut G α)

variable {n : ℕ} {H : Type} [Group H] {e : H →* G} {χ : Fin n → H →* ℝ}
variable {A : ActionCut G α} {P : CMat α} {f : Fan e χ} {g : PairGeometry e χ}

theorem frameRegular (l : SplitLive A e χ f P) (a : Axes A g P)
    (hn : 3 ≤ n) (four : n≠4) (below : Fintype.card α < 2^(n/2)) :
    Nonempty (PairFrame A e χ) := by
  obtain ⟨Y,d,p,o,c,r⟩ := a.cube.joint
  have b : JointSpace P a.C Y := ⟨d,p,o,c,r⟩
  let x : Fin n := ⟨0,by omega⟩
  obtain ⟨h,s,k,z⟩ := b.combine x (b.noMiddle a.move x hn four below)
  refine frameFromShort l g (shortPart Y) h s k (fun S nz => ((z S).mp nz).1.le)
    ?_ a.U a.sym ?_
  · intro S T ne eq
    obtain ⟨m,t⟩ := (z S).mp ne
    refine (z T).mpr ⟨eq ▸ m,?_⟩
    rcases t with u|u
    · exact b.orbit a.move x S T u eq
    have q := b.orbit a.move x Sᶜ Tᶜ u (by rw [sizeComp,sizeComp,eq])
    rw [compl_compl] at q
    exact q.symm
  rintro S ⟨i,j⟩
  have t : shortPart Y S*P=shortPart Y S := by
    simpa only [star_mul,h.adj,l.adj] using congrArg star (s S)
  calc
    _ = shortPart Y S*(P*a.U (i,j)) := by rw [← mul_assoc,t]
    _ = _ := by rw [a.pair,b.pairRow]
end
end RotationMemory
namespace RotationMemory
open Rotation Matrix Finset
open scoped MatrixOrder ComplexOrder Matrix.Norms.Operator
noncomputable section
variable {α : Type} [Fintype α] [DecidableEq α]
variable {G : Type} [Group G] [TopologicalSpace G]
variable (A : ActionCut G α)

variable {H : Type} [Group H] {e : H →* G} {χ : Fin 4 → H →* ℝ}
variable {A : ActionCut G α} {P : CMat α} {f : Fan e χ} {g : PairGeometry e χ}

theorem fourParity (S : Lab 4) (a : S.card ≠ 1) (b : S.card ≠ 3) :
    pairSign S (0,1)*pairSign S (2,3)=1 := by
  have c : S.card=∑ i : Fin 4, if i ∈ S then 1 else 0 := by simp
  rw [c] at a b
  simp only [Fin.sum_univ_succ] at a b
  by_cases h0 : (0:Fin 4) ∈ S <;> by_cases h1 : (1:Fin 4) ∈ S <;>
    by_cases h2 : (2:Fin 4) ∈ S <;> by_cases h3 : (3:Fin 4) ∈ S <;>
    norm_num [pairSign,h0,h1,h2,h3] at *

theorem fourProduct (a : Axes A g P) (below : Fintype.card α < 2^(4/2)) :
    P*a.U (0,1)*a.U (2,3)=P := by
  obtain ⟨Y,d,p,o,c,r⟩ := a.cube.joint
  have b : JointSpace P a.C Y := ⟨d,p,o,c,r⟩
  have row (S : Lab 4) (i j : Fin 4) : Y S*a.U (i,j)=pairSign S (i,j) • Y S := by
    have q : Y S*P=Y S := by simpa only [star_mul,d.adj,a.cube.adj] using congrArg star (p S)
    calc
      _ = Y S*(P*a.U (i,j)) := by rw [← mul_assoc,q]
      _ = _ := by rw [a.pair,← mul_assoc,r,smul_mul_assoc,r,smul_smul,pairBit]
  suffices v : (∑ S, Y S)*a.U (0,1)*a.U (2,3)=(∑ S, Y S) by rwa [d.total] at v
  rw [Finset.sum_mul,Finset.sum_mul]
  apply sum_congr rfl
  intro S _
  by_cases z : Y S=0
  · simp [z]
  have q := (b.orbitBound a.move 0 S z).2
  have k : S.card≠1 := by intro eq;rw [eq] at q;norm_num [Nat.choose] at q below;omega
  have m : S.card≠3 := by intro eq;rw [eq] at q;norm_num [Nat.choose] at q below;omega
  rw [row,smul_mul_assoc,row,smul_smul,fourParity S k m,one_smul]

theorem fourSilent (l : SplitLive A e χ f P) (a : Axes A g P) (below : Fintype.card α < 2^(4/2))
    (i : Fin 4) (D : CMat α) (d : A.R.P D=D) (eig : ∀ k, A.F (e k) D=χ i k • D) :
    A.Q*D=0 ∧ D*A.Q=0 := by
  let X := D*A.Q
  have scale (h) : a.U h*X=pairSign {i} h • (X*a.U h) := by
    have k := (a.sym h).act 1 D
    rw [mul_one,sliceVal,sliceVal,← A.eq,d,eig,g.sign,smul_mul_assoc,smul_mul_assoc] at k
    exact k
  have parity : pairSign {i} (2,3)*pairSign {i} (0,1)= -1 := by
    fin_cases i <;> norm_num [pairSign]
  have t : a.U (0,1)*a.U (2,3)*X= -(X*(a.U (0,1)*a.U (2,3))) := by
    rw [mul_assoc,scale,mul_smul_comm,← mul_assoc,scale,smul_mul_assoc,smul_smul,
      parity,neg_one_smul,mul_assoc]
  obtain ⟨u,v⟩ := l.silent i D d eig
  rw [sub_mul,A.cut.comm D d,sub_eq_zero] at u
  rw [mul_sub,sub_eq_zero] at v
  have px : P*X=X := by unfold X;rw [← mul_assoc,← u,mul_assoc,A.cut.sq]
  have xp : X*P=X := by unfold X;rw [mul_assoc,l.sub,← v]
  have z : X= -X := by
    calc
      X = P*(a.U (0,1)*a.U (2,3)*X) := by rw [← mul_assoc P _ X,← mul_assoc P (a.U (0,1)),fourProduct a below,px]
      _ = -(X*P*(a.U (0,1)*a.U (2,3))) := by rw [t,mul_neg,← mul_assoc,px,xp]
      _ = -X := by rw [mul_assoc,← mul_assoc P,fourProduct a below,xp]
  have k : X=0 := (smul_eq_zero.mp (show (2:ℝ) • X=0 by
    rw [two_smul];exact neg_eq_iff_add_eq_zero.mp z.symm)).resolve_left (by norm_num)
  rw [A.cut.comm D d]
  exact ⟨k,k⟩
end
end RotationMemory
namespace RotationMemory
open Rotation Matrix Finset
open scoped MatrixOrder ComplexOrder Matrix.Norms.Operator
noncomputable section
variable {α : Type} [Fintype α] [DecidableEq α]
variable {G : Type} [Group G] [TopologicalSpace G]
variable (A : ActionCut G α)

variable {n : ℕ} {H : Type} [Group H] {e : H →* G} {χ : Fin n → H →* ℝ}
variable {A : ActionCut G α} {P : CMat α} {f : Fan e χ} {g : PairGeometry e χ}

theorem frameAll (l : SplitLive A e χ f P) (a : Axes A g P)
    (hn : 3 ≤ n) (below : Fintype.card α < 2^(n/2)) :
    Nonempty (PairFrame A e χ) := by
  by_cases z : n=4
  · subst n
    have s : SplitLive A e χ f 0 := by
      refine ⟨star_zero _,zero_mul _,mul_zero _,fun _ _ => by simp,?_,fun _ _ _ _ _ _ _ => by simp⟩
      intro i D d k
      rw [sub_zero]
      exact fourSilent l a below i D d k
    exact frameFromShort s g (fun _ => 0) ⟨by simp,fun _ => by simp,fun _ => by simp⟩
      (by simp) (by simp) (by simp) (by simp) a.U a.sym (by simp)
  exact frameRegular l a hn z below
end
end RotationMemory

/- Motion -/
namespace RotationMemory
open Rotation Matrix Finset
open scoped MatrixOrder ComplexOrder Matrix.Norms.Operator
noncomputable section
variable {α : Type} [Fintype α] [DecidableEq α]
variable {G : Type} [Group G] [TopologicalSpace G]
variable (A : ActionCut G α)

variable {A} {x y : G} {U V : CMat α}

theorem Symmetry.motion (u : Symmetry A x U) : Motion A x U :=
  ⟨u.inside,u.act,by rw [u.adj,u.sq],by rw [u.adj,u.sq]⟩

theorem Motion.times (u : Motion A x U) (v : Motion A y V) : Motion A (x*y) (U*V) :=
  ⟨u.inside.times v.inside,u.act.times v.act,
    by rw [star_mul,mul_assoc,← mul_assoc (star U),u.left,one_mul,v.left],
    by rw [star_mul,mul_assoc,← mul_assoc V,v.right,one_mul,u.right]⟩

theorem Motion.back (u : Motion A x U) : Motion A x⁻¹ (star U) :=
  ⟨insideStar A u.inside,u.act.back,by rw [star_star,u.right],by rw [star_star,u.left]⟩

theorem Motion.rotate (u : Motion A x U) (v : Symmetry A y V) :
    Symmetry A (x*y*x⁻¹) (U*V*star U) := by
  have k := (u.times v.motion).times u.back
  have a : star (U*V*star U)=U*V*star U := by rw [star_mul,star_mul,star_star,v.adj,mul_assoc]
  exact ⟨k.inside,k.act,a,by simpa only [a] using k.left⟩

theorem Motion.equiv (u : Motion A x U) (v : Motion A x V)
    {R : CMat α} (r : Inside A R) : U*R*star U=V*R*star V := by
  have z := (v.back.times u).act
  rw [inv_mul_cancel] at z
  have t := z.central r
  have q : V*R*(star V*U)=U*R := by
    rw [mul_assoc V R,t,← mul_assoc,← mul_assoc,v.right,one_mul]
  rw [← q,mul_assoc (V*R),mul_assoc (star V),u.right,mul_one]

theorem Motion.squareFix (u : Motion A x U) (v : Symmetry A y V)
    (yy : y*y=1) (xy : Commute x y) : U*U*V=V*(U*U) := by
  have r := u.rotate v
  rw [xy.eq,mul_assoc,mul_inv_cancel,mul_one] at r
  let B := U*V*star U
  have b : Symmetry A y B := r
  have c := b.act.times v.act
  rw [yy] at c
  have z : U*V=B*U := by unfold B;rw [mul_assoc,u.left,mul_one]
  have eq : U*B=V*U := by
    have t := c.central u.inside
    rw [← mul_assoc U] at t
    have k := c.central v.inside
    rw [mul_assoc B,v.sq,mul_one] at k
    have comm : B*V=V*B := by
      calc
        _ = V*(B*V)*V := by rw [k]
        _ = _ := by rw [mul_assoc V (B*V),mul_assoc B,v.sq,mul_one]
    rw [comm,mul_assoc V B,← z] at t
    calc
      U*B = U*B*(V*V) := by rw [v.sq,mul_one]
      _ = V*U := by rw [← mul_assoc,t,mul_assoc V (U*V),mul_assoc U V V,v.sq,mul_one]
  rw [mul_assoc U U,z,← mul_assoc,eq,mul_assoc]
end
end RotationMemory

/- Stable -/
namespace RotationMemory
open Rotation Matrix Finset
open scoped MatrixOrder ComplexOrder Matrix.Norms.Operator
noncomputable section
variable {α : Type} [Fintype α] [DecidableEq α]
variable {G : Type} [Group G] [TopologicalSpace G]
variable (A : ActionCut G α)
variable {n : ℕ} {H : Type} [Group H] {e : H →* G} {χ : Fin n → H →* ℝ}
variable {A} {P : CMat α} {f : Fan e χ} {g : PairGeometry e χ}

def turn (g : PairGeometry e χ) (i j) := e (g.pair (i,j))

/-- Products of centralizing squares and one distinguished flip. -/
inductive StabilizerWord (p q : G) : G → Prop
  | square (y : G) (hy : Commute y p) : StabilizerWord p q (y*y)
  | other : StabilizerWord p q q
  | mul {x y : G} : StabilizerWord p q x → StabilizerWord p q y → StabilizerWord p q (x*y)

/-- Pure rotation data. The last condition is the two orientation
components of the centralizer of a coordinate half turn. -/
structure Geometry (g : PairGeometry e χ) (f : Fan e χ) : Prop where
  loop : ∀ i, turn g i i=1
  sym : ∀ i j, turn g i j=turn g j i
  chain : ∀ i j k, turn g i j*turn g j k=turn g i k
  reach : ∀ i j, i≠j → ∃ t, t*f.p*t⁻¹=turn g i j
  perm : ∀ σ : Equiv.Perm (Fin n), ∃ t, ∀ i j, t*turn g i j*t⁻¹=turn g (σ i) (σ j)
  stab : ∀ k, Commute k f.p → StabilizerWord f.p f.q k

variable [ContinuousMul G] [PreconnectedSpace G]
theorem getMotion (A : ActionCut G α) (x : G) : ∃ U, Motion A x U := by
  obtain ⟨U,u,m,l,r⟩ := unitaryAction A x
  exact ⟨U,u,m,l,r⟩

theorem stableBase (d : Geometry g f) (l : SplitLive A e χ f P)
    {B : CMat α} (b : Symmetry A f.p B)
    {x : G} {W : CMat α} (w : Motion A x W) (c : Commute x f.p) :
    P*(W*B*star W)=P*B := by
  have t := d.stab x c
  clear c
  induction t generalizing W with
  | square y hy =>
    obtain ⟨U,u⟩ := getMotion A y
    rw [w.equiv (u.times u) b.inside,u.squareFix b f.pp hy,mul_assoc B,
      (u.times u).right,mul_one]
  | other =>
    obtain ⟨V,v⟩ := makeSym A f.q f.qq
    have h := l.live _ _ _ _ b v ⟨1,by simp,by simp⟩
    rw [w.equiv v.motion b.inside,← mul_assoc P,← mul_assoc P,← h,
      mul_assoc (P*B),v.motion.right,mul_one]
  | @mul x y _ _ ix iy =>
    obtain ⟨U,u⟩ := getMotion A x
    obtain ⟨V,v⟩ := getMotion A y
    rw [w.equiv (u.times v) b.inside,star_mul]
    calc
      _ = P*U*(V*B*star V)*star U := by simp only [mul_assoc]
      _ = U*(P*(V*B*star V))*star U := by rw [← l.central _ u.inside,mul_assoc U]
      _ = P*(U*B*star U) := by rw [iy v,← mul_assoc U,l.central _ u.inside]; simp only [mul_assoc]
      _ = P*B := ix u

theorem stableChoice (d : Geometry g f) (l : SplitLive A e χ f P)
    {B : CMat α} (b : Symmetry A f.p B)
    {x y : G} {W V : CMat α} (w : Motion A x W) (v : Motion A y V)
    (h : x*f.p*x⁻¹=y*f.p*y⁻¹) :
    P*(W*B*star W)=P*(V*B*star V) := by
  have c : Commute (y⁻¹*x) f.p := by
    unfold Commute SemiconjBy
    calc
      _ = y⁻¹*(x*f.p*x⁻¹)*x := by simp only [mul_assoc,inv_mul_cancel,mul_one]
      _ = _ := by rw [h,← mul_assoc,← mul_assoc,inv_mul_cancel,one_mul,mul_assoc]
  have t := stableBase d l b (v.back.times w) c
  have e := congrArg (fun Z => V*Z*star V) t
  change V*(P*(star V*W*B*star (star V*W)))*star V=V*(P*B)*star V at e
  rw [star_mul,star_star,← mul_assoc V P, l.central V v.inside,← mul_assoc V P,
    l.central V v.inside] at e
  have cancel (Z : CMat α) : V*(star V*Z)=Z := by rw [← mul_assoc,v.right,one_mul]
  simp only [mul_assoc,cancel,v.right,mul_one] at e
  simpa only [mul_assoc] using e
end
end RotationMemory
namespace RotationMemory
open Rotation Matrix Finset
open scoped MatrixOrder ComplexOrder Matrix.Norms.Operator
noncomputable section
variable {α : Type} [Fintype α] [DecidableEq α]
variable {G : Type} [Group G] [TopologicalSpace G]
variable (A : ActionCut G α)
variable {n : ℕ} {H : Type} [Group H] {e : H →* G} {χ : Fin n → H →* ℝ}
variable {A} {P : CMat α} {f : Fan e χ} {g : PairGeometry e χ}


theorem SplitLive.prod (l : SplitLive A e χ f P) {X : CMat α} (x : Inside A X)
    (Y : CMat α) : P*X*(P*Y)=P*(X*Y) := by
  rw [← mul_assoc,← l.central X x,mul_assoc X,l.sq,l.central X x,mul_assoc]

structure Canon (A : ActionCut G α) (g : PairGeometry e χ) (P : CMat α) where
  B : Fin n → Fin n → CMat α
  sym : ∀ i j, Symmetry A (turn g i j) (B i j)
  cov : ∀ t W, Motion A t W → ∀ i j k m, i≠j → k≠m →
    t*turn g i j*t⁻¹=turn g k m → W*(P*B i j)=(P*B k m)*W

variable [ContinuousMul G] [PreconnectedSpace G]
theorem canonical (d : Geometry g f) (l : SplitLive A e χ f P) :
    Nonempty (Canon A g P) := by
  obtain ⟨B,b⟩ := makeSym A f.p f.pp
  have ex (i j : Fin n) : ∃ x : G, i≠j → x*f.p*x⁻¹=turn g i j := by
    by_cases h : i=j
    · exact ⟨1,fun k => False.elim (k h)⟩
    obtain ⟨t,u⟩ := d.reach i j h
    exact ⟨t,fun _ => u⟩
  choose x h using ex
  choose W w using fun i j => getMotion A (x i j)
  let K (i j) : CMat α := if i=j then 1 else W i j*B*star (W i j)
  refine ⟨⟨K,?_,?_⟩⟩
  · intro i j
    unfold K
    split
    · subst j;rw [d.loop]
      exact ⟨fun Y _ => Commute.one_left Y,fun z X => by simp,star_one _,one_mul _⟩
    rename_i ne
    rw [← h i j ne]
    exact (w i j).rotate b
  intro t V v i j k m ij km eq
  have z := stableChoice d l b (v.times (w i j)) (w k m) (by
    rw [← h i j ij,← h k m km] at eq
    rw [_root_.mul_inv_rev]
    simpa only [mul_assoc] using eq)
  have u := congrArg (· * V) z
  change P*(V*W i j*B*star (V*W i j))*V=P*(W k m*B*star (W k m))*V at u
  unfold K
  rw [ite_eq_right ij,ite_eq_right km,← mul_assoc,l.central _ v.inside]
  simp only [star_mul,mul_assoc,v.left,mul_one] at u
  simpa only [mul_assoc] using u
end
end RotationMemory
namespace RotationMemory
open Rotation Matrix Finset
open scoped MatrixOrder ComplexOrder Matrix.Norms.Operator
noncomputable section
variable {α : Type} [Fintype α] [DecidableEq α]
variable {G : Type} [Group G] [TopologicalSpace G]
variable (A : ActionCut G α)
variable {n : ℕ} {H : Type} [Group H] {e : H →* G} {χ : Fin n → H →* ℝ}
variable {A} {P : CMat α} {f : Fan e χ} {g : PairGeometry e χ}

variable (l : SplitLive A e χ f P) (d : Geometry g f) (b : Canon A g P)
def edgeM (b : Canon A g P) (i j : Fin n) := P*b.B i j
def triangle (b : Canon A g P) (i j k : Fin n) := b.B i j*b.B i k*b.B j k

include l in
theorem edgeSquare (i j) : edgeM b i j*edgeM b i j=P := by
  unfold edgeM
  rw [l.prod (b.sym i j).inside,(b.sym i j).sq,mul_one]

include l in
theorem edgeAdj (i j) : star (edgeM b i j)=edgeM b i j := by
  unfold edgeM
  rw [star_mul,l.adj,(b.sym i j).adj,l.central _ (b.sym i j).inside]

include l in
theorem edgeComm (i j k : Fin n)
    (base : ∃ t : G, t*f.p*t⁻¹=turn g i j ∧ t*f.q*t⁻¹=turn g i k) :
    edgeM b i j*edgeM b i k=edgeM b i k*edgeM b i j := by
  unfold edgeM
  rw [l.prod (b.sym i j).inside,l.prod (b.sym i k).inside,← mul_assoc,← mul_assoc]
  exact l.live _ _ _ _ (b.sym i j) (b.sym i k) base

include d in
theorem triAct (i j k) : Motion A 1 (triangle b i j k) := by
  have z := ((b.sym i j).motion.times (b.sym i k).motion).times (b.sym j k).motion
  rw [d.sym i j,d.chain,show turn g j k*turn g j k=1 from g.sq (j,k)] at z
  exact z

include l in
theorem triProd (i j k) :
    edgeM b i j*edgeM b i k*edgeM b j k=P*triangle b i j k := by
  unfold edgeM triangle
  rw [l.prod (b.sym i j).inside,l.prod ((b.sym i j).inside.times (b.sym i k).inside)]

variable [ContinuousMul G] [PreconnectedSpace G]
omit [ContinuousMul G] [PreconnectedSpace G] in
include d in
theorem edgeSym (i j) : edgeM b i j=edgeM b j i := by
  by_cases h : i=j
  · rw [h]
  have u : Motion A 1 1 := ⟨fun Y _ => Commute.one_left Y,fun z X => by simp,by simp,by simp⟩
  simpa only [edgeM,one_mul,mul_one] using b.cov 1 1 u i j j i h (Ne.symm h) (by simp [d.sym i j])

include d l in
theorem triSame (i j k x y z : Fin n) (a : i≠j) (c : i≠k) (r : j≠k)
    (u : x≠y) (v : x≠z) (w : y≠z) :
    P*triangle b i j k=P*triangle b x y z := by
  obtain ⟨t,h1,h2⟩ := g.transport i j k a c r x y z u v w
  change t*turn g i j*t⁻¹=turn g x y at h1
  change t*turn g i k*t⁻¹=turn g x z at h2
  have h3 : t*turn g j k*t⁻¹=turn g y z := by
    rw [← d.chain j i k,← d.chain y x z,d.sym j i,d.sym y x,← h1,← h2]
    simp only [mul_assoc,inv_mul_cancel_left]
  obtain ⟨W,m⟩ := getMotion A t
  have e1 := b.cov t W m i j x y a u h1
  have e2 := b.cov t W m i k x z c v h2
  have e3 := b.cov t W m j k y z r w h3
  have h : W*(P*triangle b i j k)=(P*triangle b x y z)*W := by
    rw [← triProd l,← triProd l]
    unfold edgeM
    rw [← mul_assoc W,← mul_assoc W,e1,mul_assoc _ W,e2,← mul_assoc (P*b.B x y) _ W,mul_assoc _ W,e3,← mul_assoc _ (P*b.B y z)]
  rw [← mul_assoc,l.central _ m.inside,mul_assoc P W,(triAct d b i j k).act.central m.inside,
    ← mul_assoc] at h
  exact (isUnit_of_mul_isUnit_left (show IsUnit (W*star W) by rw [m.right];exact isUnit_one)).mul_left_inj.mp h
end
end RotationMemory
namespace RotationMemory
open Rotation Matrix Finset
open scoped MatrixOrder ComplexOrder Matrix.Norms.Operator
noncomputable section
variable {α : Type} [Fintype α] [DecidableEq α]
variable {G : Type} [Group G] [TopologicalSpace G]
variable (A : ActionCut G α)
variable {n : ℕ} {H : Type} [Group H] {e : H →* G} {χ : Fin n → H →* ℝ}
variable {A} {P : CMat α} {f : Fan e χ} {g : PairGeometry e χ}


structure FlipTable (A : ActionCut G α) (g : PairGeometry e χ) (P : CMat α) where
  D : Fin n → Fin n → CMat α
  rep : ∀ i j, Motion A (turn g i j) (D i j)
  L : CMat α
  fixed : ∀ W, Inside A W → W*L=L*W
  adj : ∀ i j, star (P*D i j)=P*D i j
  sym : ∀ i j, P*D i j=P*D j i
  prod : ∀ i j k, P*D i j*(P*D i k)=L*(P*D j k)
  trans : ∀ σ : Equiv.Perm (Fin n), ∃ t W, Motion A t W ∧
    ∀ i j, W*(P*D i j)=P*D (σ i) (σ j)*W

variable [ContinuousMul G] [PreconnectedSpace G]
set_option maxHeartbeats 1400000 in
theorem tableFromCanon (d : Geometry g f) (l : SplitLive A e χ f P) (b : Canon A g P)
    (x y z : Fin n) (xy : x≠y) (xz : x≠z) (yz : y≠z) : Nonempty (FlipTable A g P) := by
  let T := triangle b x y z
  let L := P*T
  have m : Motion A 1 T := triAct d b x y z
  have fix (W) (w : Inside A W) : W*L=L*W := by
    unfold L
    rw [← mul_assoc,l.central _ w,mul_assoc,m.act.central w,← mul_assoc]
  have adj : star L=L := by
    change star (P*triangle b x y z)=P*triangle b x y z
    calc
      _ = P*triangle b z y x := by
        rw [← triProd l,← triProd l,star_mul,star_mul,edgeAdj l,edgeAdj l,edgeAdj l,
          edgeSym d b y z,edgeSym d b x z,edgeSym d b x y,mul_assoc]
      _ = _ := triSame l d b z y x x y z yz.symm xz.symm xy.symm xy xz yz
  have sq : L*L=P := by
    calc
      L*L = L*star L := by rw [adj]
      _ = P := by unfold L; rw [star_mul,l.adj,← mul_assoc,mul_assoc P T,m.right,mul_one,l.sq]
  let D (i j : Fin n) := if i=j then T else b.B i j
  have rep (i j) : Motion A (turn g i j) (D i j) := by
    unfold D;split
    · subst j;rw [d.loop];exact m
    exact (b.sym i j).motion
  have diag (i) : P*D i i=L := by simp [D,L]
  have off (i j) (ne : i≠j) : P*D i j=edgeM b i j := by simp [D,ne,edgeM]
  have sym (i j) : P*D i j=P*D j i := by
    by_cases ne : i=j
    · rw [ne]
    rw [off i j ne,off j i (Ne.symm ne),edgeSym d b i j]
  have inv (i j) : P*D i j*(P*D i j)=P := by
    by_cases ne : i=j
    · subst j;rw [diag,sq]
    rw [off i j ne,edgeSquare l]
  have comm (i j) : P*D i j*L=L*(P*D i j) := by
    rw [mul_assoc,fix _ (rep i j).inside,← mul_assoc,show P*L=L by unfold L;rw [← mul_assoc,l.sq],
      ← mul_assoc L P,show L*P=L by unfold L;rw [mul_assoc,l.central _ m.inside,← mul_assoc,l.sq]]
  refine ⟨⟨D,rep,L,fix,?_,sym,?_,?_⟩⟩
  · intro i j;by_cases ne : i=j
    · subst j;rw [diag,adj]
    rw [off _ _ ne,edgeAdj l]
  · intro i j k
    by_cases r : i=j
    · subst j;rw [diag]
    by_cases s : i=k
    · subst k;rw [diag,comm,sym j i]
    by_cases u : j=k
    · subst k;rw [diag,inv,sq]
    rw [off i j r,off i k s,off j k u]
    have h : edgeM b i j*edgeM b i k*edgeM b j k=L :=
      (triProd l b i j k).trans (triSame l d b i j k x y z r s u xy xz yz)
    rw [← h,mul_assoc _ (edgeM b j k),edgeSquare l,mul_assoc (edgeM b i j)]
    have right : edgeM b i k*P=edgeM b i k := by
      unfold edgeM;rw [mul_assoc,l.central _ (b.sym i k).inside,← mul_assoc,l.sq]
    rw [right]
  intro σ
  obtain ⟨t,ht⟩ := d.perm σ
  obtain ⟨W,w⟩ := getMotion A t
  refine ⟨t,W,w,?_⟩
  intro i j
  by_cases ne : i=j
  · subst j;rw [diag,diag,fix _ w.inside]
  rw [off i j ne,off _ _ (σ.injective.ne ne)]
  exact b.cov _ _ w _ _ _ _ ne (σ.injective.ne ne) (ht i j)
end
end RotationMemory
namespace RotationMemory
open Rotation Matrix Finset
open scoped MatrixOrder ComplexOrder Matrix.Norms.Operator
noncomputable section
variable {α : Type} [Fintype α] [DecidableEq α]
variable {G : Type} [Group G] [TopologicalSpace G]
variable (A : ActionCut G α)
variable {n : ℕ} {H : Type} [Group H] {e : H →* G} {χ : Fin n → H →* ℝ}
variable {A} {P : CMat α} {f : Fan e χ} {g : PairGeometry e χ}


theorem tableAxes (d : Geometry g f) (l : SplitLive A e χ f P) (b : FlipTable A g P)
    (o : Fin n) : Nonempty (Axes A g P) := by
  let C (i) := P*b.D o i
  let U (h : Fin n × Fin n) := b.D o h.1 * b.D o h.2
  have square (i) : C i*C i=P := by
    have m := b.rep o i
    calc
      C i*C i = C i*star (C i) := by rw [show star (C i)=C i from b.adj o i]
      _ = P := by unfold C;rw [star_mul,l.adj,← mul_assoc,mul_assoc P _ (star _),m.right,mul_one,l.sq]
  have prod (i j) : C i*C j=b.L*(P*b.D i j) := b.prod o i j
  refine ⟨⟨C,⟨l.adj,l.sq,b.adj o,?_,square,?_⟩,?_,U,?_,?_⟩⟩
  · intro i;unfold C;rw [← mul_assoc,l.sq]
  · intro i j;rw [prod,prod,b.sym i j]
  · intro σ
    obtain ⟨t,W,w,h⟩ := b.trans σ
    refine ⟨W,w.left,l.central _ w.inside,?_⟩
    intro i j
    rw [prod,prod,← mul_assoc,b.fixed _ w.inside,mul_assoc,h,mul_assoc b.L]
  · rintro ⟨i,j⟩
    have h := (b.rep o i).times (b.rep o j)
    rw [d.sym o i,d.chain] at h
    exact h
  intro i j
  exact (l.prod (b.rep o i).inside (b.D o j)).symm

variable [ContinuousMul G] [PreconnectedSpace G]
theorem derivePairFrame (A : ActionCut G α) (hn : 3 ≤ n)
    (below : Fintype.card α < 2^(n/2)) (d : Geometry g (makeFan g hn)) :
    Nonempty (PairFrame A e χ) := by
  obtain ⟨P,l⟩ := splitLive A hn below (makeFan g hn)
  obtain ⟨b⟩ := canonical d l
  let x : Fin n := ⟨0,by omega⟩
  let y : Fin n := ⟨1,by omega⟩
  let z : Fin n := ⟨2,by omega⟩
  obtain ⟨t⟩ := tableFromCanon d l b x y z (by simp [x,y]) (by simp [x,z]) (by simp [y,z])
  obtain ⟨a⟩ := tableAxes d l t x
  exact frameAll l a hn below
end
end RotationMemory
namespace RotationMemory
open Rotation Matrix Finset
open scoped MatrixOrder ComplexOrder Matrix.Norms.Operator
noncomputable section
variable {α : Type} [Fintype α] [DecidableEq α]
variable {G : Type} [Group G] [TopologicalSpace G] [CompactSpace G] [T2Space G] [ContinuousMul G]

variable {H : Type} [Group H] [Fintype H] {n : ℕ} [PreconnectedSpace G]
theorem rotationMeasurement {W : Type} [Monoid W] (π : W →* G)
    (T : W →* Op (Mat α)) (dense : DenseRange π)
    (letters : Set W) (gen : Submonoid.closure letters = ⊤)
    (channels : ∀ w ∈ letters, HasKraus (T w))
    (hn : 3 ≤ n) (B : Mat α) (lo : -1 ≤ B) (hi : B ≤ 1)
    (ρ : Fin n → Bool → Mat α) (pos : ∀ i s, 0 ≤ ρ i s) (unit : ∀ i s, trace (ρ i s)=1)
    (ideal : Fin n → G → ℝ) (cont : ∀ i, Continuous (ideal i)) (v : ℝ)
    (word : ∀ w i s, |born (ρ i s) (T w B) - (if s then ideal i (π w) else -ideal i (π w))| ≤ 1-v)
    (e : H →* G) (χ : Fin n → H →* ℝ) (sq : ∀ i h, χ i h * χ i h = 1)
    (g : Fin n → G) (target : ∀ i h, ideal i (e h*g i)=χ i h)
    (below : Fintype.card α < 2^(n/2)) (pairs : PairGeometry e χ)
    (geom : Geometry pairs (makeFan pairs hn)) :
    ∃ (L : Finset ℕ) (M : Lab n → Mat α), (∀ S, 0 ≤ M S) ∧ ∑ S, M S=1 ∧
      (∀ j ∈ L, 4*j<n) ∧ (∑ j ∈ L, n.choose j) ≤ Fintype.card α ∧
      (∀ S, S.card ∉ L → M S=0) ∧
      ∀ i, let p := fun S => midpointLaw (ρ i true) (ρ i false) (M S)
           (∀ S, 0 ≤ p S) ∧ ∑ S, p S=1 ∧ v ≤ ∑ S, Real.sqrt (p S)*Real.sqrt (p (switch i S)) := by
  exact hardwareMeasurement π T dense letters gen channels hn B lo hi ρ pos unit ideal cont v
    word e χ sq g target (fun A => frameCatalog ⟨0,by omega⟩ below A e χ
      (Classical.choice (derivePairFrame A hn below geom)))

theorem rotationShell {W : Type} [Monoid W] (π : W →* G)
    (T : W →* Op (Mat α)) (dense : DenseRange π)
    (letters : Set W) (gen : Submonoid.closure letters = ⊤)
    (channels : ∀ w ∈ letters, HasKraus (T w))
    (hn : 3 ≤ n) (B : Mat α) (lo : -1 ≤ B) (hi : B ≤ 1)
    (ρ : Fin n → Bool → Mat α) (pos : ∀ i s, 0 ≤ ρ i s) (unit : ∀ i s, trace (ρ i s)=1)
    (ideal : Fin n → G → ℝ) (cont : ∀ i, Continuous (ideal i)) (v : ℝ)
    (word : ∀ w i s, |born (ρ i s) (T w B) - (if s then ideal i (π w) else -ideal i (π w))| ≤ 1-v)
    (e : H →* G) (χ : Fin n → H →* ℝ) (sq : ∀ i h, χ i h * χ i h = 1)
    (g : Fin n → G) (target : ∀ i h, ideal i (e h*g i)=χ i h)
    (below : Fintype.card α < 2^(n/2))
    (pairs : PairGeometry e χ) (geom : Geometry pairs (makeFan pairs hn)) :
    ∃ M : Lab n → Mat α, (∀ S, 0 ≤ M S) ∧ ∑ S, M S=1 ∧
      ∃ s : Shell n (Fintype.card α) v, s.cost ≤
        information (fun i S => midpointLaw (ρ i true) (ρ i false) (M S)/n) := by
  exact hardwareShell π T dense letters gen channels hn B lo hi ρ pos unit ideal cont v
    word e χ sq g target below (fun A => derivePairFrame A hn below geom)
end
end RotationMemory
end

/- SpecialOrthogonal -/
section
open Submodule
open scoped RealInnerProductSpace
namespace RotationMemory
noncomputable section
variable {n : ℕ}
abbrev SpaceR (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev OGroup (n : ℕ) := SpaceR n ≃ₗᵢ[ℝ] SpaceR n

def frameR (n : ℕ) := EuclideanSpace.basisFun (Fin n) ℝ
def ax (i : Fin n) := frameR n i

theorem axNorm (i : Fin n) : ‖ax i‖ = 1 := (frameR n).orthonormal.1 i
theorem axNe (i : Fin n) : ax i ≠ 0 := norm_ne_zero_iff.mp (by rw [axNorm];norm_num)
theorem orthAx {i j : Fin n} (h : i ≠ j) : ⟪ax i,ax j⟫ = 0 :=
  (frameR n).orthonormal.2 h

theorem byAx {u v : OGroup n} (h : ∀ i, u (ax i) = v (ax i)) : u = v := by
  apply LinearIsometryEquiv.ext
  intro x
  rw [← (frameR n).sum_repr x,map_sum,map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul,map_smul];exact congrArg _ (h i)

def proper (n : ℕ) : Subgroup (OGroup n) where
  carrier := {x | x.det = 1}
  one_mem' := rotOne
  mul_mem' {x y} a b := (rotMul x y).trans (by rw [show x.det=1 from a,show y.det=1 from b,one_mul])
  inv_mem' {x} a := by
    have h := rotMul x x⁻¹
    rw [mul_inv_cancel,rotOne,show x.det=1 from a,one_mul] at h
    exact h.symm
abbrev SO (n : ℕ) := ↥(proper n)
def flipR (i j : Fin n) : SO n :=
  ⟨mirror (ax i) * mirror (ax j),by
    change (_ * _ : OGroup n).det = 1
    rw [rotMul,mirrorDet _ (axNe i),mirrorDet _ (axNe j)]
    simp⟩
theorem flipAx (i j : Fin n) : mirror (ax i) (ax j) = if i = j then -ax j else ax j := by
  split
  · subst j; exact reflection_orthogonalComplement_singleton_eq_neg _
  · apply reflection_mem_subspace_eq_self
    rw [mem_orthogonal_singleton_iff_inner_left]
    apply orthAx
    grind

end
end RotationMemory
namespace RotationMemory
open Submodule
open scoped RealInnerProductSpace
noncomputable section
variable {n : ℕ}

theorem fAct (i j k : Fin n) : (flipR i j).val (ax k) = pairSign {k} (i,j) • ax k := by
  change mirror (ax i) (mirror (ax j) (ax k)) = _
  simp only [pairSign,Finset.mem_singleton,flipAx]
  split_ifs <;> simp_all [flipAx]

theorem fChain (i j k : Fin n) : flipR i j * flipR j k = flipR i k := by
  apply Subtype.ext
  change mirror (ax i) * mirror (ax j) * (mirror (ax j) * mirror (ax k)) = _
  rw [← mul_assoc,mul_assoc (mirror (ax i)) (mirror (ax j)) (mirror (ax j)),show mirror (ax j)*mirror (ax j)=1 from by simp [mirror],mul_one]
  rfl

theorem diagSign (i j k : Fin n) : (flipR i j).val (ax k) = ax k ∨
    (flipR i j).val (ax k) = -ax k := by
  rw [fAct]
  simp only [pairSign,Finset.mem_singleton]
  split_ifs <;> simp

theorem sgMove {u : OGroup n} {v : SpaceR n} (h : u v = v ∨ u v = -v) :
    Commute (mirror v) u := by
  have e : mirror (u v) = mirror v := by
    rcases h with h|h
    · rw [h]
    · rw [h];exact congrArg (fun K : Submodule ℝ (SpaceR n) => Kᗮ.reflection) (by simpa using span_singleton_smul_eq (show IsUnit (-1:ℝ) by simp) v)
  rw [mirrorMove,mul_inv_eq_iff_eq_mul] at e
  exact e.symm

def inWord (p q : SO n) (x : OGroup n) : Prop :=
  ∃ z : SO n, StabilizerWord p q z ∧ z.val=x

variable {p q : SO n} {x y : OGroup n}
theorem wordMul (a : inWord p q x) (b : inWord p q y) : inWord p q (x*y) := by
  obtain ⟨s,u,rfl⟩ := a
  obtain ⟨t,v,rfl⟩ := b
  exact ⟨s*t,.mul u v,rfl⟩
theorem wordOne : inWord p q 1 :=
  ⟨1*1,.square 1 (Commute.one_left _),by simp⟩

theorem wordPair (v w : SpaceR n) (hv : v ≠ 0) (hw : w ≠ 0)
    (s : ℝ) (a : p.val v = s • v) (b : p.val w = s • w) (hs : s=1 ∨ s= -1) :
    inWord p q (mirror v * mirror w) := by
  have aux (t : SpaceR n) (h : p.val t = s • t) : Commute (mirror t) p.val := by
    apply sgMove
    rcases hs with e|e <;> simp [h,e]
  let z := (‖v‖/‖w‖) • w
  have c := norm_pos_iff.mpr hv
  have d := norm_pos_iff.mpr hw
  have f := div_pos c d
  have h : ‖v‖ = ‖z‖ := by
    unfold z;rw [norm_smul,Real.norm_eq_abs,abs_of_pos f,div_mul_cancel₀ _ d.ne']
  have e : mirror z = mirror w := congrArg (fun K : Submodule ℝ (SpaceR n) => Kᗮ.reflection)
    (span_singleton_smul_eq (isUnit_iff_ne_zero.mpr f.ne') w)
  rw [← e]
  by_cases r : v=z
  · rw [r,show mirror z * mirror z = 1 by simp [mirror]]
    exact wordOne
  have g : p.val (v-z)=s • (v-z) := by
    rw [map_sub,a,smul_sub]
    unfold z; rw [map_smul,b,smul_comm s]
  let u : SO n := ⟨mirror v * mirror (v-z),show (_ * _ : OGroup n).det = 1 by
    rw [rotMul,mirrorDet v hv,mirrorDet _ (sub_ne_zero.mpr r)];simp⟩
  have co : Commute u p := Subtype.ext ((aux v a).mul_left (aux _ g)).eq
  refine ⟨u*u,.square u co,?_⟩
  have m := mirrorMove v (mirror (v-z))
  rw [show mirror (v-z) v = z from reflection_sub h,
      show (mirror (v-z))⁻¹ = mirror (v-z) from reflection_inv] at m
  change mirror v * mirror (v-z) * (mirror v * mirror (v-z)) = _
  rw [m];simp only [mul_assoc]

theorem anchorPair (a b c : Fin n) (ab : a≠b) (ac : a≠c) (bc : b≠c)
    (v : SpaceR n) (hv : v≠0) (ev : (flipR a b).val v=v ∨ (flipR a b).val v= -v) :
    inWord (flipR a b) (flipR a c) (mirror v * mirror (ax a)) ∧
    inWord (flipR a b) (flipR a c) (mirror (ax a) * mirror v) := by
  have ha : (flipR a b).val (ax a) = (-1:ℝ) • ax a := by
    rw [fAct];simp [pairSign,Ne.symm ab]
  have hc : (flipR a b).val (ax c) = (1:ℝ) • ax c := by
    rw [fAct];simp [pairSign,ac,bc]
  rcases ev with e|e
  · have t : (flipR a b).val v = (1:ℝ) • v := by simpa using e
    have j : inWord (flipR a b) (flipR a c) (mirror (ax a) * mirror (ax c)) :=
      ⟨_,.other,rfl⟩
    have k : inWord (flipR a b) (flipR a c) (mirror (ax c) * mirror (ax a)) := by
      rw [(sgMove (u:=mirror (ax a)) (v:=ax c) (Or.inl (by simp [flipAx,ac]))).eq]
      exact j
    constructor
    · have z := wordMul (wordPair v _ hv (axNe c) 1 t hc (.inl rfl)) k
      rw [← mul_assoc,mul_assoc _ (mirror (ax c)) (mirror (ax c)),show mirror (ax c)*mirror (ax c)=1 by simp [mirror],mul_one] at z
      exact z
    · have z := wordMul j (wordPair _ v (axNe c) hv 1 hc t (.inl rfl))
      rw [← mul_assoc,mul_assoc _ (mirror (ax c)) (mirror (ax c)),show mirror (ax c)*mirror (ax c)=1 by simp [mirror],mul_one] at z
      exact z
  · have t : (flipR a b).val v = (-1:ℝ) • v := by simpa using e
    exact ⟨wordPair v _ hv (axNe a) _ t ha (.inr rfl),wordPair _ v (axNe a) hv _ ha t (.inr rfl)⟩

theorem centralWord (a b c : Fin n) (ab : a≠b) (ac : a≠c) (bc : b≠c)
    (u : SO n) (co : Commute u (flipR a b)) :
    StabilizerWord (flipR a b) (flipR a c) u := by
  let p := flipR a b
  let q := flipR a c
  let r := mirror (ax a)
  have aux (S : Finset (Fin n)) (y : OGroup n) (comm : Commute y p.val)
      (fix : ∀ i, i ∉ S → y (ax i) = ax i) :
      (y.det = 1 ∧ inWord p q y) ∨ (y.det = -1 ∧ inWord p q (r*y)) := by
    induction S using Finset.induction_on generalizing y with
    | empty =>
      have h : y = 1 := byAx fun i => fix i (by simp)
      rw [h]; exact .inl ⟨rotOne,wordOne⟩
    | @insert i S hi ih =>
      by_cases h : y (ax i) = ax i
      · apply ih y comm
        intro j hj
        by_cases ji : j=i
        · exact ji.symm ▸ h
        exact fix j (by simp [ji,hj])
      let v := y (ax i) - ax i
      have ne : v ≠ 0 := sub_ne_zero.mpr h
      have ev : p.val v = v ∨ p.val v = -v := by
        have l : p.val (y (ax i)) = y (p.val (ax i)) :=
          DFunLike.congr_fun comm.eq.symm (ax i)
        unfold v
        rw [map_sub,l]
        rcases diagSign a b i with t|t
        · left;rw [show p.val (ax i)=ax i from t]
        · right;rw [show p.val (ax i)= -ax i from t,map_neg,neg_sub_neg,neg_sub]
      have fix' : ∀ j, j ∉ S → (mirror v*y) (ax j)=ax j := by
        intro j hj
        change mirror v (y (ax j))=_
        by_cases e : j=i
        · subst j;exact reflection_sub (y.norm_map _)
        have z := fix j (by simp [e,hj])
        rw [z]
        apply reflection_mem_subspace_eq_self
        rw [mem_orthogonal_singleton_iff_inner_left]
        have t := y.inner_map_map (ax j) (ax i)
        rw [z] at t
        unfold v
        rw [inner_sub_right,t,sub_self]
      have step := ih (mirror v*y) ((sgMove ev).mul_left comm) fix'
      have det := rotMul (mirror v) y
      rw [mirrorDet _ ne,neg_one_mul] at det
      have ids := anchorPair a b c ab ac bc v ne ev
      have mm : mirror v * (mirror v*y)=y := by rw [← mul_assoc];simp [mirror]
      rcases step with ⟨d,w⟩|⟨d,w⟩
      · right
        rw [det] at d
        refine ⟨neg_eq_iff_eq_neg.mp d,?_⟩
        have h' := wordMul ids.2 w
        rw [mul_assoc,mm] at h'
        exact h'
      left
      rw [det] at d
      refine ⟨neg_inj.mp d,?_⟩
      have h' := wordMul ids.1 w
      change inWord p q (mirror v*r*(r*(mirror v*y))) at h'
      rw [mul_assoc,← mul_assoc r,show r*r=1 by simp [r,mirror],one_mul,mm] at h'
      exact h'
  rcases aux Finset.univ u.val (congrArg Subtype.val co.eq) (by simp) with ⟨_,z,w,t⟩|⟨d,_⟩
  · exact (show z=u from Subtype.ext t) ▸ w
  rw [show u.val.det=1 from u.property] at d
  have t := congrArg (fun z : ℝˣ => (z : ℝ)) d
  norm_num at t
def signR (n : ℕ) : Subgroup (SO n) where
  carrier := {u | ∀ i, u.val (ax i) = ax i ∨ u.val (ax i) = -ax i}
  one_mem' := fun _ => Or.inl rfl
  mul_mem' {u v} a b i := by
    change u.val (v.val (ax i)) = ax i ∨ u.val (v.val (ax i)) = -ax i
    rcases b i with h|h
    · rw [h];exact a i
    rw [h,map_neg]
    rcases a i with z|z <;> simp [z]
  inv_mem' {u} a i := by
    change u.val.symm (ax i) = ax i ∨ u.val.symm (ax i) = -ax i
    rcases a i with z|z
    · exact .inl (u.val.symm_apply_eq.mpr z.symm)
    · exact .inr (u.val.symm_apply_eq.mpr (by rw [map_neg,z,neg_neg]))
abbrev Sgn (n : ℕ) := ↥(signR n)
open Classical in
def coordR (i : Fin n) (x : Sgn n) : ℝ := if x.val.val (ax i) = ax i then 1 else -1
theorem actSgn (x : Sgn n) (i : Fin n) : x.val.val (ax i) = coordR i x • ax i := by
  unfold coordR
  split
  · rwa [one_smul]
  · rw [neg_one_smul];exact (x.property i).resolve_left (by assumption)

instance finiteSgn : Fintype (Sgn n) := by
  classical
  let f : Sgn n → Fin n → Bool := fun x i => decide (x.val.val (ax i) = ax i)
  apply Fintype.ofInjective f
  intro x y h
  apply Subtype.ext;apply Subtype.ext;apply byAx
  intro i
  have t := congrFun h i
  simp [f] at t
  rw [actSgn,actSgn]
  simp only [coordR,t]

def characterR (i : Fin n) : Sgn n →* ℝ where
  toFun := coordR i
  map_one' := by simp [coordR]
  map_mul' x y := by
    apply smul_left_injective ℝ (axNe i)
    change coordR i (x*y) • ax i = (coordR i x * coordR i y) • ax i
    rw [← actSgn,mul_smul,← actSgn]
    change x.val.val (y.val.val (ax i)) = _
    rw [actSgn y,map_smul,actSgn x,smul_comm]

def edgeR (h : Fin n × Fin n) : Sgn n := ⟨flipR h.1 h.2,diagSign _ _⟩

theorem detParity (x : OGroup n) : x.det=1 ∨ x.det= -1 := by
  obtain ⟨l,_,e⟩ := x.reflections_generate_dim
  suffices ∀ l : List (SpaceR n), (l.map mirror).prod.det=1 ∨ (l.map mirror).prod.det= -1 by
    rw [e]; exact this l
  intro L
  induction L with
  | nil => exact .inl rotOne
  | cons v t ih =>
    rw [List.map_cons,List.prod_cons]
    by_cases h : v=0
    · subst v
      have z : mirror (0 : SpaceR n)=1 := by
        apply LinearIsometryEquiv.ext
        intro a;apply reflection_mem_subspace_eq_self;simp
      rw [z,one_mul];exact ih
    rw [rotMul,mirrorDet _ h]
    rcases ih with f|f <;> simp [f]

theorem permR (a : Fin n) (σ : Equiv.Perm (Fin n)) :
    ∃ u : SO n, ∀ i j, u * flipR i j * u⁻¹ = flipR (σ i) (σ j) := by
  let g := (frameR n).equiv (frameR n) σ
  have h (i : Fin n) : g (ax i) = ax (σ i) := (frameR n).equiv_apply_basis _ _ _
  have k (i : Fin n) : g * mirror (ax i) * g⁻¹ = mirror (ax (σ i)) := by
    rw [← mirrorMove,h]
  have z (i j : Fin n) : g * (flipR i j).val * g⁻¹ = (flipR (σ i) (σ j)).val := by
    change g * (mirror (ax i) * mirror (ax j)) * g⁻¹ = mirror (ax (σ i)) * mirror (ax (σ j))
    rw [← k,← k];simp only [mul_assoc,inv_mul_cancel_left]
  rcases detParity g with d|d
  · exact ⟨⟨g,d⟩,fun i j => Subtype.ext (z i j)⟩
  let u : SO n := ⟨mirror (ax a)*g,show (_ * _ : OGroup n).det=1 by
    rw [rotMul,mirrorDet _ (axNe a),d];simp⟩
  refine ⟨u,fun i j => Subtype.ext ?_⟩
  change mirror (ax a)*g*(flipR i j).val*(mirror (ax a)*g)⁻¹ = _
  rw [mul_inv_rev,mul_assoc _ g,← mul_assoc,mul_assoc _ _ g⁻¹,z,(sgMove (diagSign _ _ a)).eq]
  simp only [mul_assoc,mul_inv_cancel,mul_one]

theorem triplePerm {a b c x y z : Fin n} (ab : a≠b) (ac : a≠c) (bc : b≠c)
    (xy : x≠y) (xz : x≠z) (yz : y≠z) :
    ∃ σ : Equiv.Perm (Fin n), σ a=x ∧ σ b=y ∧ σ c=z := by
  let s := Equiv.swap a x
  let t := Equiv.swap (s b) y
  let u := Equiv.swap (t (s c)) z
  have ha : s a = x := Equiv.swap_apply_left _ _
  have hb : t (s b)=y := Equiv.swap_apply_left _ _
  have k : t x = x := Equiv.swap_apply_of_ne_of_ne (ha ▸ s.injective.ne ab : x ≠ s b) xy
  have l : x ≠ t (s c) := by
    rw [← k,← ha]
    exact t.injective.ne (s.injective.ne ac)
  have m : y ≠ t (s c) := hb ▸ t.injective.ne (s.injective.ne bc)
  refine ⟨(s.trans t).trans u,?_,?_,Equiv.swap_apply_left _ _⟩
  · change u (t (s a))=x
    rw [ha,k]; exact Equiv.swap_apply_of_ne_of_ne l xz
  change u (t (s b))=y
  rw [hb];exact Equiv.swap_apply_of_ne_of_ne m yz

def pairR : PairGeometry (signR n).subtype characterR where
  pair := edgeR
  sign i h := by
    apply smul_left_injective ℝ (axNe i)
    exact (actSgn (edgeR h) i).symm.trans (fAct _ _ _)
  sq h := by
    change flipR h.1 h.2 * flipR h.1 h.2 = 1
    apply Subtype.ext
    apply byAx
    intro i
    change (flipR h.1 h.2).val ((flipR h.1 h.2).val (ax i))=ax i
    rcases diagSign h.1 h.2 i with e|e <;> simp [e]
  commute h k := by
    apply Subtype.ext
    apply byAx
    intro i
    change (flipR h.1 h.2).val ((flipR k.1 k.2).val (ax i)) =
      (flipR k.1 k.2).val ((flipR h.1 h.2).val (ax i))
    rw [fAct,fAct,map_smul,map_smul,fAct,fAct,smul_comm]
  transport a b c ab ac bc x y z xy xz yz := by
    obtain ⟨σ,h,k,l⟩ := triplePerm ab ac bc xy xz yz
    obtain ⟨u,r⟩ := permR a σ
    subst x; subst y; subst z
    exact ⟨u,r a b,r a c⟩

theorem fSym (i j : Fin n) : flipR i j=flipR j i := by
  apply Subtype.ext;apply byAx;intro k
  rw [fAct,fAct]
  simp only [pairSign,mul_comm]
theorem fSelf (i : Fin n) : flipR i i=1 := by
  apply Subtype.ext
  change mirror (ax i) * mirror (ax i) = 1
  simp [mirror]

theorem geometryR (hn : 3 ≤ n) : Geometry pairR (makeFan pairR hn) := by
  let a : Fin n := ⟨0,by omega⟩
  let b : Fin n := ⟨1,by omega⟩
  let c : Fin n := ⟨2,by omega⟩
  have ab : a≠b := by simp [a,b]
  have ac : a≠c := by simp [a,c]
  have bc : b≠c := by simp [b,c]
  refine ⟨fSelf,fSym,fChain,?_,permR a,centralWord a b c ab ac bc⟩
  intro i j ij
  let s := Equiv.swap a i
  have h : s a=i := Equiv.swap_apply_left _ _
  have k : i ≠ s b := h ▸ s.injective.ne ab
  obtain ⟨u,t⟩ := permR a (s.trans (Equiv.swap (s b) j))
  refine ⟨u,?_⟩
  change u*flipR a b*u⁻¹ = flipR i j
  rw [t,Equiv.trans_apply,Equiv.trans_apply,h,Equiv.swap_apply_left,Equiv.swap_apply_of_ne_of_ne k ij]

open Set
def evO (x : OGroup n) := fun a : SpaceR n => x a
instance topO : TopologicalSpace (OGroup n) := TopologicalSpace.induced evO inferInstance
theorem embO : Topology.IsEmbedding (evO (n:=n)) :=
  ⟨⟨rfl⟩,fun _ _ h => LinearIsometryEquiv.ext (congrFun h)⟩
instance sepO : T2Space (OGroup n) := embO.t2Space
theorem fixedCont (a : SpaceR n) : Continuous (fun x : OGroup n => x a) :=
  (continuous_apply a).comp embO.continuous
theorem actCont : Continuous (fun x : OGroup n × SpaceR n => x.1 x.2) := by
  have h (x : OGroup n × SpaceR n) : x.1 x.2 =
      ∑ i, (frameR n).repr x.2 i • x.1 (ax i) := by
    conv => lhs;arg 2;rw [← (frameR n).sum_repr x.2]
    rw [map_sum];exact Finset.sum_congr rfl fun _ _ => map_smul _ _ _
  simp_rw [h]
  apply continuous_finsetSum
  intro i _
  exact ((EuclideanSpace.proj i).continuous.comp ((frameR n).repr.continuous.comp continuous_snd)).smul
    ((fixedCont _).comp continuous_fst)
instance mulO : ContinuousMul (OGroup n) := by
  constructor
  rw [embO.continuous_iff]
  apply continuous_pi
  intro a
  exact actCont.comp (continuous_fst.prodMk ((fixedCont a).comp continuous_snd))

def mirrorsR (n : ℕ) := mirror '' Metric.sphere (0 : SpaceR n) 1
theorem mirrorEval (x : SpaceR n) :
    ContinuousOn (fun v : SpaceR n => mirror v x) (Metric.sphere 0 1) := by
  have h : Continuous (fun v : SpaceR n => -((2:ℕ) • (⟪v,x⟫ • v) - x)) := by fun_prop
  refine h.continuousOn.congr ?_
  intro v hv
  have d : ‖v‖=1 := by simpa using hv
  simp [mirror,reflection_orthogonal_apply,reflection_singleton_apply,d]

theorem mirrorCont : ContinuousOn (fun v : SpaceR n => (mirror v : OGroup n)) (Metric.sphere 0 1) :=
  (embO (n:=n)).continuousOn_iff.mpr (continuousOn_pi.mpr fun x => mirrorEval x)

open scoped Pointwise
theorem unitMirror (v : SpaceR n) (h : v≠0) : mirror v ∈ mirrorsR n := by
  have a := norm_pos_iff.mpr h
  refine ⟨‖v‖⁻¹ • v,?_,?_⟩
  · simp [norm_smul,a.ne']
  exact congrArg (fun K : Submodule ℝ (SpaceR n) => Kᗮ.reflection)
    (span_singleton_smul_eq (isUnit_iff_ne_zero.mpr (inv_ne_zero a.ne')) v)

def pairsR (n : ℕ) := mirrorsR n * mirrorsR n

theorem pairsOne (i : Fin n) : (1 : OGroup n) ∈ pairsR n :=
  Set.mem_mul.mpr ⟨_,unitMirror _ (axNe i),_,unitMirror _ (axNe i),by simp [mirror]⟩

theorem pairsDet {x : OGroup n} (h : x ∈ pairsR n) : x.det=1 := by
  obtain ⟨_,⟨v,hv,rfl⟩,_,⟨w,hw,rfl⟩,rfl⟩ := Set.mem_mul.mp h
  have a : ‖v‖=1 := by simpa using hv
  have b : ‖w‖=1 := by simpa using hw
  rw [rotMul,mirrorDet _ (norm_ne_zero_iff.mp (by rw [a];norm_num)),
    mirrorDet _ (norm_ne_zero_iff.mp (by rw [b];norm_num))];simp

theorem coverR (i : Fin n) : (proper n : Set (OGroup n)) = pairsR n ^ n := by
  have step {x : OGroup n} {k : ℕ} (h : x ∈ pairsR n ^ k) : x ∈ pairsR n ^ (k+1) := by
    rw [pow_succ];exact Set.mem_mul.mpr ⟨_,h,_,pairsOne i,mul_one _⟩
  have evenDet (k : ℕ) (x : OGroup n) (h : x ∈ pairsR n ^ k) : x.det=1 := by
    induction k generalizing x with
    | zero =>
      simp only [pow_zero,Set.mem_one] at h
      rw [h];exact rotOne
    | succ k ih =>
      rw [pow_succ] at h
      obtain ⟨u,hu,v,hv,rfl⟩ := Set.mem_mul.mp h
      rw [rotMul,ih u hu,pairsDet hv,one_mul]
  refine Set.Subset.antisymm (fun x hx => ?_) (fun x h => evenDet _ x h)
  have aux (l : List (SpaceR n)) : (l.map mirror).prod ∈ pairsR n ^ l.length ∨
      ∃ v : SpaceR n, v≠0 ∧ ∃ z ∈ pairsR n ^ l.length, (l.map mirror).prod=mirror v*z := by
    induction l with
    | nil => left;simp
    | cons v l ih =>
      rw [List.map_cons,List.prod_cons,List.length_cons]
      by_cases e : v=0
      · subst v
        have z : mirror (0 : SpaceR n)=1 := by
          apply LinearIsometryEquiv.ext
          intro a;apply reflection_mem_subspace_eq_self;simp
        rw [z,one_mul]
        rcases ih with h|⟨w,f,u,k,t⟩
        · exact .inl (step h)
        exact .inr ⟨w,f,u,step k,t⟩
      rcases ih with h|⟨w,f,u,k,t⟩
      · exact .inr ⟨v,e,_,step h,rfl⟩
      left
      rw [pow_succ',t,← mul_assoc]
      exact Set.mem_mul.mpr ⟨_,Set.mem_mul.mpr ⟨_,unitMirror v e,_,unitMirror w f,rfl⟩,_,k,rfl⟩
  obtain ⟨l,len,rfl⟩ := x.reflections_generate_dim
  have le : l.length ≤ n := by simpa [SpaceR] using len
  rcases aux l with h|⟨v,h,z,f,t⟩
  · exact Nat.le_induction (motive:=fun k _ => (l.map mirror).prod ∈ pairsR n ^ k) h (fun _ _ a => step a) n le
  change (l.map mirror).prod.det=1 at hx
  rw [t,rotMul,mirrorDet _ h,evenDet _ _ f,mul_one] at hx
  have g := congrArg (fun z : ℝˣ => (z : ℝ)) hx
  norm_num at g

theorem topoR (hn : 3 ≤ n) : CompactSpace (SO n) ∧ PreconnectedSpace (SO n) := by
  have rk : 1 < Module.rank ℝ (SpaceR n) := Module.one_lt_rank_of_one_lt_finrank (by
    simp [SpaceR];omega)
  have c : IsCompact (mirrorsR n) := (isCompact_sphere _ _).image_of_continuousOn mirrorCont
  have p : IsPreconnected (mirrorsR n) := (isPreconnected_sphere rk _ _).image _ mirrorCont
  have mul {s t : Set (OGroup n)} (a : IsPreconnected s) (b : IsPreconnected t) :
      IsPreconnected (s*t) := by
    have eq : s*t = (fun z : OGroup n × OGroup n => z.1*z.2) '' (s ×ˢ t) := by
      ext x
      simp only [Set.mem_mul,Set.mem_image,Set.mem_prod,Prod.exists]
      constructor
      · rintro ⟨a,ha,b,hb,h⟩;exact ⟨a,b,⟨ha,hb⟩,h⟩
      · rintro ⟨a,b,⟨ha,hb⟩,h⟩;exact ⟨a,ha,b,hb,h⟩
    rw [eq]
    exact (a.prod b).image _ continuous_mul.continuousOn
  have aux (k : ℕ) : IsCompact (pairsR n ^ k) ∧ IsPreconnected (pairsR n ^ k) := by
    induction k with
    | zero =>
      rw [pow_zero]
      exact ⟨isCompact_singleton,isPreconnected_singleton⟩
    | succ k ih =>
      rw [pow_succ]
      exact ⟨ih.1.mul (c.mul c),mul ih.2 (mul p p)⟩
  have h := aux n
  rw [← coverR (⟨0,by omega⟩ : Fin n)] at h
  exact ⟨isCompact_iff_compactSpace.mp h.1,isPreconnected_iff_preconnectedSpace.mp h.2⟩


theorem moveAx (a i : Fin n) : ∃ u : SO n, u.val (ax a) = ax i := by
  by_cases h : a=i
  · subst i;exact ⟨1,rfl⟩
  have ne : ax a - ax i ≠ 0 := by
    apply sub_ne_zero.mpr
    intro e
    have t := orthAx h
    rw [e,real_inner_self_eq_norm_sq,axNorm] at t
    norm_num at t
  let u : SO n := ⟨mirror (ax a - ax i) * mirror (ax i),show (_ * _ : OGroup n).det=1 by
    rw [rotMul,mirrorDet _ ne,mirrorDet _ (axNe i)];simp⟩
  refine ⟨u,?_⟩
  change mirror (ax a-ax i) (mirror (ax i) (ax a)) = ax i
  have hi : i ≠ a := Ne.symm h
  simp only [flipAx,hi,↓reduceIte]
  exact reflection_sub (by rw [axNorm,axNorm])

instance cmulSO : ContinuousMul (SO n) where
  continuous_mul := by
    have f : Continuous (fun x : SO n × SO n => x.1.val * x.2.val) :=
      (continuous_subtype_val.comp continuous_fst).mul (continuous_subtype_val.comp continuous_snd)
    exact f.subtype_mk (fun x => (x.1*x.2).property)

def responseR (a i : Fin n) (x : SO n) : ℝ := ⟪ax i,x.val (ax a)⟫

theorem responseCont (a i : Fin n) : Continuous (responseR a i) :=
  continuous_const.inner ((fixedCont _).comp continuous_subtype_val)

theorem targetR (a : Fin n) : ∃ g : Fin n → SO n,
    ∀ i h, responseR a i ((signR n).subtype h * g i) = characterR i h := by
  choose g eq using moveAx a
  refine ⟨g,fun i h => ?_⟩
  change ⟪ax i,h.val.val ((g i).val (ax a))⟫ = coordR i h
  rw [eq,actSgn,real_inner_smul_right,real_inner_self_eq_norm_sq,axNorm]
  simp

open Rotation Matrix Finset
open scoped MatrixOrder ComplexOrder Matrix.Norms.Operator
variable {α : Type} [Fintype α] [DecidableEq α]
theorem concreteFrame (hn : 3 ≤ n) (A : ActionCut (SO n) α)
    (below : Fintype.card α < 2^(n/2)) :
    Nonempty (PairFrame A (signR n).subtype characterR) := by
  have : PreconnectedSpace (SO n) := (topoR hn).2
  exact derivePairFrame A hn below (geometryR hn)

theorem concreteMeasurement (a : Fin n) {W : Type} [Monoid W] (π : W →* SO n)
    (T : W →* Op (Mat α)) (dense : DenseRange π)
    (letters : Set W) (gen : Submonoid.closure letters = ⊤)
    (channels : ∀ w ∈ letters, HasKraus (T w))
    (hn : 3 ≤ n) (B : Mat α) (lo : -1 ≤ B) (hi : B ≤ 1)
    (ρ : Fin n → Bool → Mat α) (pos : ∀ i s, 0 ≤ ρ i s) (unit : ∀ i s, trace (ρ i s)=1)
    (v : ℝ)
    (word : ∀ w i s, |born (ρ i s) (T w B) - (if s then responseR a i (π w) else -responseR a i (π w))| ≤ 1-v)
    (below : Fintype.card α < 2^(n/2)) :
    ∃ (L : Finset ℕ) (M : Lab n → Mat α), (∀ S, 0 ≤ M S) ∧ ∑ S, M S=1 ∧
      (∀ j ∈ L, 4*j<n) ∧ (∑ j ∈ L, n.choose j) ≤ Fintype.card α ∧
      (∀ S, S.card ∉ L → M S=0) ∧
      ∀ i, let p := fun S => midpointLaw (ρ i true) (ρ i false) (M S)
           (∀ S, 0 ≤ p S) ∧ ∑ S, p S=1 ∧ v ≤ ∑ S, Real.sqrt (p S)*Real.sqrt (p (switch i S)) := by

  have : CompactSpace (SO n) := (topoR hn).1
  have : PreconnectedSpace (SO n) := (topoR hn).2
  obtain ⟨g,t⟩ := targetR a
  refine rotationMeasurement π T dense letters gen channels hn B lo hi ρ pos unit (responseR a)
    (responseCont a) v word (signR n).subtype characterR ?_ g t below pairR (geometryR hn)
  intro i h
  change coordR i h * coordR i h = 1
  unfold coordR
  split <;> simp
theorem concreteShell (a : Fin n) {W : Type} [Monoid W] (π : W →* SO n)
    (T : W →* Op (Mat α)) (dense : DenseRange π)
    (letters : Set W) (gen : Submonoid.closure letters = ⊤)
    (channels : ∀ w ∈ letters, HasKraus (T w))
    (hn : 3 ≤ n) (B : Mat α) (lo : -1 ≤ B) (hi : B ≤ 1)
    (ρ : Fin n → Bool → Mat α) (pos : ∀ i s, 0 ≤ ρ i s) (unit : ∀ i s, trace (ρ i s)=1)
    (v : ℝ)
    (word : ∀ w i s, |born (ρ i s) (T w B) - (if s then responseR a i (π w) else -responseR a i (π w))| ≤ 1-v)
    (below : Fintype.card α < 2^(n/2)) :
    ∃ M : Lab n → Mat α, (∀ S, 0 ≤ M S) ∧ ∑ S, M S=1 ∧
      ∃ s : Shell n (Fintype.card α) v, s.cost ≤
        information (fun i S => midpointLaw (ρ i true) (ρ i false) (M S)/n) := by

  have : CompactSpace (SO n) := (topoR hn).1
  have : PreconnectedSpace (SO n) := (topoR hn).2
  obtain ⟨g,t⟩ := targetR a
  refine rotationShell π T dense letters gen channels hn B lo hi ρ pos unit (responseR a)
    (responseCont a) v word (signR n).subtype characterR ?_ g t below pairR (geometryR hn)
  intro i h
  change coordR i h * coordR i h = 1
  unfold coordR
  split <;> simp
end
end RotationMemory
end

/- ComparisonRead -/
section
namespace RotationMemory
open Rotation Matrix Finset
open scoped MatrixOrder ComplexOrder Matrix.Norms.Operator
noncomputable section
variable {α : Type} [Fintype α] [DecidableEq α]
variable {G : Type} [Group G] [TopologicalSpace G] [CompactSpace G] [T2Space G] [ContinuousMul G]

variable {H : Type} [Group H] [Fintype H] {n : ℕ} [PreconnectedSpace G]

def meanLoad (ρ : Fin n → Bool → Mat α) (i : Fin n) :=
  (1/2:ℂ) • (ρ i true + ρ i false)

theorem lawMean (ρ : Fin n → Bool → Mat α) (M : Lab n → Mat α) :
    measured (meanLoad ρ) M =
      (fun i S => midpointLaw (ρ i true) (ρ i false) (M S)/n) := by
  funext i S
  unfold measured meanLoad midpointLaw born
  rw [trace_mul_comm,smul_mul_assoc,add_mul,trace_smul,trace_add,smul_eq_mul]
  simp
  ring

theorem lowerInfo {v : ℝ} {D : ℕ} (p : Joint n → ℝ)
    (h : Fine (budgetOK n D) v p) : listOpt n D v ≤ fineInfo p := by
  obtain ⟨q,hq,b⟩ := (compactFine n D v).exists_isMinOn ⟨p,h⟩ (infoContinuous n).continuousOn
  have k : IsLeast {z | ∃ u, Fine (budgetOK n D) v u ∧ z = fineInfo u} (fineInfo q) :=
    ⟨⟨q,hq,rfl⟩,by rintro _ ⟨u,hu,rfl⟩; exact b hu⟩
  exact k.csInf_eq.le.trans (b h)

/-- Every competing hardware test produces one explicit readout.
The witness also supplies feasibility for the constructive direction. -/
theorem readoutLower {W : Type} [Monoid W] (π : W →* G)
    (T : W →* Op (Mat α)) (dense : DenseRange π)
    (letters : Set W) (gen : Submonoid.closure letters = ⊤)
    (channels : ∀ w ∈ letters, HasKraus (T w))
    (hn : 3 ≤ n) (B : Mat α) (lo : -1 ≤ B) (hi : B ≤ 1)
    (ρ : Fin n → Bool → Mat α) (pos : ∀ i s, 0 ≤ ρ i s) (unit : ∀ i s, trace (ρ i s)=1)
    (ideal : Fin n → G → ℝ) (cont : ∀ i, Continuous (ideal i)) (v : ℝ)
    (word : ∀ w i s, |born (ρ i s) (T w B) - (if s then ideal i (π w) else -ideal i (π w))| ≤ 1-v)
    (e : H →* G) (χ : Fin n → H →* ℝ) (sq : ∀ i h, χ i h * χ i h = 1)
    (g : Fin n → G) (target : ∀ i h, ideal i (e h*g i)=χ i h)
    (D : ℕ) (budget : Fintype.card α ≤ D) (below : D < 2^(n/2))
    (pairs : PairGeometry e χ) (geom : Geometry pairs (makeFan pairs hn)) :
    (∃ p, Fine (budgetOK n D) v p) ∧
    ∃ M : Lab n → Mat α, (∀ S, 0 ≤ M S) ∧ ∑ S, M S=1 ∧
      listOpt n D v ≤ information (measured (meanLoad ρ) M) := by
  obtain ⟨M,p,u,s,b⟩ := rotationShell π T dense letters gen channels hn B lo hi ρ pos unit ideal
    cont v word e χ sq g target (budget.trans_lt below) pairs geom
  obtain ⟨q,h,k⟩ := (programIff (n:=n) (by omega) _ _ _).mpr ⟨s,b⟩
  have l : Fine (budgetOK n D) v q :=
    ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.trans budget⟩
  refine ⟨⟨q,l⟩,M,p,u,?_⟩
  rw [lawMean]
  exact (lowerInfo q l).trans k

theorem accessibleComparison {W : Type} [Monoid W] (π : W →* G)
    (T : W →* Op (Mat α)) (dense : DenseRange π)
    (letters : Set W) (gen : Submonoid.closure letters = ⊤)
    (channels : ∀ w ∈ letters, HasKraus (T w))
    (hn : 3 ≤ n) (B : Mat α) (lo : -1 ≤ B) (hi : B ≤ 1)
    (ρ : Fin n → Bool → Mat α) (pos : ∀ i s, 0 ≤ ρ i s) (unit : ∀ i s, trace (ρ i s)=1)
    (ideal : Fin n → G → ℝ) (cont : ∀ i, Continuous (ideal i)) (v : ℝ)
    (word : ∀ w i s, |born (ρ i s) (T w B) - (if s then ideal i (π w) else -ideal i (π w))| ≤ 1-v)
    (e : H →* G) (χ : Fin n → H →* ℝ) (sq : ∀ i h, χ i h * χ i h = 1)
    (g : Fin n → G) (target : ∀ i h, ideal i (e h*g i)=χ i h)
    (D : ℕ) (budget : Fintype.card α ≤ D) (below : D < 2^(n/2))
    (pairs : PairGeometry e χ) (geom : Geometry pairs (makeFan pairs hn))
    {L : Type} (lettersOut : L → Vec n ≃ₗᵢ[ℝ] Vec n) (o : Fin n) (hv : 0<v) :
    (∃ M : Lab n → Mat α, (∀ S, 0 ≤ M S) ∧ ∑ S, M S=1 ∧
      listOpt n D v ≤ information (measured (meanLoad ρ) M)) ∧
    ∃ p, Fine (budgetOK n D) v p ∧ (active p).card ≤ D ∧
      Nonempty (Implementation lettersOut o p v) ∧ IsGreatest (readableCost p) (listOpt n D v) := by
  obtain ⟨h,b⟩ := readoutLower π T dense letters gen channels hn B lo hi ρ pos unit ideal cont v
    word e χ sq g target D budget below pairs geom
  exact ⟨b,optimalSynthesis lettersOut o hv h⟩
end
end RotationMemory
namespace RotationMemory
open Matrix Finset Real Filter Topology Rotation
open scoped MatrixOrder ComplexOrder Matrix.Norms.Operator
noncomputable section
variable {n D : ℕ} {v : ℝ}

theorem allVisibility {L : Type} (g : L → Vec n ≃ₗᵢ[ℝ] Vec n) (o : Fin n)
    (hv : 0 ≤ v) (feas : ∃ p, Fine (budgetOK n D) v p) :
    ∃ p, Fine (budgetOK n D) v p ∧ (active p).card ≤ D ∧
      Nonempty (Implementation g o p v) ∧ IsGreatest (readableCost p) (listOpt n D v) := by
  rcases hv.eq_or_lt with rfl|t
  · have hn : 0<n := Nat.zero_lt_of_lt o.isLt
    obtain ⟨⟨p,h,eq⟩,_⟩ := attainedProgram hn feas
    refine ⟨p,h,activeCost p h,⟨⟨fun _ => 1,0,fun i _ => diagLoad p i,?_,?_,?_,?_⟩⟩,
      eq ▸ optimalRead hn p h.1⟩
    · intro w
      have r : runU (fun _ : L => (1:CMat ↥(active p))) w=1 := by
        induction w with
        | nil => rfl
        | cons a w ih => rw [runU,one_mul,ih]
      rw [r,star_one,one_mul]
    · exact ⟨neg_nonpos.mpr zero_le_one,zero_le_one⟩
    · intro i;rw [two_smul]
    intro i s _
    refine ⟨?_,?_,by simp⟩
    · apply nonneg_iff_posSemidef.mpr
      apply Matrix.PosSemidef.diagonal
      intro S
      apply Complex.nonneg_iff.mpr
      exact ⟨mul_nonneg (Nat.cast_nonneg n) (h.1 _),rfl⟩
    have unit : ∑ S, conditional p i S = 1 := by
      unfold conditional
      rw [← Finset.mul_sum,sumActive p h.1 i (fun S => p (i,S)) (by simp),h.2.1]
      field_simp
    simpa [diagLoad,trace,← Complex.ofReal_sum] using unit
  exact optimalSynthesis g o t feas

def AttainedReadout (n D : ℕ) (v z : ℝ) : Prop :=
  ∀ {L : Type} (g : L → Vec n ≃ₗᵢ[ℝ] Vec n) (o : Fin n),
    ∃ p, Fine (budgetOK n D) v p ∧ (active p).card ≤ D ∧
      Nonempty (Implementation g o p v) ∧ IsGreatest (readableCost p) z

def ForcedReadout (n D : ℕ) (v z : ℝ) : Prop :=
  ∀ (hn : 3 ≤ n) {α : Type} [Fintype α] [DecidableEq α]
    {G : Type} [Group G] [TopologicalSpace G] [CompactSpace G] [T2Space G] [ContinuousMul G]
    {H : Type} [Group H] [Fintype H] [PreconnectedSpace G]
    {W : Type} [Monoid W] (rot : W →* G)
    (T : W →* Op (Mat α)) (_dense : DenseRange rot)
    (letters : Set W) (_gen : Submonoid.closure letters = ⊤)
    (_channels : ∀ w ∈ letters, HasKraus (T w))
     (B : Mat α) (_lo : -1 ≤ B) (_hi : B ≤ 1)
    (ρ : Fin n → Bool → Mat α) (_pos : ∀ i s, 0 ≤ ρ i s) (_unit : ∀ i s, trace (ρ i s)=1)
    (ideal : Fin n → G → ℝ) (_cont : ∀ i, Continuous (ideal i))
    (_word : ∀ w i s, |born (ρ i s) (T w B) - (if s then ideal i (rot w) else -ideal i (rot w))| ≤ 1-v)
    (e : H →* G) (χ : Fin n → H →* ℝ) (_sq : ∀ i h, χ i h * χ i h = 1)
    (g : Fin n → G) (_target : ∀ i h, ideal i (e h*g i)=χ i h)
     (_budget : Fintype.card α ≤ D)
    (pairs : PairGeometry e χ) (_geom : Geometry pairs (makeFan pairs hn)),
    ∃ M : Lab n → Mat α, (∀ S, 0 ≤ M S) ∧ ∑ S, M S=1 ∧
      z ≤ information (measured (meanLoad ρ) M)

theorem universalReadout (below : D < 2^(n/2)) (v : ℝ) : ForcedReadout n D v (listOpt n D v) := by
  intro hn α _ _ G _ _ _ _ _ H _ _ _ W _ rot T dense letters gen channels B lo hi ρ pos unit
    ideal cont word e χ sq g target budget pairs geom
  exact (readoutLower rot T dense letters gen channels hn B lo hi ρ pos unit ideal cont v
    word e χ sq g target D budget below pairs geom).2

theorem accessibleLimit (dim : ℕ → ℕ) (a v : ℝ)
    (ha : 0 < a) (hb : a < 2⁻¹) (hv : 0 ≤ v) (hv1 : v ≤ 1)
    (pos : ∀ᶠ n in atTop, 0 < dim n)
    (below : ∀ᶠ n in atTop, dim n < 2^(n/2))
    (rate : Tendsto (fun n => log (dim n) / (n:ℝ)) atTop (𝓝 (binEntropy a))) :
    (∀ᶠ n in atTop, ForcedReadout n (dim n) v (listOpt n (dim n) v) ∧
      AttainedReadout n (dim n) v (listOpt n (dim n) v)) ∧
    Tendsto (fun n => listOpt n (dim n) v / log 2) atTop
      (𝓝 (binaryCost a (max a (bias v)) / log 2)) := by
  obtain ⟨f,l⟩ := listLimit dim a v ha hb hv hv1 pos rate
  refine ⟨?_,l⟩
  filter_upwards [f,below] with m h d
  exact ⟨universalReadout d v,fun g o => allVisibility g o hv h⟩
end
end RotationMemory
end

/- Holevo -/
section
namespace RotationMemory
open Matrix Finset PlatypusFrenkelDPI PlatypusFrenkelEntropy PlatypusSpectralEffects
open PlatypusDiagonalFunctional PlatypusMatrixLogWeights PlatypusFrenkelMajorant
open scoped MatrixOrder ComplexOrder Matrix.Norms.Operator
noncomputable section
variable {α Y : Type} [Fintype α] [DecidableEq α] [Fintype Y] [DecidableEq Y] {n : ℕ}

theorem rsmre (r : ℝ) (z : ℂ) : (r • z).re=r*z.re := by simp

def avgState (X : Fin n → CMat α) := (n:ℝ)⁻¹ • ∑ i, X i

theorem avgPositive {X : Fin n → CMat α} (p : ∀ i, 0 ≤ X i) : 0 ≤ avgState X :=
  smul_nonneg (by positivity : 0 ≤ (n:ℝ)⁻¹) (sum_nonneg fun i _ => p i)

theorem dominatedWeight (X B : CMat α) (p : 0 ≤ X) (q : B.IsHermitian)
    (r : ℝ) (bound : X ≤ r • B) (i : α) (h : q.eigenvalues i=0) :
    spectralWeight X q i=0 := by
  have a := spectralWeight_nonneg (nonneg_iff_posSemidef.mp (sub_nonneg.mpr bound)) q i
  have b := (spectralWeight_self_eq q i).trans h
  have t (v : α → ℂ) : quad (r • B) v = r • quad B v := by
    simp only [quad,Finset.smul_sum,Matrix.smul_apply,mul_smul_comm,smul_mul_assoc]
  unfold spectralWeight at a b
  rw [quad_sub,t,Complex.sub_re,rsmre,b,mul_zero,zero_sub,neg_nonneg] at a
  exact le_antisymm a (spectralWeight_nonneg (nonneg_iff_posSemidef.mp p) _ _)

def chi (X : Fin n → CMat α) (p : ∀ i, 0 ≤ X i) :=
  (∑ i, entropyDifference (X i) (avgState X) (nonneg_iff_posSemidef.mp (p i)).isHermitian
    (nonneg_iff_posSemidef.mp (avgPositive p)).isHermitian) / n
end
end RotationMemory
namespace RotationMemory
open Matrix Finset PlatypusFrenkelDPI PlatypusFrenkelEntropy PlatypusSpectralEffects
open PlatypusDiagonalFunctional PlatypusMatrixLogWeights PlatypusFrenkelMajorant
open scoped MatrixOrder ComplexOrder Matrix.Norms.Operator
noncomputable section
variable {α Y : Type} [Fintype α] [DecidableEq α] [Fintype Y] [DecidableEq Y] {n : ℕ}

theorem quadUnity (v : α → ℂ) : (quad 1 v).re=sqNorm v := by
  simp [quad,Matrix.one_apply,sqNorm,Complex.re_sum,Complex.mul_re,Complex.normSq_apply]

theorem isEffect {P : CMat α} (p : 0 ≤ P) (u : P ≤ 1) : Effect P := by
  intro v
  have h := quad_nonneg_psd (nonneg_iff_posSemidef.mp (sub_nonneg.mpr u)) v
  rw [quad_sub,Complex.sub_re,quadUnity,sub_nonneg] at h
  exact ⟨quad_nonneg_psd (nonneg_iff_posSemidef.mp p) v,h⟩

theorem effectDiag {P : CMat Y} (h : Effect P) (y : Y) :
    0 ≤ (P y y).re ∧ (P y y).re ≤ 1 := by
  simpa [quad,sqNorm,Pi.single_apply,Set.mem_Icc] using h (Pi.single y 1)

omit [DecidableEq α] in
theorem liftPair (M : Y → CMat α) (A : CMat α) (P : CMat Y) :
    pairing A (∑ y, (P y y).re • M y)=pairing (rd (fun y => born A (M y))) P := by
  rw [pairing_trace,pairing_trace]
  rw [Finset.mul_sum,trace_sum,Complex.re_sum]
  simp only [trace_smul,mul_smul_comm,rsmre]
  simp [rd,trace,diag_apply,Complex.re_sum,born,mul_comm]

theorem posBorn (A B : CMat α) (a : 0 ≤ A) (b : 0 ≤ B) : 0 ≤ born A B := by
  let S := CFC.sqrt A
  have s : star S=S := adjPos (CFC.sqrt_nonneg _)
  have t : S*S=A := CFC.sqrt_mul_sqrt_self _ a
  have h := (nonneg_iff_posSemidef.mp (star_left_conjugate_nonneg b S)).trace_nonneg
  rw [s,trace_mul_cycle,t] at h
  exact (Complex.nonneg_iff.mp h).1

theorem matrixDPI (A B : CMat α) (p : 0 ≤ A) (q : 0 ≤ B)
    (M : Y → CMat α) (m : ∀ y, 0 ≤ M y) (t : ∑ y, M y=1)
    (r : ℝ) (dom : A ≤ r • B) :
    ∑ y, klTerm (born A (M y)) (born B (M y)) ≤
    entropyDifference A B (nonneg_iff_posSemidef.mp p).isHermitian
      (nonneg_iff_posSemidef.mp q).isHermitian := by
  let x := fun y => born A (M y)
  let y := fun j => born B (M j)
  have a := rd_psd (show ∀ j, 0 ≤ x j from fun j => posBorn _ _ p (m j))
  have b := rd_psd (show ∀ j, 0 ≤ y j from fun j => posBorn _ _ q (m j))
  have d : rd x ≤ r • rd y := by
    have h (j) := posBorn _ _ (sub_nonneg.mpr dom) (m j)
    have le (j) : 0 ≤ r*y j-x j := by
      simpa only [x,y,born,sub_mul,smul_mul_assoc,trace_sub,trace_smul,Complex.sub_re,
        rsmre] using h j
    have z : r • rd y-rd x=rd (fun j => r*y j-x j) := by
      ext i j;by_cases e : i=j <;> simp [rd,e,Complex.real_smul]
    exact sub_nonneg.mp (z.symm ▸ nonneg_iff_posSemidef.mpr (rd_psd le))
  have h := relativeEntropy_postprocess (nonneg_iff_posSemidef.mp p)
    (nonneg_iff_posSemidef.mp q) a b (dominatedWeight _ _ p _ r dom)
    (dominatedWeight _ _ (nonneg_iff_posSemidef.mpr a) _ r d)
    (by rw [rd_trace,Complex.re_sum];simp only [x,born,Complex.ofReal_re,← Complex.re_sum,
          ← trace_sum,← Finset.mul_sum,t,mul_one])
    (by
      intro P hp
      refine ⟨∑ j, (P j j).re • M j,isEffect (sum_nonneg fun j _ =>
        smul_nonneg (effectDiag hp j).1 (m j)) ?_,liftPair _ _ _,liftPair _ _ _⟩
      apply le_trans _ t.le
      exact sum_le_sum fun j _ => by simpa using smul_le_smul_of_nonneg_right (effectDiag hp j).2 (m j))
  unfold entropyDifference at h
  rw [spectral_diagonal,spectral_diagonal,rd_trace_mul,rd_trace_mul,← sum_sub_distrib] at h
  simpa only [klTerm,entropyDifference,x,y,mul_sub,Function.comp_apply] using h
end
end RotationMemory
namespace RotationMemory
open Matrix Finset PlatypusFrenkelDPI PlatypusFrenkelEntropy PlatypusSpectralEffects
open PlatypusDiagonalFunctional PlatypusMatrixLogWeights PlatypusFrenkelMajorant
open scoped MatrixOrder ComplexOrder Matrix.Norms.Operator
noncomputable section
variable {α Y : Type} [Fintype α] [DecidableEq α] [Fintype Y] [DecidableEq Y] {n : ℕ}

omit [DecidableEq Y] in
theorem rawInfo (u : Fin n → Y → ℝ) (p : ∀ i j, 0 ≤ u i j) :
    information (fun i j => u i j/n) =
      (∑ i, ∑ j, klTerm (u i j) ((∑ k, u k j)/n))/n := by
  unfold information
  rw [sum_div]
  apply sum_congr rfl
  intro i _
  rw [sum_div]
  apply sum_congr rfl
  intro j _
  dsimp only
  rw [← sum_div]
  by_cases h : u i j=0
  · simp [klTerm,h]
  have t : 0 < (n:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt i.isLt
  have a : 0 < ∑ k, u k j :=
    (lt_of_le_of_ne (p i j) (Ne.symm h)).trans_le (single_le_sum (fun k _ => p k j) (mem_univ i))
  rw [klTerm,klTerm,Real.log_div h t.ne',Real.log_div (div_pos a t).ne' t.ne']
  ring

theorem avgBorn (X : Fin n → CMat α) (B : CMat α) :
    born (avgState X) B=(∑ i, born (X i) B)/n := by
  simp only [avgState,born,smul_mul_assoc,Finset.sum_mul,trace_smul,trace_sum,rsmre,Complex.re_sum,
    div_eq_inv_mul]

theorem holevo (X : Fin n → CMat α) (p : ∀ i, 0 ≤ X i)
    (M : Y → CMat α) (m : ∀ y, 0 ≤ M y) (t : ∑ y, M y=1) :
    information (measured X M) ≤ chi X p := by
  have a : measured X M=fun i j => born (X i) (M j)/n := by
    funext i j;unfold measured born;rw [trace_mul_comm]
  rw [a,rawInfo _ (fun i j => posBorn _ _ (p i) (m j)),chi]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
  apply sum_le_sum
  intro i _
  have b : X i ≤ (n:ℝ) • avgState X := by
    have hn : (n:ℝ)≠0 := by exact_mod_cast (Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt))
    rw [avgState,smul_inv_smul₀ hn]
    exact single_le_sum (fun k _ => p k) (mem_univ i)
  simpa only [avgBorn] using matrixDPI _ _ (p i) (avgPositive p) M m t _ b

theorem diagChi (u : Fin n → Y → ℝ) (p : ∀ i j, 0 ≤ u i j)
    (h : ∀ i, 0 ≤ rd (u i)) :
    chi (fun i => rd (u i)) h=information (fun i j => u i j/n) := by
  have a : avgState (fun i => rd (u i)) = rd (fun j => (∑ i, u i j)/n) := by
    ext j k
    by_cases e : j=k
    · subst k
      simp [avgState,rd,Matrix.sum_apply,Complex.real_smul,div_eq_inv_mul]
    simp [avgState,rd,Matrix.sum_apply,e]
  rw [rawInfo u p,chi]
  congr 1
  apply sum_congr rfl
  intro i _
  have eq (B : CMat Y) (b : B.IsHermitian) (e : B=rd (fun j => (∑ i, u i j)/n)) :
      entropyDifference (rd (u i)) B (rd_psd (p i)).isHermitian b =
      ∑ j, klTerm (u i j) ((∑ k, u k j)/n) := by
    subst B
    unfold entropyDifference
    rw [spectral_diagonal,spectral_diagonal,rd_trace_mul,rd_trace_mul,← sum_sub_distrib]
    simp only [klTerm,mul_sub,Function.comp_apply]
  exact eq _ _ a
end
end RotationMemory
namespace RotationMemory
open Matrix Finset PlatypusFrenkelDPI PlatypusFrenkelEntropy PlatypusSpectralEffects
open PlatypusDiagonalFunctional PlatypusMatrixLogWeights PlatypusFrenkelMajorant
open scoped MatrixOrder ComplexOrder Matrix.Norms.Operator
noncomputable section
variable {α Y : Type} [Fintype α] [DecidableEq α] [Fintype Y] [DecidableEq Y] {n : ℕ}

theorem optimumChi (hn : 0<n) (p : Joint n → ℝ) (hp : ∀ a, 0 ≤ p a) :
    ∃ h : ∀ i, 0 ≤ diagLoad p i, chi (diagLoad p) h = fineInfo p := by
  have pos (i S) : 0 ≤ conditional p i S := mul_nonneg (Nat.cast_nonneg n) (hp _)
  have h (i) : 0 ≤ diagLoad p i := nonneg_iff_posSemidef.mpr (rd_psd (pos i))
  refine ⟨h,(diagChi (conditional p) pos h).trans ?_⟩
  have a (i S) : conditional p i S/n=p (i,S.val) := by unfold conditional;field_simp
  simp only [information,a,fineInfo,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro i _
  exact sumActive p hp i (fun S => klTerm (p (i,S)) ((∑ j, p (j,S))/n))
    (by intro S z;simp [z,klTerm])

def HolevoBounds (n D : ℕ) (v z : ℝ) : Prop :=
  (∀ {α : Type} [Fintype α] [DecidableEq α] (X : Fin n → CMat α) (p : ∀ i, 0 ≤ X i)
    (M : Lab n → CMat α), (∀ y, 0 ≤ M y) → ∑ y, M y=1 →
    z ≤ information (measured X M) → z ≤ chi X p) ∧
  ∀ {L : Type} (g : L → Vec n ≃ₗᵢ[ℝ] Vec n) (o : Fin n),
    ∃ p, Fine (budgetOK n D) v p ∧ (active p).card ≤ D ∧
      Nonempty (Implementation g o p v) ∧ IsGreatest (readableCost p) z ∧
      ∃ h : ∀ i, 0 ≤ diagLoad p i, chi (diagLoad p) h=z

theorem bothValues {D : ℕ} {v : ℝ} (hv : 0 ≤ v) (below : D<2^(n/2))
    (feas : ∃ p, Fine (budgetOK n D) v p) :
    ForcedReadout n D v (listOpt n D v) ∧ HolevoBounds n D v (listOpt n D v) := by
  refine ⟨universalReadout below v,fun X p M m t k => k.trans (holevo X p M m t),?_⟩
  intro L g o
  have hn : 0<n := Nat.zero_lt_of_lt o.isLt
  obtain ⟨p,f,d,z,r⟩ := allVisibility g o hv feas
  obtain ⟨h,t⟩ := optimumChi hn p f.1
  have eq := (optimalRead hn p f.1).unique r
  exact ⟨p,f,d,z,r,h,t.trans eq⟩

open Filter Topology Real
theorem bothLimit (dim : ℕ → ℕ) (a v : ℝ)
    (ha : 0 < a) (hb : a < 2⁻¹) (hv : 0 ≤ v) (hv1 : v ≤ 1)
    (pos : ∀ᶠ n in atTop, 0 < dim n)
    (below : ∀ᶠ n in atTop, dim n < 2^(n/2))
    (rate : Tendsto (fun n => log (dim n) / (n:ℝ)) atTop (𝓝 (binEntropy a))) :
    (∀ᶠ n in atTop, ForcedReadout n (dim n) v (listOpt n (dim n) v) ∧
      HolevoBounds n (dim n) v (listOpt n (dim n) v)) ∧
    Tendsto (fun n => listOpt n (dim n) v / log 2) atTop
      (𝓝 (binaryCost a (max a (bias v)) / log 2)) := by
  obtain ⟨f,l⟩ := listLimit dim a v ha hb hv hv1 pos rate
  refine ⟨?_,l⟩
  filter_upwards [f,below] with m h d
  exact bothValues hv d h
end
end RotationMemory
namespace RotationMemory
open Rotation Matrix Finset
open scoped MatrixOrder ComplexOrder Matrix.Norms.Operator
noncomputable section
variable {α : Type} [Fintype α] [DecidableEq α]
variable {G : Type} [Group G] [TopologicalSpace G] [CompactSpace G] [T2Space G] [ContinuousMul G]

variable {H : Type} [Group H] [Fintype H] {n : ℕ} [PreconnectedSpace G]

theorem meanPositive (ρ : Fin n → Bool → CMat α) (pos : ∀ i s, 0 ≤ ρ i s) (i : Fin n) :
    0 ≤ meanLoad ρ i :=
  smul_nonneg (by simp : (0:ℂ) ≤ 1/2) (add_nonneg (pos i _) (pos i _))

theorem hardwareHolevo {W : Type} [Monoid W] (π : W →* G)
    (T : W →* Op (Mat α)) (dense : DenseRange π)
    (letters : Set W) (gen : Submonoid.closure letters = ⊤)
    (channels : ∀ w ∈ letters, HasKraus (T w))
    (hn : 3 ≤ n) (B : Mat α) (lo : -1 ≤ B) (hi : B ≤ 1)
    (ρ : Fin n → Bool → Mat α) (pos : ∀ i s, 0 ≤ ρ i s) (unit : ∀ i s, trace (ρ i s)=1)
    (ideal : Fin n → G → ℝ) (cont : ∀ i, Continuous (ideal i)) (v : ℝ)
    (word : ∀ w i s, |born (ρ i s) (T w B) - (if s then ideal i (π w) else -ideal i (π w))| ≤ 1-v)
    (e : H →* G) (χ : Fin n → H →* ℝ) (sq : ∀ i h, χ i h * χ i h = 1)
    (g : Fin n → G) (target : ∀ i h, ideal i (e h*g i)=χ i h)
    (D : ℕ) (budget : Fintype.card α ≤ D) (below : D < 2^(n/2))
    (pairs : PairGeometry e χ) (geom : Geometry pairs (makeFan pairs hn)) :
    ∃ M : Lab n → Mat α, (∀ S, 0 ≤ M S) ∧ ∑ S, M S=1 ∧
      listOpt n D v ≤ information (measured (meanLoad ρ) M) ∧
      information (measured (meanLoad ρ) M) ≤ chi (meanLoad ρ) (meanPositive ρ pos) := by
  obtain ⟨_,M,p,t,b⟩ := readoutLower π T dense letters gen channels hn B lo hi ρ pos unit ideal cont v
    word e χ sq g target D budget below pairs geom
  exact ⟨M,p,t,b,holevo _ _ M p t⟩
end
end RotationMemory
end

/- Missing -/
section
namespace RotationMemory
open Filter Topology Real
noncomputable section

def missing (n : ℕ) := 2^(n/2)-1

theorem missingBounds (n : ℕ) (h : 2 ≤ n) :
    2^(n/2-1) ≤ missing n ∧ missing n < 2^(n/2) := by
  unfold missing
  have t : 2^(n/2-1)*2=2^(n/2) := by
    rw [← pow_succ,Nat.sub_add_cancel (show 1 ≤ n/2 by omega)]
  have b : 0 < (2:ℕ)^(n/2-1) := by positivity
  omega

theorem missingRate :
    Tendsto (fun n => log (missing n) / (n:ℝ)) atTop (𝓝 (log 2/2)) := by
  have k : Tendsto (fun n : ℕ => log 2/2 - (2*log 2)/(n:ℝ)) atTop (𝓝 (log 2/2)) := by
    simpa using (tendsto_const_nhds (x:=log 2/2)).sub
      ((tendsto_const_nhds (x:=2*log 2)).div_atTop (tendsto_natCast_atTop_atTop (R:=ℝ)))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' k tendsto_const_nhds
  · filter_upwards [eventually_ge_atTop 2] with n h
    have nh : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
    have t := (missingBounds n h).1
    have b : 2^((n/2-1):ℕ) ≤ (missing n:ℝ) := by exact_mod_cast t
    have z := log_le_log (by positivity) b
    rw [log_pow] at z
    have q : (n:ℝ) ≤ 2*((n/2-1:ℕ):ℝ)+4 := by exact_mod_cast (show n ≤ 2*(n/2-1)+4 by omega)
    rw [sub_le_iff_le_add,← add_div,le_div_iff₀ nh]
    nlinarith only [mul_le_mul_of_nonneg_right q (log_pos (by norm_num : (1:ℝ)<2)).le,z]
  filter_upwards [eventually_ge_atTop 2] with n h
  have nh : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  obtain ⟨l,u⟩ := missingBounds n h
  have p : 0 < missing n := lt_of_lt_of_le (by positivity) l
  have b : (missing n:ℝ) ≤ 2^((n/2):ℕ) := by exact_mod_cast u.le
  have z := log_le_log (by positivity) b
  rw [log_pow] at z
  have q : 2*((n/2:ℕ):ℝ) ≤ (n:ℝ) := by exact_mod_cast (show 2*(n/2) ≤ n by omega)
  rw [div_le_iff₀ nh]
  nlinarith only [mul_le_mul_of_nonneg_right q (log_pos (by norm_num : (1:ℝ)<2)).le,z]
theorem missingLevel (a v : ℝ) (ha : 0 < a) (hb : a < 2⁻¹)
    (rate : binEntropy a=log 2/2) (hv : 0 ≤ v) (hv1 : v ≤ 1) :
    (∀ᶠ n in atTop, 0 < missing n ∧ missing n < 2^(n/2) ∧
      ∃ p, Fine (budgetOK n (missing n)) v p) ∧
    Tendsto (fun n => listOpt n (missing n) v / log 2) atTop
      (𝓝 (binaryCost a (max a (bias v)) / log 2)) := by
  have p : ∀ᶠ n in atTop, 0 < missing n := by
    filter_upwards [eventually_ge_atTop 2] with n h
    exact lt_of_lt_of_le (by positivity) (missingBounds n h).1
  obtain ⟨f,l⟩ := listLimit missing a v ha hb hv hv1 p (by rw [rate];exact missingRate)
  refine ⟨?_,l⟩
  filter_upwards [eventually_ge_atTop 2,p,f] with n h t u
  exact ⟨t,(missingBounds n h).2,u⟩
end
end RotationMemory
end

/- Endpoints -/
section
namespace RotationMemory
open Rotation Matrix Finset FreeMonoid
open scoped MatrixOrder ComplexOrder Matrix.Norms.Operator RealInnerProductSpace
noncomputable section
variable {α L : Type} [Fintype α] [DecidableEq α] {n : ℕ}

theorem axisEq (i : Fin n) : axis i = ax i := by
  ext j
  simp [axis,ax,frameR,eq_comm]

def forward (g : L → SO n) (l : L) : OGroup n := (g l).val.symm

theorem actionCat (g : L → OGroup n) (w v : List L) (x : SpaceR n) :
    action g (w ++ v) x = action g w (action g v x) := by
  induction w with
  | nil => rfl
  | cons l w ih => simp only [List.cons_append,action,ih]

theorem pullbackWord (g : L → SO n) (w : FreeMonoid L) (x : SpaceR n) :
    action (forward g) w.toList.reverse x = (lift g w).val.symm x := by
  induction w using FreeMonoid.inductionOn' generalizing x with
  | one => rw [map_one];rfl
  | of_mul l w ih =>
    rw [toList_of_mul,List.reverse_cons,actionCat,ih,map_mul,lift_eval_of]
    rfl

theorem sameResponse (g : L → SO n) (o i : Fin n) (w : FreeMonoid L) :
    (action (forward g) w.toList.reverse (axis i)) o = responseR o i (lift g w) := by
  rw [pullbackWord,← coord,axisEq,axisEq]
  unfold responseR
  rw [← (lift g w).val.inner_map_map,LinearIsometryEquiv.apply_symm_apply,real_inner_comm]

theorem generated (L : Type) : Submonoid.closure (Set.range (FreeMonoid.of : L → FreeMonoid L)) = ⊤ := by
  apply top_unique
  intro w _
  induction w using FreeMonoid.inductionOn' with
  | one => exact Submonoid.one_mem _
  | of_mul l w ih => exact Submonoid.mul_mem _ (Submonoid.subset_closure ⟨l,rfl⟩) (ih (by trivial))

theorem commonLower (g : L → SO n) (o : Fin n) (dense : DenseRange (lift g))
    (T : L → Op (Mat α)) (channels : ∀ l, HasKraus (T l))
    (hn : 3 ≤ n) (B : Mat α) (lo : -1 ≤ B) (hi : B ≤ 1)
    (ρ : Fin n → Bool → Mat α) (pos : ∀ i s, 0 ≤ ρ i s) (unit : ∀ i s, trace (ρ i s)=1)
    (v : ℝ) (word : ∀ (w : FreeMonoid L) i s, |born (ρ i s) (lift T w B) -
      (if s then responseR o i (lift g w) else -responseR o i (lift g w))| ≤ 1-v)
    (D : ℕ) (budget : Fintype.card α ≤ D) (below : D < 2^(n/2)) :
    ∃ M : Lab n → Mat α, (∀ S, 0 ≤ M S) ∧ ∑ S, M S=1 ∧
      listOpt n D v ≤ information (measured (meanLoad ρ) M) ∧
      information (measured (meanLoad ρ) M) ≤ chi (meanLoad ρ) (meanPositive ρ pos) := by
  have : CompactSpace (SO n) := (topoR hn).1
  have : PreconnectedSpace (SO n) := (topoR hn).2
  obtain ⟨k,t⟩ := targetR o
  refine hardwareHolevo (lift g) (lift T) dense _ (generated L) ?_ hn B lo hi ρ pos unit
    (responseR o) (responseCont o) v word (signR n).subtype characterR ?_ k t D budget below
    pairR (geometryR hn)
  · rintro _ ⟨l,rfl⟩;exact channels l
  intro i h
  change coordR i h * coordR i h = 1
  unfold coordR
  split <;> simp

theorem commonUpper (g : L → SO n) (o : Fin n) (D : ℕ) (v : ℝ)
    (hv : 0 ≤ v) (below : D < 2^(n/2)) (feas : ∃ p, Fine (budgetOK n D) v p) :
    ∃ p, Fine (budgetOK n D) v p ∧ (active p).card ≤ D ∧
      IsGreatest (readableCost p) (listOpt n D v) ∧
      (∃ h : ∀ i, 0 ≤ diagLoad p i, chi (diagLoad p) h=listOpt n D v) ∧
      ∃ u : Implementation (forward g) o p v, ∀ (w : FreeMonoid L) i (s : ℝ), |s|=1 →
        trace (runU u.U w.toList.reverse * u.ρ i s * star (runU u.U w.toList.reverse) * u.B)
          = ((s*v*responseR o i (lift g w):ℝ):ℂ) := by
  obtain ⟨p,f,d,⟨u⟩,r,h⟩ := (bothValues hv below feas).2.2 (forward g) o
  refine ⟨p,f,d,r,h,u,fun w i s hs => ?_⟩
  rw [(u.answers i s hs).2.2,sameResponse]

open Real Filter Topology
theorem entropyRoot :
    ∃! a : ℝ, 0<a ∧ a<2⁻¹ ∧ binEntropy a = log 2/2 := by
  have h := log_pos (by norm_num : (1:ℝ)<2)
  obtain ⟨a,⟨ha,hb⟩,e⟩ := intermediate_value_Icc (by norm_num : (0:ℝ) ≤ 2⁻¹)
    binEntropy_continuous.continuousOn (show log 2/2 ∈ Set.Icc (binEntropy 0) (binEntropy 2⁻¹) by
      rw [binEntropy_zero,binEntropy_two_inv];constructor <;> linarith)
  have l : 0 < a := ha.lt_of_ne (by intro q;rw [← q,binEntropy_zero] at e;linarith)
  have r : a < 2⁻¹ := hb.lt_of_ne (by intro q;rw [q,binEntropy_two_inv] at e;linarith)
  refine ⟨a,⟨l,r,e⟩,fun b t => ?_⟩
  exact binEntropy_strictMonoOn.injOn ⟨t.1.le,t.2.1.le⟩ ⟨ha,hb⟩ (t.2.2.trans e.symm)

theorem missingBoth :
    ∃ a : ℝ, 0<a ∧ a<2⁻¹ ∧ binEntropy a=log 2/2 ∧
    ∀ v : ℝ, 0 ≤ v → v ≤ 1 →
    (∀ᶠ n in atTop, ForcedReadout n (missing n) v (listOpt n (missing n) v) ∧
      HolevoBounds n (missing n) v (listOpt n (missing n) v)) ∧
    Tendsto (fun n => listOpt n (missing n) v / log 2) atTop
      (𝓝 (binaryCost a (max a (bias v)) / log 2)) := by
  obtain ⟨a,⟨ha,hb,r⟩,_⟩ := entropyRoot
  refine ⟨a,ha,hb,r,fun v l u => ?_⟩
  have p := (missingLevel a v ha hb r l u).1
  exact bothLimit missing a v ha hb l u (p.mono fun _ h => h.1)
    (p.mono fun _ h => h.2.1) (by rw [r];exact missingRate)
end
end RotationMemory

namespace RotationMemory
open Matrix Finset HorizonProof
open scoped MatrixOrder ComplexOrder Matrix.Norms.Operator
noncomputable section

theorem spinCap (m i : ℕ) (s : ℝ) (h : |s|=1) :
    spinLoad m i s ≤ (2/(2:ℝ)^(m/2)) • (1 : CMat (Lab (m/2))) := by
  have eq : spinLoad m i 1 + spinLoad m i (-1) =
      (2/(2:ℝ)^(m/2)) • (1 : CMat (Lab (m/2))) := by
    rw [spinMid,smul_smul]
    apply Matrix.ext
    intro a b
    simp [Complex.real_smul,div_eq_mul_inv]
  rw [← eq]
  have q : s=1 ∨ s= -1 := by
    rcases le_total 0 s with e|e
    · left; rwa [abs_of_nonneg e] at h
    right;rw [abs_of_nonpos e] at h;linarith
  rcases q with rfl|rfl
  · exact le_add_of_nonneg_right (spinPos _ _ _ (by norm_num))
  exact le_add_of_nonneg_left (spinPos _ _ _ (by norm_num))

theorem trajectoryCap (m i : ℕ) (s : ℝ) (h : |s|=1) (w : List ℕ) :
    0 ≤ runU (pulse m) w * spinLoad m i s * star (runU (pulse m) w) ∧
    runU (pulse m) w * spinLoad m i s * star (runU (pulse m) w) ≤
      (2/(2:ℝ)^(m/2)) • (1 : CMat (Lab (m/2))) := by
  refine ⟨star_right_conjugate_nonneg (spinPos m i s h) _,?_⟩
  refine (star_right_conjugate_le_conjugate (spinCap m i s h) _).trans ?_
  rw [mul_smul_comm,smul_mul_assoc,mul_one,mul_eq_one_comm.mp (sweepUnit m w)]
end
end RotationMemory

namespace RotationMemory
open Rotation Matrix Finset FreeMonoid
open scoped MatrixOrder ComplexOrder Matrix.Norms.Operator RealInnerProductSpace
noncomputable section
variable {α L : Type} [Fintype α] [DecidableEq α] {n : ℕ}

def conjugateR (U : Mat α) : Op (Mat α) :=
  (LinearMap.mulLeft ℝ (star U) ∘ₗ LinearMap.mulRight ℝ U).toContinuousLinearMap

theorem conjugateR_apply (U B : Mat α) :
    conjugateR U B = star U * B * U := (mul_assoc _ _ _).symm

theorem conjKraus (U : Mat α) (u : star U*U=1) : HasKraus (conjugateR U) := by
  refine ⟨Unit,inferInstance,fun _ => U,fun x => ?_,?_⟩ <;> simp [conjugateR_apply,u]

theorem runCat (U : L → CMat α) (w z : List L) :
    runU U (w++z) = runU U w * runU U z := by
  induction w with
  | nil => simp [runU]
  | cons l w ih => rw [List.cons_append,runU,ih,runU,mul_assoc]

theorem liftConj (U : L → Mat α) (B : Mat α) (w : FreeMonoid L) :
    lift (fun l => conjugateR (U l)) w B =
      star (runU U w.toList.reverse)*B*runU U w.toList.reverse := by
  induction w using FreeMonoid.inductionOn' with
  | one => simp [runU]
  | of_mul l w ih =>
    rw [toList_of_mul,List.reverse_cons,runCat,map_mul,lift_eval_of]
    change conjugateR (U l) (lift (fun j => conjugateR (U j)) w B) = _
    rw [conjugateR_apply,ih,star_mul]
    simp only [runU,mul_one,mul_assoc]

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

variable {g : L → SO n} {o : Fin n} {D : ℕ} {v : ℝ}
theorem responseBound (o i : Fin n) (x : SO n) : |responseR o i x| ≤ 1 := by
  unfold responseR
  simpa only [x.val.norm_map,axNorm,one_mul] using abs_real_inner_le_norm (ax i) (x.val (ax o))

theorem implementTest (p : Joint n → ℝ) (u : Implementation (forward g) o p v)
    (d : (active p).card ≤ D) (hv : v ≤ 1) :
    ∃ F : Tested g o D v ↥(active p), meanLoad F.ρ = diagLoad p := by
  let ρ := fun i (s : Bool) => u.ρ i (if s then 1 else -1)
  have h (s : Bool) : |(if s then 1 else -1:ℝ)|=1 := by cases s <;> norm_num
  have k (l : L) : star (u.U l)*u.U l=1 := by simpa [runU] using u.unitary [l]
  refine ⟨⟨fun l => conjugateR (u.U l),fun l => conjKraus _ (k l),u.B,u.detector.1,u.detector.2,
    ρ,fun i s => (u.answers i _ (h s)).1,fun i s => (u.answers i _ (h s)).2.1,
    by simpa using d,?_⟩,?_⟩
  · intro w i s
    have eq := (u.answers i _ (h s)).2.2 w.toList.reverse
    simp only [sameResponse,mul_assoc] at eq
    rw [trace_mul_comm] at eq
    unfold born ρ
    rw [liftConj]
    simp only [mul_assoc] at eq ⊢
    rw [eq,Complex.ofReal_re]
    have b := mul_le_mul_of_nonneg_left (responseBound o i (lift g w)) (sub_nonneg.mpr hv)
    rw [mul_one] at b
    cases s
    · simp only [Bool.false_eq_true,↓reduceIte,neg_mul,one_mul]
      rw [show -(v*responseR o i (lift g w)) - -responseR o i (lift g w) =
          (1-v)*responseR o i (lift g w) by ring,abs_mul,abs_of_nonneg (sub_nonneg.mpr hv)]
      exact b
    simp only [↓reduceIte,one_mul]
    rw [show v * responseR o i (lift g w) - responseR o i (lift g w) =
        -((1-v)*responseR o i (lift g w)) by ring,abs_neg,abs_mul,abs_of_nonneg (sub_nonneg.mpr hv)]
    exact b
  funext i
  change (1/2:ℂ) • (u.ρ i 1 + u.ρ i (-1)) = _
  rw [u.midpoint,smul_smul,show (1/2:ℂ)*2=1 by norm_num,one_smul]

def infoCaps (g : L → SO n) (o : Fin n) (D : ℕ) (v : ℝ) : Set ℝ :=
  {z | ∃ (α : Type) (_ : Fintype α) (_ : DecidableEq α) (F : Tested g o D v α),
    ∀ (Y : Type) (_ : Fintype Y) (_ : DecidableEq Y) (M : Y → Mat α),
      (∀ y, 0 ≤ M y) → ∑ y, M y=1 → information (measured (meanLoad F.ρ) M) ≤ z}

def chiValues (g : L → SO n) (o : Fin n) (D : ℕ) (v : ℝ) : Set ℝ :=
  {z | ∃ (α : Type) (_ : Fintype α) (_ : DecidableEq α) (F : Tested g o D v α),
    chi (meanLoad F.ρ) (meanPositive F.ρ F.pos) = z}

theorem exactBoth (hn : 3 ≤ n) (g : L → SO n) (o : Fin n) (dense : DenseRange (lift g))
    (hv : 0 ≤ v) (hv1 : v ≤ 1) (below : D < 2^(n/2)) (feas : ∃ p, Fine (budgetOK n D) v p) :
    IsLeast (infoCaps g o D v) (listOpt n D v) ∧ IsLeast (chiValues g o D v) (listOpt n D v) := by
  obtain ⟨p,_,d,_,⟨h,t⟩,u,_⟩ := commonUpper g o D v hv below feas
  obtain ⟨F,e⟩ := implementTest p u d hv1
  have val : chi (meanLoad F.ρ) (meanPositive F.ρ F.pos) = listOpt n D v := by
    have changeState (X Y : Fin n → Mat ↥(active p)) (x : ∀ i,0 ≤ X i)
        (y : ∀ i, 0 ≤ Y i) (r : X=Y) : chi X x = chi Y y := by subst Y; rfl
    exact (changeState _ _ _ h e).trans t
  refine ⟨⟨⟨_,_,_,F,?_⟩,?_⟩,⟨⟨_,_,_,F,val⟩,?_⟩⟩
  · intro Y _ _ M m s
    exact (holevo _ (meanPositive F.ρ F.pos) M m s).trans val.le
  · rintro _ ⟨β,_,_,Z,b⟩
    obtain ⟨M,m,s,l,_⟩ := commonLower g o dense Z.T Z.channels hn Z.B Z.lo Z.hi Z.ρ Z.pos Z.unit
      v Z.word D Z.budget below
    exact l.trans (b (Lab n) inferInstance inferInstance M m s)
  rintro _ ⟨β,_,_,Z,rfl⟩
  obtain ⟨_,_,_,l,r⟩ := commonLower g o dense Z.T Z.channels hn Z.B Z.lo Z.hi Z.ρ Z.pos Z.unit
    v Z.word D Z.budget below
  exact l.trans r
end
end RotationMemory

namespace RotationMemory
open Real Filter Topology FreeMonoid
noncomputable section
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
  obtain ⟨f,t⟩ := listLimit dim a v ha hb l r pos rate
  refine ⟨?_,t⟩
  filter_upwards [eventually_ge_atTop 3,below,f] with n h d k
  exact fun _ g o hd => exactBoth h g o hd l r d k

theorem positiveCost {a : ℝ} (ha : 0<a) (hb : a<2⁻¹) :
    0 < binaryCost a (max a (bias 1)) / log 2 := by
  have b : 0 < 1-a := by linarith
  have k := log_lt_log (mul_pos ha b)
    (show a*(1-a)<2⁻¹*2⁻¹ by nlinarith [sq_pos_of_pos (sub_pos.mpr hb)])
  rw [log_mul ha.ne' b.ne',log_mul (by norm_num : (2:ℝ)⁻¹≠0) (by norm_num)] at k
  rw [show bias 1=2⁻¹ by norm_num [bias],max_eq_right hb.le]
  unfold binaryCost rowCost klTerm
  rw [show (1:ℝ)-2⁻¹=2⁻¹ by norm_num,show (2:ℝ)⁻¹+2⁻¹=1 by norm_num,one_mul,one_mul]
  exact div_pos (by linarith) (log_pos (by norm_num))

theorem missingJump :
    ∃ a : ℝ, 0<a ∧ a<2⁻¹ ∧ binEntropy a = log 2/2 ∧
    0 < binaryCost a (max a (bias 1)) / log 2 ∧
    (∀ᶠ n in atTop, ∀ (L : Type) (g : L → SO n) (o : Fin n), DenseRange (lift g) →
      IsLeast (infoCaps g o (missing n) 1) (listOpt n (missing n) 1) ∧
      IsLeast (chiValues g o (missing n) 1) (listOpt n (missing n) 1)) ∧
    Tendsto (fun n => listOpt n (missing n) 1 / log 2) atTop
      (𝓝 (binaryCost a (max a (bias 1)) / log 2)) := by
  obtain ⟨a,⟨ha,hb,e⟩,_⟩ := entropyRoot
  have f := (missingLevel a 1 ha hb e zero_le_one le_rfl).1
  exact ⟨a,ha,hb,e,positiveCost ha hb,actualLimit 1 zero_le_one le_rfl missing a ha hb
    (f.mono fun _ h => h.1) (f.mono fun _ h => h.2.1) (by rw [e];exact missingRate)⟩
end
end RotationMemory
end

/- JointBridge -/
section
namespace RotationMemory
open Finset Real
noncomputable section
variable {n D : ℕ} {v : ℝ} {L : Finset ℕ}

def coveredBy (p : Joint n → ℝ) (L : Finset ℕ) :=
  ∀ i S, p (i,S) ≠ 0 → S.card ∈ L

theorem costOfCover (p : Joint n → ℝ) (h : coveredBy p L) (low : L ∈ lowSupports n D) :
    budgetOK n D (groupMass tag p) := by
  classical
  obtain ⟨a,b⟩ := mem_filter.mp low
  unfold affordable at a
  obtain ⟨sub,c,_⟩ := mem_filter.mp a
  have k (j) (hj : levelMass (groupMass tag p) j ≠ 0) : j ∈ L := by
    contrapose hj
    rw [layerMass]
    apply sum_eq_zero
    intro S _
    split
    next e =>
      apply sum_eq_zero
      intro i _
      exact by_contra fun z => hj (e ▸ h i S z)
    rfl
  refine ⟨fun j _ hj => b j (k j hj),le_trans ?_ c⟩
  rw [← sum_filter_of_ne (s:=range (n+1)) (p:=fun j => j ∈ L) (f:=fun j =>
    if levelMass (groupMass tag p) j = 0 then 0 else n.choose j)
    (by intro j _ hj; exact k j (by intro e; simp [e] at hj))]
  have e : (range (n+1)).filter (fun j => j ∈ L) = L := by
    ext j
    exact mem_filter.trans ⟨And.right,fun hj => ⟨mem_powerset.mp sub hj,hj⟩⟩
  rw [e]
  apply sum_le_sum
  intro j _
  split <;> simp

theorem findCover (p : Joint n → ℝ) (h : Fine (budgetOK n D) v p) :
    ∃ K : Finset ℕ, coveredBy p K ∧ K ⊆ range (n+1) ∧
      (∑ j ∈ K, n.choose j) ≤ D ∧ ∀ j ∈ K, 2*j < n := by
  classical
  let K := (range (n+1)).filter fun j => levelMass (groupMass tag p) j ≠ 0
  obtain ⟨hp,_,_,l,b⟩ := h
  refine ⟨K,?_,filter_subset _ _,?_,?_⟩
  · intro i S nz
    have bound : S.card ≤ n := by simpa using card_le_univ S
    refine mem_filter.mpr ⟨mem_range.mpr (by omega),?_⟩
    rw [layerMass]
    apply ne_of_gt
    apply sum_pos'
    · intro A _
      split
      · exact sum_nonneg fun j _ => hp _
      exact le_rfl
    refine ⟨S,mem_univ _,?_⟩
    rw [ite_eq_left rfl]
    exact sum_pos' (fun j _ => hp _) ⟨i,mem_univ _,lt_of_le_of_ne (hp _) (Ne.symm nz)⟩
  · unfold K
    rw [sum_filter]
    simpa only [ne_eq,ite_not] using b
  · intro j hj
    obtain ⟨a,c⟩ := mem_filter.mp hj
    exact l j (Nat.le_of_lt_succ (mem_range.mp a)) c

theorem maskedScore (p : Joint n → ℝ) (h : coveredBy p L) (i : Fin n) :
    (layers n L).score (fun S => √(p (i,S))) i = axisGain p i := by
  unfold Graph.score axisGain
  apply sum_congr rfl
  intro S _
  change (if S.card ∈ L ∧ (bitFlip i S).card ∈ L then (1:ℝ) else 0) * √(p (i,S)) *
    √(p (i,bitFlip i S)) = √(p (i,S))*√(p (i,bitFlip i S))
  by_cases a : p (i,S) = 0
  · simp [a]
  by_cases b : p (i,bitFlip i S) = 0
  · simp [b]
  simp [h i S a,h i _ b]

theorem linkedCover (hn : 0 < n) (hv : 0 < v) (p : Joint n → ℝ)
    (h : Fine (budgetOK n D) v p) : ∃ K ∈ lowSupports n D, coveredBy p K := by
  classical
  obtain ⟨K,c,s,b,l⟩ := findCover p h
  refine ⟨K,mem_filter.mpr ⟨?_,l⟩,c⟩
  unfold affordable
  refine mem_filter.mpr ⟨mem_powerset.mpr s,b,?_⟩
  let i : Fin n := ⟨0,hn⟩
  by_contra no
  have z : (layers n K).score (fun S => √(p (i,S))) i = 0 := by
    unfold Graph.score
    apply sum_eq_zero
    intro S _
    have t : ¬(S.card ∈ K ∧ (bitFlip i S).card ∈ K) := fun e => no ⟨i,S,e⟩
    simp [layers,t]
  rw [maskedScore p c] at z
  exact (div_pos hv (by positivity : (0:ℝ)<n)).not_ge ((h.2.2.1 i).trans_eq z)

theorem jointUnit (hn : 0 < n) (p : Joint n → ℝ)
    (row : ∀ i, ∑ S, p (i,S) = 1/(n:ℝ)) : ∑ a, p a = 1 := by
  rw [Fintype.sum_prod_type]
  simp [row,show (n:ℝ) ≠ 0 by positivity]

theorem costUnits (hn : 0 < n) (p : Joint n → ℝ) (hp : ∀ a, 0 ≤ p a)
    (row : ∀ i, ∑ S, p (i,S) = 1/(n:ℝ)) (q : Finset (Fin n) → ℝ)
    (m : ∀ S, ∑ i, p (i,S) = q S) :
    fineInfo p / log 2 = bits (fun i S => p (i,S)) q := by
  have a (i S) : klTerm (p (i,S)) (productMass p (i,S)) =
      p (i,S)*log n - p (i,S)*(log (q S)-log (p (i,S))) := by
    by_cases h : p (i,S) = 0
    · simp [h,klTerm]
    have nz : q S ≠ 0 := by
      rw [← m]
      exact (sum_pos' (fun j _ => hp (j,S)) ⟨i,mem_univ _,lt_of_le_of_ne (hp _) (Ne.symm h)⟩).ne'
    unfold klTerm productMass
    rw [m,log_div nz (by positivity)]
    ring
  unfold bits fineInfo cond
  rw [Fintype.sum_prod_type,sum_comm]
  simp_rw [a,sum_sub_distrib,← sum_mul]
  have u := jointUnit hn p row
  rw [Fintype.sum_prod_type,sum_comm] at u
  rw [u,one_mul]

theorem costsMatch (hn : 0 < n) (z : ℝ) :
    (∃ L ∈ lowSupports n D, z ∈ exactCosts n L) ↔
    ∃ p, Fine (budgetOK n D) 1 p ∧ fineInfo p / log 2 = z := by
  constructor
  · rintro ⟨K,k,P,q,h,b,rfl⟩
    let p : Joint n → ℝ := fun a => P a.1 a.2
    have binary : ∀ i S, (layers n K).a i S = 0 ∨ (layers n K).a i S = 1 := by
      intro i S
      simp only [layers]
      split <;> simp
    have walk := (exactIffWalk _ binary P q).mp h
    have c : coveredBy p K := by
      intro i S nz
      have f := walk.support i S nz
      by_contra miss
      simp [layers,miss] at f
    have row (i) : ∑ S, p (i,S) = 1/(n:ℝ) := by
      have u : (∑ j, ∑ S, P j S) = 1 := by
        rw [sum_comm]
        simp_rw [walk.marg,walk.mass]
      have e : (∑ j, ∑ S, P j S) = (n:ℝ)*(∑ S, P i S) :=
        (sum_congr rfl (fun j _ => b j i)).trans (by simp)
      rw [e] at u
      rw [eq_div_iff (by positivity),mul_comm]
      exact u
    refine ⟨p,⟨fun a => walk.pos _ _,row,?_,costOfCover p c k⟩,
      costUnits hn p (fun _ => walk.pos _ _) row q walk.marg⟩
    intro i
    rw [← row i,← maskedScore p c i]
    exact h.2.2.2 i
  · rintro ⟨p,h,rfl⟩
    obtain ⟨K,k,c⟩ := linkedCover hn zero_lt_one p h
    obtain ⟨hp,row,g,_⟩ := h
    let q := fun S => ∑ i, p (i,S)
    refine ⟨K,k,fun i S => p (i,S),q,⟨fun i S => hp _,?_,fun _ => rfl,?_⟩,
      fun i j => (row i).trans (row j).symm,costUnits hn p hp row q (fun _ => rfl)⟩
    · unfold q
      rw [sum_comm,← Fintype.sum_prod_type]
      exact jointUnit hn p row
    · intro i
      rw [row,maskedScore p c]
      exact g i

theorem fullCost (hn : 0 < n) (r : ℝ)
    (best : IsLeast {b | ∃ K ∈ lowSupports n D, b ∈ exactCosts n K} (log ((n:ℝ)/r) / log 2)) :
    (∃ p, Fine (budgetOK n D) 1 p) ∧ listOpt n D 1 = log ((n:ℝ)/r) := by
  obtain ⟨p,hp,eq⟩ := (costsMatch hn _).mp best.1
  have pos : 0 < log 2 := log_pos (by norm_num)
  have e := (div_left_inj₀ pos.ne').mp eq
  refine ⟨⟨p,hp⟩,IsLeast.csInf_eq ?_⟩
  refine ⟨⟨p,hp,e.symm⟩,?_⟩
  rintro _ ⟨x,hx,rfl⟩
  exact (div_le_div_iff_of_pos_right pos).mp (best.2 ((costsMatch hn _).mpr ⟨x,hx,rfl⟩))

theorem strictTerm (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (ac : y = 0 → x = 0)
    (ne : x ≠ y) : x-y < klTerm x y := by
  rcases hx.eq_or_lt with h|h
  · subst x
    simp [klTerm,lt_of_le_of_ne hy ne]
  have p := hy.lt_of_ne (fun z => h.ne' (ac z.symm))
  have a := mul_lt_mul_of_pos_right
    (log_lt_sub_one_of_pos (div_pos p h) (fun e => ne ((div_eq_one_iff_eq h.ne').mp e).symm)) h
  rw [log_div p.ne' h.ne',sub_mul,sub_mul,div_mul_cancel₀ _ h.ne'] at a
  unfold klTerm
  linarith

theorem independentLaw (hn : 0 < n) (p : Joint n → ℝ) (hp : ∀ a, 0 ≤ p a)
    (row : ∀ i, ∑ S, p (i,S) = 1/(n:ℝ)) :
    0 ≤ fineInfo p ∧ (fineInfo p ≤ 0 → p = productMass p) := by
  let q := productMass p
  have mass : ∑ a, q a = 1 := by
    have e := jointUnit hn p row
    rw [Fintype.sum_prod_type,sum_comm] at e
    unfold q productMass
    rw [Fintype.sum_prod_type,sum_comm]
    simp [mul_div_cancel₀ _ (by positivity : (n:ℝ) ≠ 0),e]
  let f := fun a => klTerm (p a) (q a) - (p a - q a)
  have z (a) (ne : p a ≠ q a) : 0 < f a :=
    sub_pos.mpr (strictTerm _ _ (hp a) (positiveQ hn p hp a).1 (positiveQ hn p hp a).2 ne)
  have nn (a) : 0 ≤ f a := by
    by_cases h : p a = q a
    · simp [f,klTerm,h]
    exact (z a h).le
  have eq : ∑ a, f a = fineInfo p := by
    unfold f
    rw [sum_sub_distrib,sum_sub_distrib,jointUnit hn p row,mass,sub_self,sub_zero]
    rfl
  refine ⟨(sum_nonneg fun a _ => nn a).trans_eq eq,fun h => ?_⟩
  funext a
  by_contra bad
  exact (sum_pos' (fun b _ => nn b) ⟨a,mem_univ _,z a bad⟩).not_ge (eq.trans_le h)

theorem privateBound (hn : 0 < n) (hv : 0 < v) (p : Joint n → ℝ)
    (h : Fine (budgetOK n D) v p) (z : fineInfo p ≤ 0) :
    ∃ K ∈ lowSupports n D, (layers n K).feasible v := by
  obtain ⟨K,k,c⟩ := linkedCover hn hv p h
  obtain ⟨hp,row,g,_⟩ := h
  have e := (independentLaw hn p hp row).2 z
  let q := fun S => ∑ i, p (i,S)
  have qn (S) : 0 ≤ q S := sum_nonneg fun i _ => hp _
  have m : ∑ S, q S = 1 := by
    have a := jointUnit hn p row
    rw [Fintype.sum_prod_type,sum_comm] at a
    exact a
  refine ⟨K,k,fun S => √(q S),fun S => sqrt_nonneg _,by simp_rw [sq_sqrt (qn _),m],?_⟩
  intro i
  have a := g i
  rw [← maskedScore p c] at a
  have f (S) : p (i,S) = q S / n := congrFun e (i,S)
  apply (div_le_div_iff_of_pos_right (by positivity : (0:ℝ) < n)).mp
  apply a.trans_eq
  unfold Graph.score
  rw [sum_div]
  apply sum_congr rfl
  intro S _
  simp only [f,sqrt_div (qn _)]
  rw [← mul_div_assoc ((layers n K).a i S),div_mul_div_comm,← sq,sq_sqrt (by positivity)]

theorem privateLaw (hn : 0 < n) (k : L ∈ lowSupports n D) (r : ℝ) (hr : 0 < r)
    (top : IsGreatest (energy (layers n L) '' spherePlus _) r) :
    (∃ p, Fine (budgetOK n D) (r/n) p) ∧ listOpt n D (r/n) = 0 ∧ r/n ≤ 1 := by
  let G := layers n L
  obtain ⟨w,hw,mx,uniq⟩ := uniqueTop G
  obtain ⟨u,hu,e⟩ := top.1
  have t (x) (hx : x ∈ spherePlus (Finset (Fin n))) : energy G x ≤ r := top.2 ⟨x,hx,rfl⟩
  have ew : energy G w = r := le_antisymm (t _ hw) (e.symm.trans_le (mx _ hu))
  have eig := topEigen G w hw r hr ew t
  have bal (i j) : G.score w i = G.score w j := by
    obtain ⟨σ,h⟩ := layersSym (n:=n) L i j
    have p : w ∘ σ ∈ spherePlus _ :=
      ⟨fun a => hw.1 _,(Equiv.sum_comp σ (fun a => w a ^ 2)).trans hw.2⟩
    have f := uniq _ p (h w).1 (Equiv.sum_comp σ w)
    exact (congrArg (fun x => G.score x i) f).symm.trans (h w).2
  have np : (0:ℝ) < n := by positivity
  have sc (i) : G.score w i = r/n := by
    rw [eq_div_iff np.ne',mul_comm,← ew]
    unfold energy
    exact ((sum_congr rfl (fun j _ => bal j i)).trans (by simp)).symm
  let p := fun a : Joint n => w a.2 ^ 2 / (n:ℝ)
  have c : coveredBy p L := by
    intro i S nz
    by_contra miss
    have z : applyA G w S = 0 := by simp [applyA,G,layers,miss]
    rw [eig] at z
    have b := (mul_eq_zero.mp z).resolve_left hr.ne'
    exact nz (by simp [p,b])
  have row (i) : ∑ S, p (i,S) = 1/(n:ℝ) := by
    unfold p
    rw [← sum_div,hw.2]
  have hp : Fine (budgetOK n D) (r/n) p := by
    refine ⟨fun a => div_nonneg (sq_nonneg _) np.le,row,?_,costOfCover p c k⟩
    intro i
    rw [← maskedScore p c,← sc i]
    change G.score w i / n ≤ G.score (fun S => √(w S ^ 2 / (n:ℝ))) i
    unfold Graph.score
    rw [sum_div]
    apply le_of_eq
    apply sum_congr rfl
    intro S _
    dsimp only
    rw [sqrt_div (sq_nonneg _),sqrt_div (sq_nonneg _),sqrt_sq (hw.1 _),sqrt_sq (hw.1 _),
      ← mul_div_assoc (G.a i S),div_mul_div_comm,← sq,sq_sqrt np.le]
  have z : fineInfo p = 0 := by
    have a (x) : productMass p x = p x := by
      simp [productMass,p,np.ne']
    simp [fineInfo,klTerm,a]
  have f : ∃ x, Fine (budgetOK n D) (r/n) x := ⟨p,hp⟩
  have opt : listOpt n D (r/n) = 0 := by
    refine IsLeast.csInf_eq ⟨⟨p,hp,z.symm⟩,?_⟩
    rintro _ ⟨x,hx,rfl⟩
    exact (independentLaw hn x hx.1 hx.2.1).1
  refine ⟨f,opt,?_⟩
  let i : Fin n := ⟨0,hn⟩
  rw [← sc i]
  have a : (∑ S, w (G.t i S)^2) = 1 := (Equiv.sum_comp (G.t i) (fun S => w S^2)).trans hw.2
  calc
    _ ≤ ∑ S, (w S ^ 2 + w (G.t i S)^2)/2 := by
      apply sum_le_sum
      intro S _
      have b : G.a i S ≤ 1 := by simp only [G,layers]; split <;> norm_num
      nlinarith only [sq_nonneg (w S-w (G.t i S)),
        mul_le_mul_of_nonneg_right b (mul_nonneg (hw.1 S) (hw.1 (G.t i S)))]
    _ = 1 := by rw [← sum_div,sum_add_distrib,hw.2,a]; norm_num
end
end RotationMemory

namespace RotationMemory
open Rotation Real FreeMonoid
noncomputable section
variable {A α : Type} [Fintype α] [DecidableEq α] {n D : ℕ} {v : ℝ}

theorem testedFeasible (hn : 3 ≤ n) (g : A → SO n) (o : Fin n)
    (dense : DenseRange (lift g)) (below : D < 2^(n/2)) (F : Tested g o D v α) :
    ∃ p, Fine (budgetOK n D) v p := by
  have np : 0 < n := by omega
  obtain ⟨_,_,_,s,_⟩ := concreteShell o (lift g) (lift F.T) dense _ (generated A)
    (by rintro _ ⟨l,rfl⟩; exact F.channels l) hn F.B F.lo F.hi F.ρ F.pos F.unit v F.word
    (F.budget.trans_lt below)
  obtain ⟨p,⟨a,b,c,d,e⟩,_⟩ := (programIff np _ _ s.cost).mpr ⟨s,le_rfl⟩
  exact ⟨p,a,b,c,d,e.trans F.budget⟩

theorem hardwareSpectral (hn : 3 ≤ n) (hd : n+1 ≤ D) (below : D < 2^(n/2))
    (g : A → SO n) (o : Fin n) (dense : DenseRange (lift g)) :
    ∃ L ∈ lowSupports n D, ∃ r : ℝ, 0 < r ∧
      IsGreatest (energy (layers n L) '' spherePlus _) r ∧
      IsGreatest {v | 0 ≤ v ∧ v ≤ 1 ∧ 0 ∈ infoCaps g o D v} (r/n) ∧
      IsGreatest {v | 0 ≤ v ∧ v ≤ 1 ∧ 0 ∈ chiValues g o D v} (r/n) ∧
      IsLeast (infoCaps g o D 1) (log ((n:ℝ)/r)) ∧
      IsLeast (chiValues g o D 1) (log ((n:ℝ)/r)) := by
  have np : 0 < n := by omega
  obtain ⟨L,k,r,hr,top,priv,full⟩ := lowBudgetEndpoints n D hd hn
  obtain ⟨f,e,one⟩ := privateLaw np k r hr top
  have nn : 0 ≤ r/n := by positivity
  have a := exactBoth hn g o dense nn one below f
  rw [e] at a
  have bound (v : ℝ) (t : ∃ p, Fine (budgetOK n D) v p) (z : listOpt n D v ≤ 0) : v ≤ r/n := by
    by_cases h : 0 < v
    · obtain ⟨⟨p,hp,eq⟩,_⟩ := attainedProgram np t
      exact priv.2 (privateBound np h p hp (eq.trans_le z))
    exact (le_of_not_gt h).trans nn
  refine ⟨L,k,r,hr,top,⟨⟨nn,one,a.1.1⟩,?_⟩,⟨⟨nn,one,a.2.1⟩,?_⟩,?_⟩
  · rintro v ⟨l,u,h⟩
    obtain ⟨_,_,_,F,b⟩ := h
    have t := testedFeasible hn g o dense below F
    exact bound v t ((exactBoth hn g o dense l u below t).1.2 ⟨_,_,_,F,b⟩)
  · rintro v ⟨l,u,h⟩
    obtain ⟨_,_,_,F,b⟩ := h
    have t := testedFeasible hn g o dense below F
    exact bound v t ((exactBoth hn g o dense l u below t).2.2 ⟨_,_,_,F,b⟩)
  · obtain ⟨t,eq⟩ := fullCost np r full
    rw [← eq]
    exact exactBoth hn g o dense zero_le_one le_rfl below t
end
end RotationMemory
end

/- AllBudgets -/
section
namespace RotationMemory
open Rotation Real FreeMonoid

/-- Equation (8) in nats. Empty feasible sets encode the infinite optimum. -/
theorem theoremTwo {A : Type} {n D : ℕ} {v : ℝ} (hn : 3 ≤ n)
    (g : A → SO n) (o : Fin n) (dense : DenseRange (lift g))
    (hv : 0 < v) (hv1 : v ≤ 1) (below : D < 2^(n/2)) :
    (IsLeast (infoCaps g o D v) (listOpt n D v) ∧
     IsLeast (chiValues g o D v) (listOpt n D v) ∧
     IsLeast (Set.range (Shell.cost (n:=n) (D:=D) (v:=v))) (listOpt n D v)) ∨
    (infoCaps g o D v = ∅ ∧ chiValues g o D v = ∅ ∧ IsEmpty (Shell n D v)) := by
  have np : 0 < n := by omega
  by_cases f : ∃ p, Fine (budgetOK n D) v p
  · obtain ⟨i,c⟩ := exactBoth hn g o dense hv.le hv1 below f
    obtain ⟨p,hp,low⟩ := (compactFine n D v).exists_isMinOn f (infoContinuous n).continuousOn
    have least : IsLeast {b | ∃ q, Fine (budgetOK n D) v q ∧ b = fineInfo q} (fineInfo p) :=
      ⟨⟨p,hp,rfl⟩,by rintro _ ⟨q,hq,rfl⟩; exact low hq⟩
    have e : listOpt n D v = fineInfo p := least.csInf_eq
    refine Or.inl ⟨i,c,(attainedProgram np f).2,?_⟩
    rintro _ ⟨s,rfl⟩
    obtain ⟨q,hq,a⟩ := (programIff np D v _).mpr ⟨s,le_rfl⟩
    exact e.trans_le ((low hq).trans a)
  right
  refine ⟨Set.eq_empty_of_forall_notMem ?_,Set.eq_empty_of_forall_notMem ?_,⟨?_⟩⟩
  · rintro _ ⟨_,_,_,F,_⟩
    exact f (testedFeasible hn g o dense below F)
  · rintro _ ⟨_,_,_,F,_⟩
    exact f (testedFeasible hn g o dense below F)
  · intro s
    obtain ⟨p,h,_⟩ := (programIff np D v _).mpr ⟨s,le_rfl⟩
    exact f ⟨p,h⟩
end RotationMemory
end

/- FullSpin -/
section
namespace RotationMemory
open Rotation Matrix Finset FreeMonoid Submodule
open scoped MatrixOrder ComplexOrder Matrix.Norms.Operator RealInnerProductSpace Pointwise
noncomputable section
variable {n : ℕ} {L : Type}

def spinR (i : Fin n) := gamma (n/2) i.val
theorem antiR (i j : Fin n) (h : i≠j) : spinR i*spinR j= -(spinR j*spinR i) :=
  gammaAnti (by omega) (by omega) (by omega)
theorem sqR (i : Fin n) : spinR i * spinR i = 1 := gammaSq _ _
theorem adjR (x : SpaceR n) : star (mix spinR x) = mix spinR x := by
  change star (∑ i, x i • spinR i) = _
  simp only [star_sum,star_smul,star_trivial,spinR,gammaAdj]
  rfl

theorem mirrorSpin (x y : SpaceR n) (h : ‖x‖=1) :
    star (mix spinR x) * mix spinR y * mix spinR x = -mix spinR (mirror x y) := by
  have p := polar spinR 1 sqR antiR x y
  rw [adjR,eq_sub_of_add_eq p,sub_mul,smul_mul_assoc,one_mul,mul_assoc,
    mixSq spinR 1 sqR antiR x h,mul_one]
  simp [mirror,reflection_orthogonal_apply,reflection_singleton_apply,h,map_sub,mul_smul,two_smul]

def spinActs (g : OGroup n) := ∃ U : CMat (Lab (n/2)), star U*U=1 ∧
  ∀ x : SpaceR n, star U * mix spinR x * U = mix spinR (g x)

theorem spinPair {g : OGroup n} (h : g ∈ pairsR n) : spinActs g := by
  obtain ⟨_,⟨v,hv,rfl⟩,_,⟨w,hw,rfl⟩,rfl⟩ := Set.mem_mul.mp h
  have a : ‖v‖=1 := by simpa using hv
  have b : ‖w‖=1 := by simpa using hw
  refine ⟨mix spinR w * mix spinR v,?_,fun x => ?_⟩
  · rw [star_mul,adjR,adjR,mul_assoc,← mul_assoc (mix spinR w),
        mixSq spinR 1 sqR antiR w b,one_mul,mixSq spinR 1 sqR antiR v a]
  rw [star_mul,mul_assoc _ _ (mix spinR x),← mul_assoc,mul_assoc _ _ (mix spinR w),
    mirrorSpin w x b,mul_neg,neg_mul,mirrorSpin v _ a,neg_neg]
  rfl

theorem spinAll (o : Fin n) (g : SO n) : spinActs g.val := by
  have aux (k : ℕ) (x : OGroup n) (h : x ∈ pairsR n ^ k) : spinActs x := by
    induction k generalizing x with
    | zero =>
      simp only [pow_zero,Set.mem_one] at h
      subst x
      exact spinPair (pairsOne o)
    | succ k ih =>
      rw [pow_succ] at h
      obtain ⟨s,hs,t,ht,rfl⟩ := Set.mem_mul.mp h
      obtain ⟨U,u,b⟩ := ih s hs
      obtain ⟨V,v,c⟩ := spinPair ht
      refine ⟨V*U,?_,fun y => ?_⟩
      · rw [star_mul,mul_assoc,← mul_assoc (star V),v,one_mul,u]
      rw [star_mul,mul_assoc _ _ (mix spinR y),← mul_assoc,mul_assoc _ _ V,c,b]
      rfl
  exact aux n g.val (by rw [← coverR o];exact g.property)

theorem spinReadR (hn : 3 ≤ n) (i : Fin n) (s : ℝ) (x : SpaceR n) :
    trace (spinLoad n i.val s * mix spinR x) = ((s*x i:ℝ):ℂ) := by
  change trace (spinLoad n i.val s * ∑ j, x j • spinR j) = _
  rw [Finset.mul_sum,trace_sum,sum_eq_single_of_mem i (mem_univ i)]
  · rw [mul_smul_comm,trace_smul,spinR,spinCoordinate (by omega) i.val s i.val i.isLt,
        ite_eq_left rfl,← Complex.coe_smul,smul_eq_mul]
    simp [mul_comm]
  intro j _ e
  rw [mul_smul_comm,trace_smul,spinR,spinCoordinate (by omega) i.val s j.val j.isLt,
    ite_eq_right (by omega),smul_zero]

theorem spinAxisR (i : Fin n) : mix spinR (ax i) = spinR i := by
  rw [← axisEq]
  simp [mix,axis,ite_smul]

theorem perfectR (hn : 3 ≤ n) (g : L → SO n) (o : Fin n) :
    ∃ F : Tested g o (2^(n/2)) 1 (Lab (n/2)), ∀ i j, meanLoad F.ρ i = meanLoad F.ρ j := by
  choose U h t using fun l => spinAll o (g l)
  let T := fun l => conjugateR (U l)
  have law (w : FreeMonoid L) (x : SpaceR n) :
      lift T w (mix spinR x) = mix spinR ((lift g w).val x) := by
    induction w using FreeMonoid.inductionOn' with
    | one => rw [map_one,map_one];rfl
    | of_mul l w ih =>
      rw [map_mul,lift_eval_of,map_mul,lift_eval_of]
      change conjugateR (U l) (lift T w (mix spinR x)) = _
      rw [ih,conjugateR_apply,t]
      rfl
  let ρ := fun i : Fin n => fun s : Bool => spinLoad n i.val (if s then 1 else -1)
  have h1 (s : Bool) : |(if s then 1 else -1:ℝ)|=1 := by cases s <;> norm_num
  have pos := reflectionPositive (spinR o) (gammaAdj _ _) (sqR o)
  have neg := reflectionPositive (-spinR o) (by rw [star_neg];simp [spinR,gammaAdj])
    (by rw [neg_mul_neg,sqR])
  refine ⟨⟨T,fun l => conjKraus _ (h l),spinR o,?_,?_,ρ,fun _ s => spinPos _ _ _ (h1 s),
    fun i s => spinTrace (by omega) _ _,by simp [Lab],?_⟩,?_⟩
  · exact sub_nonneg.mp (by simpa [add_comm] using pos)
  · exact sub_nonneg.mp (by simpa [sub_eq_add_neg] using neg)
  · intro w i s
    unfold born ρ
    rw [← spinAxisR o,law,spinReadR hn,Complex.ofReal_re,responseR,← axisEq i,coord]
    cases s <;> simp
  intro i j
  change (1/2:ℂ) • (spinLoad n i.val 1+spinLoad n i.val (-1)) =
    (1/2:ℂ) • (spinLoad n j.val 1+spinLoad n j.val (-1))
  rw [spinMid,spinMid]
end
end RotationMemory

namespace RotationMemory
open Matrix Finset PlatypusFrenkelEntropy
open scoped MatrixOrder ComplexOrder Matrix.Norms.Operator
noncomputable section
variable {n : ℕ} {L α : Type} [Fintype α] [DecidableEq α]

theorem flatZero (hn : 0<n) (X : Fin n → CMat α) (p : ∀ i, 0 ≤ X i)
    (h : ∀ i j, X i=X j) : chi X p = 0 := by
  have e (i) : avgState X=X i := by
    have k : ∑ j, X j = (n:ℝ) • X i := by
      calc
        _ = ∑ _j : Fin n, X i := Finset.sum_congr rfl fun j _ => h j i
        _ = _ := by rw [sum_const,card_univ,Fintype.card_fin,Nat.cast_smul_eq_nsmul]
    rw [avgState,k,inv_smul_smul₀ (by positivity : (n:ℝ)≠0)]
  have z (A B : CMat α) (a : A.IsHermitian) (b : B.IsHermitian) (ab : B=A) :
      entropyDifference A B a b = 0 := by subst B;unfold entropyDifference;exact sub_self _
  unfold chi
  rw [Finset.sum_eq_zero (fun i _ => z _ _ _ _ (e i)),zero_div]

theorem trivialRead {g : L → SO n} {o : Fin n} {D : ℕ} {v : ℝ}
    (F : Tested g o D v α) :
    information (measured (meanLoad F.ρ) (fun _ : Unit => 1)) = 0 := by
  have e (i : Fin n) : trace (meanLoad F.ρ i)=1 := by
    rw [meanLoad,trace_smul,trace_add,F.unit,F.unit,smul_eq_mul]
    norm_num
  have h : (n:ℝ)≠0 := by exact_mod_cast (Nat.ne_of_gt (Nat.zero_lt_of_lt o.isLt))
  have t (i : Fin n) (y : Unit) :
      measured (meanLoad F.ρ) (fun _ : Unit => 1) i y = 1/(n:ℝ) := by simp [measured,e]
  unfold information
  simp only [t,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [show (n:ℝ)*(1/n)=1 by field_simp]
  simp [klTerm]

theorem thresholdZero (hn : 3 ≤ n) (g : L → SO n) (o : Fin n) :
    IsLeast (infoCaps g o (2^(n/2)) 1) 0 ∧ IsLeast (chiValues g o (2^(n/2)) 1) 0 := by
  obtain ⟨F,f⟩ := perfectR hn g o
  have z := flatZero (by omega : 0<n) _ (meanPositive F.ρ F.pos) f
  refine ⟨⟨⟨_,_,_,F,?_⟩,?_⟩,⟨⟨_,_,_,F,z⟩,?_⟩⟩
  · intro Y _ _ M m s
    exact (holevo _ (meanPositive F.ρ F.pos) M m s).trans z.le
  · rintro _ ⟨β,_,_,G,b⟩
    rw [← trivialRead G]
    exact b Unit inferInstance inferInstance (fun _ => 1) (fun _ => zero_le_one) (by simp)
  rintro _ ⟨β,_,_,G,rfl⟩
  rw [← trivialRead G]
  exact holevo _ _ _ (fun _ => zero_le_one) (by simp)
end
end RotationMemory
end

/- Removal -/
section
namespace MemoryRemoval
open Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.Operator
variable {α : Type} [Fintype α] [DecidableEq α]
abbrev Square (α : Type) := Matrix α α ℂ

omit [DecidableEq α] in
theorem trMono {A B : Square α} (h : A ≤ B) : (trace A).re ≤ (trace B).re := by
  have t := (Complex.nonneg_iff.mp (nonneg_iff_posSemidef.mp (sub_nonneg.mpr h)).trace_nonneg).1
  rwa [trace_sub,Complex.sub_re,sub_nonneg] at t

theorem trProduct (A B : Square α) (a : 0 ≤ A) (b : 0 ≤ B) : 0 ≤ (trace (A*B)).re := by
  let X := CFC.sqrt A
  have s : star X = X := (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian.star_eq
  have h : X*X=A := CFC.sqrt_mul_sqrt_self A a
  have p := (Complex.nonneg_iff.mp (nonneg_iff_posSemidef.mp
    (star_left_conjugate_nonneg b X)).trace_nonneg).1
  rwa [s,trace_mul_cycle,h] at p

theorem envelope (Q M : Square α) (q : 0 ≤ Q) (proj : Q*Q=Q) (m : 0 ≤ M) (u : M ≤ 1) :
    ∃ H : Square α, 0 ≤ H ∧ M - (1-Q)*M*(1-Q) ≤ H ∧ (trace H).re ≤ (trace Q).re := by
  have a := (nonneg_iff_posSemidef.mp q).isHermitian.star_eq
  have b := (nonneg_iff_posSemidef.mp m).isHermitian.star_eq
  have t : M*M ≤ M := by
    have z := Commute.mul_nonneg m (sub_nonneg.mpr u)
      (show Commute M (1-M) by unfold Commute SemiconjBy; noncomm_ring)
    rwa [mul_sub,mul_one,sub_nonneg] at z
  refine ⟨M*Q*M+(Q-Q*M*Q),?_,?_,?_⟩
  · apply add_nonneg
    · simpa [b] using star_left_conjugate_nonneg q M
    · exact sub_nonneg.mpr (by simpa [a,proj] using star_left_conjugate_le_conjugate u Q)
  · apply sub_nonneg.mp
    have p := star_left_conjugate_nonneg q (1-M)
    rw [star_sub,star_one,b] at p
    convert p using 1
    noncomm_ring
  · have e := trProduct Q _ q (sub_nonneg.mpr t)
    rw [mul_sub,trace_sub,Complex.sub_re,sub_nonneg] at e
    rw [trace_add,trace_sub,Complex.add_re,Complex.sub_re,trace_mul_cycle Q M Q,proj,
      trace_mul_cycle M Q M,trace_mul_comm (M*M)]
    linarith

theorem removal (Q M ρ σ : Square α) (q : 0 ≤ Q) (proj : Q*Q=Q) (m : 0 ≤ M) (u : M ≤ 1)
    (p : 0 ≤ ρ) (c : ℝ) (hc : 0 ≤ c) (le : ρ ≤ c • (1:Square α)) (keep : (1-Q)*ρ*(1-Q) ≤ σ) :
    (trace (M*ρ)).re - (trace (M*σ)).re ≤ c * (trace Q).re := by
  obtain ⟨H,h,d,z⟩ := envelope Q M q proj m u
  have a := trProduct M _ m (sub_nonneg.mpr keep)
  have b := trProduct _ ρ (sub_nonneg.mpr d) p
  have e := trProduct H _ h (sub_nonneg.mpr le)
  rw [mul_sub,trace_sub,Complex.sub_re,← mul_assoc M,← mul_assoc M,trace_mul_cycle] at a
  rw [sub_mul,sub_mul,trace_sub,trace_sub,Complex.sub_re,Complex.sub_re,mul_assoc (1-Q),
    mul_assoc (1-Q)] at b
  rw [mul_sub,mul_smul_comm,mul_one,trace_sub,trace_smul,Complex.sub_re,
    Complex.real_smul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at e
  rw [mul_assoc (1-Q)] at a
  linarith [mul_le_mul_of_nonneg_left z hc]

theorem effectLoss (Q M ρ σ : Square α) (q : 0 ≤ Q) (proj : Q*Q=Q)
    (m : 0 ≤ M) (u : M ≤ 1) (p : 0 ≤ ρ) (c : ℝ) (hc : 0 ≤ c)
    (le : ρ ≤ c • (1:Square α)) (keep : (1-Q)*ρ*(1-Q) ≤ σ) (mass : trace σ = trace ρ) :
    |(trace (M*ρ)).re - (trace (M*σ)).re| ≤ c*(trace Q).re := by
  refine abs_le.mpr ⟨?_,removal Q M ρ σ q proj m u p c hc le keep⟩
  have l := removal Q (1-M) ρ σ q proj (sub_nonneg.mpr u) (sub_le_self _ m) p c hc le keep
  rw [sub_mul,sub_mul,one_mul,one_mul,trace_sub,trace_sub,mass,Complex.sub_re,Complex.sub_re] at l
  linarith

theorem simulate (Q : Square α) (q : 0 ≤ Q) (proj : Q*Q=Q) (c : ℝ) (hc : 0 ≤ c)
    (X Y : ℕ → Square α) (reset : Square α → Square α)
    (pos : ∀ t, 0 ≤ X t) (bound : ∀ t, X t ≤ c • (1:Square α))
    (keep : ∀ t, (1-Q)*X t*(1-Q) ≤ reset (X t))
    (mass : ∀ t, trace (reset (X t)) = trace (X t)) (start : Y 0=reset (X 0))
    (pull : ∀ t M, 0 ≤ M → M ≤ (1:Square α) → ∃ N : Square α, 0 ≤ N ∧ N ≤ 1 ∧
      trace (M*reset (X (t+1))) = trace (N*X t) ∧ trace (M*Y (t+1)) = trace (N*Y t))
    (T : ℕ) (M : Square α) (m : 0 ≤ M) (u : M ≤ 1) :
    |(trace (M*X T)).re - (trace (M*Y T)).re| ≤ (T+1:ℝ)*(c*(trace Q).re) := by
  induction T generalizing M with
  | zero =>
    rw [start,Nat.cast_zero,zero_add,one_mul]
    exact effectLoss Q M _ _ q proj m u (pos _) c hc (bound _) (keep _) (mass _)
  | succ T ih =>
    obtain ⟨N,n,v,a,b⟩ := pull T M m u
    have l := effectLoss Q M _ _ q proj m u (pos (T+1)) c hc (bound _) (keep _) (mass _)
    have t := abs_sub_le (trace (M*X (T+1))).re (trace (M*reset (X (T+1)))).re
      (trace (M*Y (T+1))).re
    rw [a,b] at t
    rw [a] at l
    rw [Nat.cast_succ,b]
    linarith [ih N n v]
end MemoryRemoval
end

/- Smaller -/
section
set_option linter.unusedSectionVars false
namespace RotationMemory
open Matrix Finset MemoryRemoval HorizonProof
open scoped MatrixOrder ComplexOrder Matrix.Norms.Operator
noncomputable section
variable {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

def omitQ (V : Matrix α β ℂ) := 1 - V*Vᴴ
def foldK (V : Matrix α β ℂ) (o : β) : Option α → Matrix β α ℂ
  | none => Vᴴ
  | some i => Matrix.single o i (1:ℂ) * omitQ V

def smallState (V : Matrix α β ℂ) (o : β) (X : CMat α) :=
  ∑ j, foldK V o j * X * (foldK V o j)ᴴ

def smallGate (V : Matrix α β ℂ) (o : β) (U : ℕ → CMat α) (k : ℕ) (j : Option α) :=
  foldK V o j * U k * V

def padState (V : Matrix α β ℂ) (X : CMat β) := V * X * Vᴴ
def cutObs (V : Matrix α β ℂ) (B : CMat α) := Vᴴ * B * V

variable (V : Matrix α β ℂ) (o : β) (iso : Vᴴ*V=1)
include iso
theorem qSpec : 0 ≤ omitQ V ∧ omitQ V * omitQ V = omitQ V := by
  have e : omitQ V * omitQ V = omitQ V := by
    unfold omitQ
    rw [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,Matrix.mul_one,Matrix.mul_assoc V Vᴴ (V*Vᴴ),
      ← Matrix.mul_assoc Vᴴ V Vᴴ,iso,Matrix.one_mul,sub_self,sub_zero]
  have s : (omitQ V)ᴴ=omitQ V := by simp [omitQ]
  refine ⟨?_,e⟩
  have p := (Matrix.posSemidef_conjTranspose_mul_self (omitQ V)).nonneg
  rwa [s,e] at p

theorem foldTP : ∑ j, (foldK V o j)ᴴ * foldK V o j = 1 := by
  have s : (omitQ V)ᴴ=omitQ V := by simp [omitQ]
  rw [Fintype.sum_option]
  simp only [foldK,conjTranspose_conjTranspose,conjTranspose_mul,s,conjTranspose_single,star_one]
  have t (i : α) :
      omitQ V * Matrix.single i o (1:ℂ) * (Matrix.single o i (1:ℂ) * omitQ V) =
        omitQ V * Matrix.single i i 1 * omitQ V := by
    rw [← Matrix.mul_assoc,Matrix.mul_assoc _ (Matrix.single i o (1:ℂ)) (Matrix.single o i (1:ℂ)),single_mul_single_same,one_mul]
  simp only [t,← Finset.sum_mul,← Finset.mul_sum,Matrix.sum_single_one,Matrix.mul_one,
    (qSpec V iso).2]
  unfold omitQ; abel

theorem smallTP (U : ℕ → CMat α) (h : ∀ k, star (U k)*U k=1) (k : ℕ) :
    ∑ j, star (smallGate V o U k j) * smallGate V o U k j = 1 := by
  have e (j : Option α) : star (smallGate V o U k j) * smallGate V o U k j =
      (U k*V)ᴴ * ((foldK V o j)ᴴ*foldK V o j) * (U k*V) := by
    simp [smallGate,star_eq_conjTranspose,Matrix.mul_assoc]
  simp only [e,← Matrix.sum_mul,← Matrix.mul_sum,foldTP V o iso,Matrix.mul_one]
  rw [conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc (U k)ᴴ,show (U k)ᴴ*U k=1 from h k,Matrix.one_mul,iso]

theorem smallMass (X : CMat α) : trace (smallState V o X) = trace X := by
  unfold smallState
  rw [trace_sum]
  have e (i : Option α) := trace_mul_cycle (foldK V o i) X (foldK V o i)ᴴ
  simp_rw [e]
  rw [← trace_sum,← Finset.sum_mul,foldTP V o iso,Matrix.one_mul]

theorem padMass (X : CMat β) : trace (padState V X) = trace X := by
  rw [padState,trace_mul_cycle,iso,Matrix.one_mul]

theorem cutBound (B : CMat α) (b : -1 ≤ B ∧ B ≤ 1) :
    -1 ≤ cutObs V B ∧ cutObs V B ≤ 1 := by
  have l := (nonneg_iff_posSemidef.mp (sub_nonneg.mpr b.1)).conjTranspose_mul_mul_same V
  have r := (nonneg_iff_posSemidef.mp (sub_nonneg.mpr b.2)).conjTranspose_mul_mul_same V
  have a := l.nonneg
  have c := r.nonneg
  rw [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_neg,Matrix.mul_one,Matrix.neg_mul,iso,sub_nonneg] at a
  rw [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_one,iso,sub_nonneg] at c
  exact ⟨a,c⟩
omit iso in
theorem smallPos (X : CMat α) (p : 0 ≤ X) : 0 ≤ smallState V o X :=
  sum_nonneg fun _ _ => ((nonneg_iff_posSemidef.mp p).mul_mul_conjTranspose_same _).nonneg

omit iso in
theorem keepBlock (X : CMat α) (p : 0 ≤ X) :
    (1-omitQ V)*X*(1-omitQ V) ≤ padState V (smallState V o X) := by
  have le : Vᴴ * X * V ≤ smallState V o X := by
    rw [smallState,Fintype.sum_option,foldK,conjTranspose_conjTranspose]
    exact le_add_of_nonneg_right (sum_nonneg fun i _ =>
      ((nonneg_iff_posSemidef.mp p).mul_mul_conjTranspose_same (foldK V o (some i))).nonneg)
  have z := ((nonneg_iff_posSemidef.mp (sub_nonneg.mpr le)).mul_mul_conjTranspose_same V).nonneg
  rw [Matrix.mul_sub,Matrix.sub_mul,sub_nonneg] at z
  rw [omitQ,sub_sub_cancel,padState]
  simpa only [Matrix.mul_assoc] using z

def inflate (A : Option α → Matrix β α ℂ) (D : CMat β) := ∑ j, (A j)ᴴ*D*A j

omit iso in
theorem inflateBound (A : Option α → Matrix β α ℂ) (tp : ∑ j, (A j)ᴴ * A j=1)
    (D : CMat β) (bd : -1 ≤ D ∧ D ≤ 1) : -1 ≤ inflate A D ∧ inflate A D ≤ 1 := by
  have mono (X Y : CMat β) (le : X≤Y) : inflate A X ≤ inflate A Y := by
    apply sum_le_sum
    intro i _
    have p := ((nonneg_iff_posSemidef.mp (sub_nonneg.mpr le)).conjTranspose_mul_mul_same (A i)).nonneg
    rwa [Matrix.mul_sub,Matrix.sub_mul,sub_nonneg] at p
  constructor
  · have z := mono _ _ bd.1
    simpa only [inflate,Matrix.mul_neg,Matrix.mul_one,Matrix.neg_mul,sum_neg_distrib,tp] using z
  have z := mono _ _ bd.2
  simpa only [inflate,Matrix.mul_one,tp] using z

omit iso in
theorem readSmall (D : CMat β) (X : CMat α) : trace (D*smallState V o X) =
    trace (inflate (foldK V o) D * X) := by
  rw [smallState,inflate,Finset.mul_sum,Finset.sum_mul,trace_sum,trace_sum]
  apply sum_congr rfl
  intro i _
  rw [← Matrix.mul_assoc D,trace_mul_cycle]
  simp only [Matrix.mul_assoc]

omit iso in
theorem readCut (B : CMat α) (Y : CMat β) :
    trace (cutObs V B*Y) = trace (B*padState V Y) := by
  rw [cutObs,padState]
  conv_rhs => rw [← Matrix.mul_assoc B,trace_mul_cycle]
  simp only [Matrix.mul_assoc]

omit iso in
theorem stepBack (U : ℕ → CMat α) (B : CMat β) (w : List ℕ) (k : ℕ) :
    back (smallGate V o U) B (w++[k]) = cutObs V
      (star (U k)*inflate (foldK V o) (back (smallGate V o U) B w)*U k) := by
  rw [backAppend,cutObs,inflate]
  simp only [Matrix.mul_sum,Matrix.sum_mul,smallGate,star_eq_conjTranspose,conjTranspose_mul,Matrix.mul_assoc]

theorem signedLoss (B X : CMat α) (bd : -1 ≤ B ∧ B ≤ 1) (p : 0 ≤ X)
    (c : ℝ) (hc : 0 ≤ c) (le : X ≤ c • (1 : CMat α)) :
    |(trace (B * padState V (smallState V o X))).re - (trace (B * X)).re| ≤
      2*(c*(trace (omitQ V)).re) := by
  let M := (1/2:ℝ) • (B+1)
  have l : 0 ≤ M := smul_nonneg (by norm_num : (0:ℝ) ≤ 1/2) (neg_le_iff_add_nonneg.mp bd.1)
  have r : M ≤ 1 := by
    have z := smul_le_smul_of_nonneg_left (add_le_add_left bd.2 (1:CMat α)) (by norm_num : (0:ℝ)≤1/2)
    rwa [← two_smul ℝ (1:CMat α),smul_smul,show (1/2:ℝ)*2=1 by norm_num,one_smul] at z
  obtain ⟨q,t⟩ := qSpec V iso
  have eq := (padMass V iso (smallState V o X)).trans (smallMass V o iso X)
  have a := effectLoss _ _ _ _ q t l r p c hc le (keepBlock V o X p) eq
  unfold M at a
  simp only [smul_mul_assoc,Matrix.add_mul,Matrix.one_mul,trace_smul,trace_add,eq,Complex.real_smul,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,Complex.add_re] at a
  rw [abs_le] at a ⊢
  constructor <;> linarith

def idealAt (m i : ℕ) (s : ℝ) (z : List ℕ) :=
  runU (pulse m) z * spinLoad m i s * star (runU (pulse m) z)

omit iso in
theorem idealCons (m i : ℕ) (s : ℝ) (k : ℕ) (z : List ℕ) :
    idealAt m i s (k::z) = pulse m k * idealAt m i s z * star (pulse m k) := by
  simp [idealAt,runU,star_mul,Matrix.mul_assoc]

end
end RotationMemory

namespace RotationMemory
open Matrix Finset MemoryRemoval HorizonProof
open scoped MatrixOrder ComplexOrder Matrix.Norms.Operator
noncomputable section
variable {β : Type} [Fintype β] [DecidableEq β] {m : ℕ}
variable (V : Matrix (Lab (m/2)) β ℂ) (o : β) (iso : Vᴴ*V=1)
include iso

theorem telescoping (i : ℕ) (s : ℝ) (hs : |s|=1)
    (B : CMat (Lab (m/2))) (bd : -1 ≤ B ∧ B ≤ 1) (w z : List ℕ) :
    |(trace (back (smallGate V o (pulse m)) (cutObs V B) w *
       smallState V o (idealAt m i s z))).re -
      (trace (B * idealAt m i s (w++z))).re| ≤
      ((w.length:ℝ)+1) * (2*((2/(2:ℝ)^(m/2))*(trace (omitQ V)).re)) := by
  have loss (D : CMat (Lab (m/2))) (d : -1 ≤ D ∧ D ≤ 1) (t : List ℕ) :=
    signedLoss V o iso D _ d (trajectoryCap m i s hs t).1 _
      (by positivity) (trajectoryCap m i s hs t).2
  induction w using List.reverseRecOn generalizing z with
  | nil =>
    rw [show back (smallGate V o (pulse m)) (cutObs V B) [] = cutObs V B from rfl,readCut,List.nil_append,List.length_nil,Nat.cast_zero,zero_add,one_mul]
    exact loss B bd z
  | append_singleton w k ih =>
    let D := back (smallGate V o (pulse m)) (cutObs V B) w
    let E := inflate (foldK V o) D
    let A := star (pulse m k)*E*pulse m k
    have db := backBound _ (smallTP V o iso _ (pulseUnit m)) _ (cutBound V iso B bd) w
    have eb : -1 ≤ E ∧ E ≤ 1 := inflateBound _ (foldTP V o iso) D db
    have ab : -1 ≤ A ∧ A ≤ 1 := by
      constructor
      · simpa only [A,Matrix.mul_neg,Matrix.mul_one,Matrix.neg_mul,pulseUnit] using star_left_conjugate_le_conjugate eb.1 (pulse m k)
      simpa only [A,Matrix.mul_one,pulseUnit] using star_left_conjugate_le_conjugate eb.2 (pulse m k)
    have e : trace (D * smallState V o (idealAt m i s (k::z))) =
        trace (A * idealAt m i s z) := by
      rw [readSmall,idealCons,← Matrix.mul_assoc _ _ (star (pulse m k)),trace_mul_cycle]
      simp only [A,E,Matrix.mul_assoc]
    have old := ih (k::z)
    unfold D at e
    rw [e] at old
    rw [stepBack,readCut,List.append_assoc,List.singleton_append,List.length_append,List.length_singleton,
      Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    exact (abs_sub_le _ (trace (A * idealAt m i s z)).re _).trans (add_le_add (loss A ab z) old |>.trans_eq (add_comm _ _))

include o in
theorem smallerFits (n T r : ℕ) (hm : 2 ≤ m) (reach : n ≤ m ∨ T < m)
    (rank : (trace (omitQ V)).re = (r:ℝ)) :
    Fits n T (2*((T:ℝ)+1)*r/(2:ℝ)^(m/2)) (Fintype.card β) := by
  refine ⟨β,Option (Lab (m/2)),inferInstance,inferInstance,inferInstance,rfl,
    ⟨⟨smallGate V o (pulse m),cutObs V (gamma (m/2) 0),
      smallState V o (((2:ℂ)^(m/2))⁻¹ • (1:CMat (Lab (m/2)))),
      fun i s => smallState V o (spinLoad m i s),
      smallTP V o iso _ (pulseUnit m),cutBound V iso _ (spinDetector _),?_,?_⟩⟩⟩
  · intro i _
    unfold smallState
    rw [← sum_add_distrib,Finset.smul_sum]
    apply sum_congr rfl
    intro j _
    rw [← Matrix.add_mul,← Matrix.mul_add,spinMid]
    simp only [Matrix.mul_smul,Matrix.smul_mul]
  intro i hi s hs
  refine ⟨smallPos _ _ _ (spinPos m i s hs),(smallMass V o iso _).trans (spinTrace hm i s),?_⟩
  intro w time valid
  have h := telescoping V o iso i s hs _ (spinDetector _) w []
  rw [List.append_nil,show idealAt m i s [] = spinLoad m i s by simp [idealAt,runU],
    show trace (gamma (m/2) 0 * idealAt m i s w)=((s*run w i:ℝ):ℂ) from
      (trace_mul_comm _ _).trans (through n T m hm reach w time valid i hi s),
    Complex.ofReal_re,rank] at h
  refine h.trans ?_
  calc
    _ ≤ ((T:ℝ)+1) * (2*((2/(2:ℝ)^(m/2))*r)) := by gcongr
    _ = _ := by ring

omit iso in
theorem reducedFits (n T r : ℕ) (hm : 2 ≤ m) (reach : n ≤ m ∨ T < m)
    (hr : r < 2^(m/2)) :
    Fits n T (2*((T:ℝ)+1)*r/(2:ℝ)^(m/2)) (2^(m/2)-r) := by
  have card : Fintype.card (Lab (m/2)) = 2^(m/2) := by simp [Lab]
  let k := 2^(m/2)-r
  let f : Fin k ↪ Lab (m/2) := (Function.Embedding.nonempty_of_card_le
    (by rw [Fintype.card_fin,card]; exact Nat.sub_le _ _)).some
  let W : Matrix (Lab (m/2)) (Fin k) ℂ := Matrix.of fun a b => if a=f b then 1 else 0
  have u : Wᴴ*W=1 := by
    ext i j
    simp [Matrix.mul_apply,W,Matrix.one_apply,f.injective.eq_iff,eq_comm]
  have q : (trace (omitQ W)).re = (r:ℝ) := by
    rw [omitQ,trace_sub,trace_one,trace_mul_comm,u,trace_one,Fintype.card_fin,card]
    unfold k
    rw [Nat.cast_sub hr.le]
    simp
  simpa only [Fintype.card_fin] using smallerFits W ⟨0,Nat.sub_pos_of_lt hr⟩ u n T r hm reach q

omit iso in
theorem deadlineCompression (n T r : ℕ) (hn : 3 ≤ n) (hr : r < deadlineLevels n T) :
    Fits n T (2*((T:ℝ)+1)*r/(deadlineLevels n T:ℝ)) (deadlineLevels n T-r) := by
  let a := max 2 (min n (T+1))
  have d : deadlineLevels n T = 2^(a/2) := by
    unfold deadlineLevels
    split
    · rw [show a/2=1 by unfold a; omega,pow_one]
    · rw [show a=min n (T+1) by unfold a; omega]
  rw [d] at hr ⊢
  push_cast
  exact reducedFits (m:=a) n T r (le_max_left _ _) (by unfold a; omega) hr
end
end RotationMemory
end

/- Reset -/
section
namespace MemoryRemoval
open Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.Operator
noncomputable section
variable {α : Type} [Fintype α] [DecidableEq α]

def reset (Q R X : Square α) := (1-Q)*X*(1-Q) + trace (Q*X) • R
def liftEffect (Q R M : Square α) := (1-Q)*M*(1-Q) + trace (M*R) • Q

theorem positiveTrace (A B : Square α) (a : 0 ≤ A) (b : 0 ≤ B) : 0 ≤ trace (A*B) := by
  let X := CFC.sqrt A
  have s : star X = X := (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian.star_eq
  have h : X*X=A := CFC.sqrt_mul_sqrt_self A a
  have p := (nonneg_iff_posSemidef.mp (star_left_conjugate_nonneg b X)).trace_nonneg
  rwa [s,trace_mul_cycle,h] at p

theorem resetMass (Q R X : Square α) (proj : Q*Q=Q) (unit : trace R=1) :
    trace (reset Q R X)=trace X := by
  have h : (1-Q)*(1-Q)=1-Q := by rw [sub_mul,one_mul,mul_sub,mul_one,proj,sub_self,sub_zero]
  rw [reset,trace_add,trace_smul,unit,smul_eq_mul,mul_one,trace_mul_cycle,h,sub_mul,
    one_mul,trace_sub,sub_add_cancel]

theorem liftRange (Q R M : Square α) (q : 0 ≤ Q) (proj : Q*Q=Q)
    (r : 0 ≤ R) (unit : trace R=1) (m : 0 ≤ M) (u : M ≤ 1) :
    0 ≤ liftEffect Q R M ∧ liftEffect Q R M ≤ 1 := by
  have a : star (1-Q) = 1-Q := by
    rw [star_sub,star_one,(nonneg_iff_posSemidef.mp q).isHermitian.star_eq]
  have h : (1-Q)*(1-Q)=1-Q := by rw [sub_mul,one_mul,mul_sub,mul_one,proj,sub_self,sub_zero]
  constructor
  · apply add_nonneg
    · simpa only [a] using star_left_conjugate_nonneg m (1-Q)
    · exact smul_nonneg (positiveTrace _ _ m r) q
  · have l := star_left_conjugate_le_conjugate u (1-Q)
    rw [a,mul_one,h] at l
    have b := positiveTrace _ _ (sub_nonneg.mpr u) r
    rw [sub_mul,one_mul,trace_sub,unit,sub_nonneg] at b
    exact (add_le_add l (smul_le_smul_of_nonneg_right b q)).trans (by rw [one_smul,sub_add_cancel])

theorem resetDual (Q R M X : Square α) :
    trace (M*reset Q R X) = trace (liftEffect Q R M*X) := by
  rw [reset,liftEffect,mul_add,mul_smul_comm,trace_add,trace_smul,add_mul,smul_mul_assoc,
    trace_add,trace_smul,smul_eq_mul,smul_eq_mul,mul_comm (trace (Q*X)),← mul_assoc M,
    trace_mul_cycle]
  simp only [mul_assoc]

theorem resetRun (Q R : Square α) (q : 0 ≤ Q) (proj : Q*Q=Q)
    (r : 0 ≤ R) (unit : trace R=1) (d : ℝ) (hd : 0 < d)
    (U X Y : ℕ → Square α) (isom : ∀ k, star (U k)*U k=1)
    (pos : ∀ k, 0 ≤ X k) (bound : ∀ k, X k ≤ (2/d) • (1:Square α))
    (ideal : ∀ k, X (k+1)=U k*X k*star (U k))
    (start : Y 0=reset Q R (X 0)) (step : ∀ k, Y (k+1)=reset Q R (U k*Y k*star (U k)))
    (T : ℕ) (M : Square α) (m : 0 ≤ M) (u : M ≤ 1) :
    |(trace (M*X T)).re - (trace (M*Y T)).re| ≤ 2*(T+1:ℝ)*(trace Q).re/d := by
  rw [show 2*(T+1:ℝ)*(trace Q).re/d=(T+1:ℝ)*(2/d*(trace Q).re) by ring]
  refine simulate Q q proj (2/d) (by positivity) X Y (reset Q R) pos bound ?_
    (fun t => resetMass Q R _ proj unit) start ?_ T M m u
  · intro t
    exact le_add_of_nonneg_right (smul_nonneg (positiveTrace _ _ q (pos t)) r)
  intro t B b v
  obtain ⟨l,h⟩ := liftRange Q R B q proj r unit b v
  refine ⟨star (U t)*liftEffect Q R B*U t,star_left_conjugate_nonneg l _,?_,?_,?_⟩
  · simpa [isom] using star_left_conjugate_le_conjugate h (U t)
  · rw [ideal,resetDual,← mul_assoc,trace_mul_cycle]; simp only [mul_assoc]
  · rw [step,resetDual,← mul_assoc,trace_mul_cycle]; simp only [mul_assoc]
end
end MemoryRemoval
end
