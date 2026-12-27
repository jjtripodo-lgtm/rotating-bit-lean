module
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import MemoryCore

@[expose] public section

/- PositiveSigns -/
section
namespace RotationMemory
open HorizonProof SignMemory Real Finset
noncomputable section

def angle35 := arccos (3/5)
theorem cos35 : cos angle35 = 3/5 := cos_arccos (by norm_num) (by norm_num)
theorem sin35 : sin angle35 = 4/5 := by
  have a := sin_sq_add_cos_sq angle35
  rw [cos35] at a
  have b : 0 ≤ sin angle35 := sin_nonneg_of_nonneg_of_le_pi (arccos_nonneg _) (arccos_le_pi _)
  nlinarith

def numer35 : ℕ → ℤ
  | 0 => 1
  | 1 => 3
  | n+2 => 6*numer35 (n+1)-25*numer35 n

theorem residues35 (n : ℕ) : numer35 (n+1) % 5 = 3 := by
  induction n with
  | zero => norm_num [numer35]
  | succ n ih => rw [numer35]; omega

theorem cosine35 (n : ℕ) : (numer35 n:ℝ) = 5^n * cos (n*angle35) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [numer35]
  | one => norm_num [numer35,cos35]
  | more n h k =>
    rw [numer35]
    push_cast
    push_cast at k
    rw [k,h,pow_succ,pow_succ]
    have e : cos (((n:ℝ)+2)*angle35) = 2*cos angle35*cos (((n:ℝ)+1)*angle35) - cos (n*angle35) := by
      have a := cos_sub (((n:ℝ)+1)*angle35) angle35
      rw [show ((n:ℝ)+1)*angle35-angle35=n*angle35 by ring] at a
      rw [show ((n:ℝ)+2)*angle35=((n:ℝ)+1)*angle35+angle35 by ring,cos_add,a]
      ring
    rw [e,cos35]
    ring

theorem noPeriod35 (n : ℕ) (hn : 0<n) : cos (n*angle35) ≠ 1 := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  intro h
  have e := cosine35 (m+1)
  rw [h,mul_one] at e
  have a : numer35 (m+1) = (5:ℤ)^(m+1) := by exact_mod_cast e
  have z := residues35 m
  rw [a,pow_succ] at z
  omega

theorem smallStep35 (δ : ℝ) (d : 0<δ) :
    ∃ (n : ℕ) (z : ℤ), 0 < |n*angle35-z*(2*π)| ∧ |n*angle35-z*(2*π)| < δ := by
  let seq := fun i : ℕ => (i:ℝ)*angle35
  let t := fun i => ⌊seq i / (2*π)⌋
  let f := fun i => seq i - t i*(2*π)
  have p : 0 < 2*π := by positivity
  have b (i) : f i ∈ Set.Icc 0 (2*π) := by
    have lo := (le_div_iff₀ p).mp (Int.floor_le (seq i / (2*π)))
    have hi := (div_lt_iff₀ p).mp (Int.lt_floor_add_one (seq i / (2*π)))
    unfold f t
    constructor <;> linarith
  obtain ⟨x,_,u,s,c⟩ := isCompact_Icc.tendsto_subseq b
  obtain ⟨N,h⟩ := Metric.cauchySeq_iff.mp c.cauchySeq δ d
  have e := h (N+1) (by omega) N le_rfl
  rw [Real.dist_eq] at e
  let n := u (N+1)-u N
  let z := t (u (N+1))-t (u N)
  have a := s (Nat.lt_succ_self N)
  have eq : (n:ℝ)*angle35-z*(2*π) = (f ∘ u) (N+1)-(f ∘ u) N := by
    simp only [n,z,Function.comp_apply,f,seq,Nat.cast_sub a.le,Int.cast_sub]
    ring
  refine ⟨n,z,abs_pos.mpr ?_,eq.symm ▸ e⟩
  intro y
  apply noPeriod35 n (Nat.sub_pos_of_lt a)
  rw [sub_eq_zero.mp y,cos_int_mul_two_pi]

theorem negativePower35 (a : ℝ) (ha : 0 ≤ a) (h : a < 1) :
    ∃ k : ℕ, cos (k*angle35) ≤ -a := by
  obtain ⟨n,z,p,b⟩ := smallStep35 (arccos a) (arccos_pos.mpr h)
  let d := (n:ℝ)*angle35-z*(2*π)
  let k := ⌊π/|d|⌋₊
  have l : (k:ℝ)*|d| ≤ π := (le_div_iff₀ p).mp (Nat.floor_le (by positivity))
  have u : π < ((k:ℝ)+1)*|d| := (div_lt_iff₀ p).mp (Nat.lt_floor_add_one _)
  have e : cos ((k:ℝ)*|d|) = cos ((↑(k*n):ℝ)*angle35) := by
    rw [← abs_of_nonneg (Nat.cast_nonneg k : (0:ℝ) ≤ k),← abs_mul,cos_abs]
    unfold d
    rw [show (k:ℝ)*((n:ℝ)*angle35-z*(2*π)) = (↑(k*n):ℝ)*angle35 - (↑((k:ℤ)*z):ℝ)*(2*π)
      by push_cast; ring,cos_sub_int_mul_two_pi]
  refine ⟨k*n,?_⟩
  rw [← e]
  have q := cos_le_cos_of_nonneg_of_le_pi (sub_nonneg.mpr l) (arccos_le_pi a)
    (show π-(k:ℝ)*|d| ≤ arccos a by change |d| < _ at b; linarith)
  rw [cos_pi_sub,cos_arccos (by linarith) h.le] at q
  linarith

theorem beyondWord {n : ℕ} {w : List ℕ} (hn : 0<n) (h : ValidWord n w) (j : ℕ) (hj : n ≤ j) :
    run w j = 0 := by
  induction w using List.reverseRecOn with
  | nil =>
    simp [run,start,show j ≠ 0 by omega]
  | append_singleton w k ih =>
    have b := h k (by simp)
    rw [HorizonProof.append]
    simp [turn,show j ≠ k by omega,show j ≠ k+1 by omega,ih (fun i hi => h i (by simp [hi]))]

theorem poweredPair (k t : ℕ) (w : List ℕ) (z : run w (k+1) = 0) :
    run (w ++ List.replicate t k) k = cos (t*angle35) * run w k ∧
    run (w ++ List.replicate t k) (k+1) = -sin (t*angle35) * run w k := by
  induction t with
  | zero => simp [z]
  | succ t ih =>
    rw [List.replicate_succ',← List.append_assoc,HorizonProof.append]
    push_cast
    simp only [turn,↓reduceIte,Nat.succ_ne_self,ih.1,ih.2,add_mul,one_mul,cos_add,sin_add,cos35,sin35]
    constructor <;> ring

theorem poweredAway (k t j : ℕ) (w : List ℕ) (a : j ≠ k) (b : j ≠ k+1) :
    run (w ++ List.replicate t k) j = run w j := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [List.replicate_succ',← List.append_assoc,HorizonProof.append]
    simp [turn,a,b,ih]

def pairCode (t : ℕ) (f : ℕ → Bool) : ℕ → List ℕ
  | 0 => []
  | m+1 => pairCode t f m ++ List.replicate (if f m then t else 0) (2*m)

theorem codeBudget (t : ℕ) (f : ℕ → Bool) (m : ℕ) :
    (pairCode t f m).length ≤ m*t ∧ ValidWord (2*m) (pairCode t f m) := by
  induction m with
  | zero => simp [pairCode,ValidWord]
  | succ m ih =>
    rw [pairCode]
    constructor
    · rw [List.length_append,List.length_replicate,Nat.succ_mul]
      split <;> omega
    intro k hk
    rcases List.mem_append.mp hk with h|h
    · have := ih.2 k h; omega
    have e := (List.mem_replicate.mp h).2
    omega

theorem codeAway (t : ℕ) (f : ℕ → Bool) (m j : ℕ) (b : 2*m ≤ j) (w : List ℕ) :
    run (w ++ pairCode t f m) j = run w j := by
  induction m with
  | zero => simp [pairCode]
  | succ m ih =>
    rw [pairCode,← List.append_assoc,poweredAway _ _ _ _ (by omega) (by omega),ih (by omega)]

theorem codeSite (t : ℕ) (f : ℕ → Bool) (m i : ℕ) (b : i < m) (w : List ℕ)
    (z : run w (2*i+1) = 0) :
    run (w ++ pairCode t f m) (2*i) = (if f i then cos (t*angle35) else 1)*run w (2*i) := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [pairCode,← List.append_assoc]
    by_cases h : i=m
    · subst m
      have q := codeAway t f i (2*i+1) (by omega) w
      rw [(poweredPair _ _ _ (q.trans z)).1,codeAway _ _ _ _ le_rfl]
      split <;> simp
    rw [poweredAway _ _ _ _ (by omega) (by omega),ih (by omega)]

def strongPulse (k T : ℕ) (b : ℝ) :=
  ∃ w : List ℕ, w.length ≤ T ∧ ValidWord k w ∧ b ≤ |run w (k-1)|

theorem positiveWrites (b : ℝ) (bp : 0 ≤ b) (bh : b < 1) :
    ∃ t : ℕ, ∀ n m T H : ℕ, 2*m ≤ n → H+m*t ≤ T →
      (∀ i : Fin m, strongPulse (2*i.val+1) H b) → SignWords n T m (b*b) := by
  obtain ⟨t,ht⟩ := negativePower35 b bp bh
  refine ⟨t,?_⟩
  intro n m T H cap time pulses
  choose read l v hit using pulses
  let flag := fun (x : Bits m) (j : ℕ) =>
    if h : j<m then decide (sg x ⟨j,h⟩ * run (read ⟨j,h⟩) (2*j) < 0) else false
  refine ⟨fun x => pairCode t (flag x) m,read,fun i => 2*i.val,
    fun x => (codeBudget _ _ _).1.trans (by omega),fun i => by dsimp; omega,?_⟩
  intro x i
  obtain ⟨a,c⟩ := codeBudget t (flag x) m
  refine ⟨by dsimp; rw [List.length_append]; have := l i; omega,?_,?_⟩
  · intro k hk
    rcases List.mem_append.mp hk with h|h
    · have := v i k h; omega
    have := c k h; omega
  rw [codeSite _ _ _ _ i.isLt _ (beyondWord (by omega) (v i) _ le_rfl)]
  have ab : b ≤ |sg x i * run (read i) (2*i.val)| := by
    rw [abs_mul]
    have u : |sg x i| = 1 := by unfold sg; split <;> norm_num
    rw [u,one_mul]
    simpa using hit i
  simp only [flag,dite_eq_left i.isLt,decide_eq_true_eq]
  split
  next h =>
    rw [abs_of_neg h] at ab
    linarith only [mul_le_mul_of_nonneg_left ab bp,mul_le_mul_of_nonpos_right ht h.le]
  next h =>
    rw [abs_of_nonneg (le_of_not_gt h)] at ab
    rw [one_mul]
    exact (mul_le_of_le_one_right bp bh.le).trans ab
end
end RotationMemory

namespace RotationMemory
open HorizonProof Real Finset
noncomputable section

open scoped Classical in
def reachSet (T : ℕ) := (range (T+2)).filter (fun k => 1 ≤ k ∧ strongPulse k T (1/2))
theorem reachOne (T : ℕ) : 1 ∈ reachSet T := by
  classical
  exact mem_filter.mpr ⟨mem_range.mpr (Nat.succ_lt_succ (Nat.zero_lt_succ T)),le_rfl,[],by simp,by simp [ValidWord],
    by norm_num [run,start]⟩

def reachRadius (T : ℕ) := (reachSet T).max' ⟨1,reachOne T⟩

theorem reachSpec (T : ℕ) :
    IsGreatest {k | 1 ≤ k ∧ strongPulse k T (1/2)} (reachRadius T) ∧ reachRadius T ≤ T+1 := by
  classical
  have h : reachRadius T ∈ reachSet T := max'_mem _ _
  obtain ⟨s,p⟩ := mem_filter.mp h
  refine ⟨⟨p,?_⟩,Nat.le_of_lt_succ (mem_range.mp s)⟩
  rintro k ⟨a,w,l,v,b⟩
  apply le_max'
  refine mem_filter.mpr ⟨mem_range.mpr ?_,a,w,l,v,b⟩
  by_contra! big
  rw [cone w (by omega),abs_zero] at b
  norm_num at b

def witness (n T m : ℕ) (e : ℝ) :=
  m ≤ n ∧ (m ≤ reachRadius T ∨ ¬CloseRows n T m e)

theorem witnessBound {n T m : ℕ} {e : ℝ} (he : 0 ≤ e) (h : witness n T m e) :
    m ≤ T+1 := by
  rcases h.2 with a|a
  · exact a.trans (reachSpec T).2
  by_contra! big
  apply a
  intro w l _ i _
  rw [HorizonProof.truncate w m (by omega),sub_self,abs_zero]
  positivity

/-- Only a classical propagation question remains. The writer and radius need no certificates. -/
theorem pulseComparison (e b : ℝ) (he : 0 ≤ e) (small : e < 1/2)
    (half : 1/2 ≤ b) (bh : b < 1) (gap : 2*e < b*b) (C : ℕ)
    (window : ∀ n T m, 3 ≤ n → witness n T m e →
      ∀ k, 1 ≤ k → C*k ≤ m → strongPulse k (T/2) b) :
    ∃ B : ℕ, 1 ≤ B ∧ ∀ n T : ℕ, 3 ≤ n →
      (min n (reachRadius T):ℝ) ≤ B*(96/(b*b-2*e)^2+1)*(log (levels n T e)/log 2) ∧
      log (levels n T e)/log 2 ≤ B*(min n (reachRadius T):ℝ) := by
  classical
  obtain ⟨t,make⟩ := positiveWrites b (by linarith) bh
  let B := 2*(C+t+1)
  have cp : 2*C ≤ B := by unfold B; omega
  have tp : 2*t ≤ B := by unfold B; omega
  have bp : 2 ≤ B := by unfold B; omega
  refine ⟨B,by omega,?_⟩
  intro n T hn
  let S := (range (n+1)).filter (fun m => witness n T m e)
  have one : 1 ∈ S := mem_filter.mpr ⟨mem_range.mpr (by omega),by omega,Or.inl (reachSpec T).1.1.1⟩
  let M := S.max' ⟨1,one⟩
  have h : witness n T M e := (mem_filter.mp (max'_mem S ⟨1,one⟩)).2
  have mh := witnessBound he h
  have mn := h.1
  let u := (M-1)/B
  have uB : B*u ≤ M-1 := Nat.mul_div_le _ _
  have uc := (Nat.mul_le_mul_right u cp).trans uB
  have ut := (Nat.mul_le_mul_right u tp).trans uB
  have us := (Nat.mul_le_mul_right u bp).trans uB
  have access (k : ℕ) (p : 1 ≤ k) (q : k ≤ 2*u) : strongPulse k (T/2) b := by
    apply window n T M hn h k p
    have a := Nat.mul_le_mul_left C q
    rw [← mul_assoc,mul_comm C 2] at a
    omega
  have signs : SignWords n T u (b*b) := by
    apply make n u T (T/2) (by omega)
    · rw [mul_comm u t]
      rw [mul_assoc 2 t u] at ut
      omega
    intro i
    exact access _ (by omega) (by omega)
  have reach : u+1 ≤ reachRadius T := by
    by_cases z : u = 0
    · simpa [z] using (reachSpec T).1.1.1
    obtain ⟨w,l,v,d⟩ := access (u+1) (by omega) (by omega)
    exact (reachSpec T).1.2 ⟨by omega,w,by omega,v,half.trans d⟩
  apply fromWords hn he small gap (by omega : 1 ≤ B) (Nat.succ_pos u) reach signs
  intro m p q
  have a : m ≤ M := le_max' S m (mem_filter.mpr ⟨mem_range.mpr (by omega),p,q⟩)
  have d : M-1 < B*(u+1) := (Nat.div_lt_iff_lt_mul (by omega : 0<B)).mp
    (show (M-1)/B < u+1 by exact Nat.lt_succ_self u) |>.trans_eq (Nat.mul_comm _ _)
  exact a.trans (show M ≤ B*(u+1) by omega)
end
end RotationMemory

namespace RotationMemory
open Real HorizonProof
noncomputable section

theorem quarter35 (a : ℝ) (ha : 0 ≤ a) (h : a < 1) :
    ∃ t : ℕ, a ≤ |sin (t*angle35)| := by
  obtain ⟨n,z,p,b⟩ := smallStep35 (arccos a) (arccos_pos.mpr h)
  let d := (n:ℝ)*angle35-z*(2*π)
  let k := ⌊(π/2)/|d|⌋₊
  have l : (k:ℝ)*|d| ≤ π/2 := (le_div_iff₀ p).mp (Nat.floor_le (by positivity))
  have u : π/2 < ((k:ℝ)+1)*|d| := (div_lt_iff₀ p).mp (Nat.lt_floor_add_one _)
  have e : cos ((k:ℝ)*|d|) = cos ((↑(k*n):ℝ)*angle35) := by
    rw [← abs_of_nonneg (Nat.cast_nonneg k : (0:ℝ) ≤ k),← abs_mul,cos_abs]
    unfold d
    rw [show (k:ℝ)*((n:ℝ)*angle35-z*(2*π)) = (↑(k*n):ℝ)*angle35 - (↑((k:ℤ)*z):ℝ)*(2*π)
      by push_cast; ring,cos_sub_int_mul_two_pi]
  refine ⟨k*n,?_⟩
  have q := cos_le_cos_of_nonneg_of_le_pi (sub_nonneg.mpr l) (arccos_le_pi a)
    (show π/2-(k:ℝ)*|d| ≤ arccos a by change |d| < _ at b; linarith)
  rw [cos_pi_div_two_sub,cos_arccos (by linarith) h.le] at q
  have x := sin_sq_add_cos_sq ((k:ℝ)*|d|)
  rw [e] at x
  have y := sin_sq_add_cos_sq ((↑(k*n):ℝ)*angle35)
  nlinarith [sq_abs (sin ((↑(k*n):ℝ)*angle35)),abs_nonneg (sin ((↑(k*n):ℝ)*angle35))]

def march (t : ℕ) : ℕ → List ℕ
  | 0 => []
  | k+1 => march t k ++ List.replicate t k

theorem marchSpec (t k : ℕ) :
    (march t k).length = k*t ∧ ValidWord (k+1) (march t k) ∧
    |run (march t k) k| = |sin (t*angle35)|^k := by
  induction k with
  | zero => simp [march,ValidWord,run,start]
  | succ k ih =>
    rw [march]
    refine ⟨by simp [ih.1,Nat.succ_mul],?_,?_⟩
    · intro j hj
      rcases List.mem_append.mp hj with h|h
      · exact (ih.2.1 j h).trans (Nat.lt_succ_self _)
      have := (List.mem_replicate.mp h).2
      omega
    rw [(poweredPair k t _ (beyondWord (by omega) ih.2.1 _ le_rfl)).2,abs_mul,abs_neg,
      ih.2.2,pow_succ,mul_comm]

theorem allShorter (n : ℕ) (b : ℝ) (bp : 0 ≤ b) (bh : b < 1) :
    ∃ t : ℕ, ∀ k, 1 ≤ k → k ≤ n → strongPulse k (n*t) b := by
  let δ := (1-b)/((n:ℝ)+1)
  have dp : 0 < δ := by unfold δ; positivity
  have dl : δ ≤ 1 := by
    unfold δ
    rw [div_le_iff₀ (by positivity)]
    linarith [Nat.cast_nonneg (α:=ℝ) n]
  obtain ⟨t,h⟩ := quarter35 (1-δ) (by linarith) (by linarith)
  have w (j : ℕ) : 1-j*δ ≤ |sin (t*angle35)|^j := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ]
      push_cast
      have q := mul_le_mul ih h (sub_nonneg.mpr dl) (by positivity)
      nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) j) (sq_nonneg δ)]
  refine ⟨t,?_⟩
  rintro (_|j) l u
  · omega
  obtain ⟨len,v,hit⟩ := marchSpec t j
  refine ⟨march t j,len.trans_le (Nat.mul_le_mul_right t (by omega)),v,?_⟩
  rw [Nat.add_sub_cancel,hit]
  have c : ((n:ℝ)+1)*δ = 1-b := mul_div_cancel₀ _ (by positivity)
  have a : (j:ℝ) ≤ n := by exact_mod_cast (show j ≤ n by omega)
  linarith [mul_le_mul_of_nonneg_right a dp.le,w j]

theorem eventualScaling (e : ℝ) (he : 0 ≤ e) (small : e < 1/2) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 3 ≤ n → ∃ T₀ : ℕ, ∀ T : ℕ, T₀ ≤ T →
      n ≤ reachRadius T ∧
      c*n ≤ log (levels n T e)/log 2 ∧ log (levels n T e)/log 2 ≤ (n:ℝ)/2 := by
  let b := (3+2*e)/4
  have bp : 1/2 ≤ b := by unfold b; linarith
  have bh : b < 1 := by unfold b; linarith
  have gap : 2*e < b*b := by unfold b; nlinarith [sq_nonneg (1-2*e)]
  obtain ⟨s,write⟩ := positiveWrites b (by linarith) bh
  refine ⟨(b*b-2*e)^2/288,by have := sub_pos.mpr gap; positivity,?_⟩
  intro n hn
  obtain ⟨t,all⟩ := allShorter n b (by linarith) bh
  refine ⟨n*t+n/2*s,?_⟩
  intro T h
  obtain ⟨w,l,v,d⟩ := all n (by omega) le_rfl
  have code := write n (n/2) T (n*t) (by omega) h (fun i => all _ (by omega) (by omega))
  obtain ⟨a,u⟩ := sandwich hn he small gap code (by omega : 2 ≤ n) (closeAll n T e he)
  refine ⟨(reachSpec T).1.2 ⟨by omega,w,by omega,v,bp.trans d⟩,?_,u.trans ?_⟩
  · have y : (n:ℝ) ≤ 3*↑(n/2:ℕ) := by exact_mod_cast (show n ≤ 3*(n/2) by omega)
    linarith only [a,mul_le_mul_of_nonneg_right y (sq_nonneg (b*b-2*e))]
  · rw [le_div_iff₀ (by norm_num : (0:ℝ)<2)]
    exact_mod_cast (show n/2*2 ≤ n by omega)
end
end RotationMemory
end

/- Price -/
section
namespace Transport.Pulse
open Finset
theorem linearPrecision {α : Type} [Fintype α] [Nonempty α]
    (hit : α → ℕ → ℕ) (b T C : ℕ)
    (budget : (∑ i, ∑ j ∈ Finset.range b, hit i j) ≤ T)
    (capacity : 40*C ≤ Fintype.card α) (blocks : Fintype.card α*b ≤ T)
    (size : 6 ≤ b) :
    2*C*b^2 ≤ T ∨
    ∃ i, ∀ d, 2*d ≤ b → ∃ j, j+d < b ∧
      2*(C*((∑ k ∈ Finset.range b, hit i k) +
        (hit i j + hit i (j+d) + 1)^2 + (b+6))) ≤ T := by
  by_cases fast : 2*C*b^2 ≤ T
  · exact Or.inl fast
  right
  obtain ⟨i,cheapBlock,h⟩ := windowSelection hit b T budget
  refine ⟨i,fun d hd => ?_⟩
  obtain ⟨j,hj,light⟩ := h d (by omega)
  let B := Fintype.card α
  let H := hit i j + hit i (j+d)
  have small : H < b := by
    by_contra! h'
    have q := Nat.mul_le_mul_left B (Nat.mul_le_mul_left (b-d) h')
    have w := Nat.mul_le_mul_right b (show b ≤ 2*(b-d) by omega)
    have g := Nat.mul_le_mul_left B w
    have r := Nat.mul_le_mul_right (b^2) capacity
    change B*((b-d)*H) ≤ 2*T at light
    change 40*C*b^2 ≤ B*b^2 at r
    nlinarith only [q,g,r,light,fast,Nat.zero_le T]
  have bp : 0<B := Fintype.card_pos
  have cap : 40*C ≤ B := capacity
  have p : 0 < B*b := Nat.mul_pos bp (by omega)
  refine ⟨j,hj,?_⟩
  rw [sq]
  exact halfTime B b (B*b) T C d H _ (H+1) (by omega) blocks size
    (by nlinarith) cheapBlock hd light
    (Nat.mul_le_mul cap (show H+1 ≤ b by omega)) p
end Transport.Pulse

namespace RotationMemory
open Real HorizonProof Transport.Pulse
noncomputable section

def readyAt (n T R j : ℕ) (a : ℝ) := j ≤ R ∧ SignWords n T (j-1) a

theorem pricedComparison {n T R C B : ℕ} {e a : ℝ}
    (hn : 3 ≤ n) (he : 0 ≤ e) (small : e < 1/2) (gap : 2*e<a)
    (hr : 1 ≤ R) (cp : 0<C) (big : 40*C ≤ B)
    (costs : ∀ m, m ≤ n → (m ≤ R ∨ ¬ CloseRows n T m e) → 12*B ≤ m →
      ∃ b : ℕ, 6 ≤ b ∧ m ≤ 2*B*b ∧ B*b ≤ T ∧
      ∃ hit : Fin B → ℕ → ℕ, (∑ i, ∑ j ∈ Finset.range b, hit i j) ≤ T ∧
        (2*C*b^2 ≤ T → readyAt n T R (b/2) a) ∧
        ((∃ i, ∀ d, 2*d ≤ b → ∃ j, j+d < b ∧
          2*(C*((∑ k ∈ Finset.range b, hit i k) +
            (hit i j + hit i (j+d) + 1)^2 + (b+6))) ≤ T) →
              readyAt n T R (b/2) a)) :
    (min n R:ℝ) ≤ (↑(12*B:ℕ):ℝ)*(96/(a-2*e)^2+1)*(log (levels n T e)/log 2) ∧
    log (levels n T e)/log 2 ≤ (↑(12*B:ℕ):ℝ)*(min n R:ℝ) := by
  classical
  have : NeZero B := ⟨by omega⟩
  let S := (Finset.range (R+1)).filter fun j => readyAt n T R j a
  have one : 1 ∈ S := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hr,fun _ => [],fun _ => [],
      fun _ => 0,fun _ => by simp,fun i => Fin.elim0 i,fun _ i => Fin.elim0 i⟩
  let J := S.max' ⟨1,one⟩
  have p : 1 ≤ J := Finset.le_max' _ _ one
  have hJ : readyAt n T R J a := (Finset.mem_filter.mp (Finset.max'_mem S ⟨1,one⟩)).2
  apply fromWords hn he small gap (by omega : 1 ≤ 12*B) p hJ.1 hJ.2
  intro m mn w
  by_cases large : 12*B ≤ m
  · obtain ⟨b,s,c,t,hit,q,f,g⟩ := costs m mn w large
    have u := linearPrecision hit b T C q (by simpa using big) (by simpa using t) s
    have ready := u.elim f g
    have k : b/2 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le ready.1),ready⟩
    have l : b/2 ≤ J := Finset.le_max' _ _ k
    have hh := Nat.mul_le_mul_left (2*B) (show b ≤ 6*J by omega)
    exact c.trans (hh.trans_eq (by ring))
  exact (le_of_not_ge large).trans (Nat.le_mul_of_pos_right _ p)
end
end RotationMemory
end

/- Witness -/
section
namespace RotationMemory
open Finset HorizonProof Transport Transport.Pulse
noncomputable section
variable {N n m T : ℕ} {e : ℝ}

def orient (N : ℕ) (w : List ℕ) : Fin N → ℝ :=
  fun i => (-1:ℝ)^i.val * run w i.val

theorem orientGate (w : List ℕ) (k : ℕ) (h : k+1 < N) :
    Gate (⟨k,by omega⟩ : Fin N) ⟨k+1,h⟩ (orient N w) (orient N (w++[k])) := by
  rw [show orient N (w++[k]) = fun i => (-1:ℝ)^i.val * turn k (run w) i.val by
    unfold orient; rw [HorizonProof.append]]
  constructor
  · simp [orient,turn,pow_succ]; ring
  · simp [orient,turn,pow_succ]; ring
  intro i a b
  have x : i.val ≠ k := fun h => a (Fin.ext h)
  have y : i.val ≠ k+1 := fun h => b (Fin.ext h)
  simp [orient,turn,x,y]

theorem orientUnit (np : 0<N) (w : List ℕ) (h : ValidWord N w) :
    Transport.energy (orient N w) = 1 := by
  induction w using List.reverseRecOn with
  | nil =>
    unfold Transport.energy
    rw [sum_eq_single (⟨0,np⟩ : Fin N)]
    · simp [orient,run,start]
    · intro i _ ne
      simp [orient,run,start,show i.val ≠ 0 from fun e => ne (Fin.ext e)]
    simp
  | append_singleton w k ih =>
    have a := orientGate w k (h k (by simp))
    exact (a.preserve (by simp [Fin.ext_iff])).symm.trans (ih fun i p => h i (by simp [p]))

def cutAt (d : ℕ) (w : List ℕ) := w.filter fun k => decide (k+1 < d)
def traceAt (np : 0<N) (w : List ℕ) (h : ValidWord N w) (d t : ℕ) : Pair (Fin N) :=
  ⟨orient N (w.take t),orient N (cutAt d (w.take t)),
    orientUnit np _ (fun i a => h i (List.mem_of_mem_take a)),
    orientUnit np _ (fun i a => h i (List.mem_of_mem_take (List.mem_filter.mp a).1))⟩

def edgeAt (w : List ℕ) (t : ℕ) := w[t]?.getD 0
theorem edgeAtBound (w : List ℕ) (h : ValidWord N w) (t : ℕ) (l : t<w.length) :
    edgeAt w t+1 < N := by
  simp only [edgeAt,List.getElem?_eq_getElem l,Option.getD_some]
  exact h _ (List.getElem_mem _)

theorem traceStep (np : 0<N) (w : List ℕ) (h : ValidWord N w) (d : ℕ)
    (q : Fin N) (qd : q.val<d) (t : ℕ) (l : t<w.length) :
    let b := edgeAtBound w h t l
    Step q ⟨edgeAt w t,by omega⟩ ⟨edgeAt w t+1,b⟩ (traceAt np w h d t) (traceAt np w h d (t+1)) := by
  have b := edgeAtBound w h t l
  have a : w.take (t+1) = w.take t ++ [edgeAt w t] := by
    rw [List.take_succ_eq_append_getElem l]; simp [edgeAt,l]
  refine ⟨rfl,?_,?_⟩
  · change Gate _ _ (orient N (w.take t)) (orient N (w.take (t+1)))
    rw [a]
    exact orientGate _ _ b
  change Gate _ _ (orient N (cutAt d (w.take t))) (orient N (cutAt d (w.take (t+1)))) ∨
    (q < (⟨edgeAt w t+1,b⟩ : Fin N) ∧ orient N (cutAt d (w.take t)) = orient N (cutAt d (w.take (t+1))))
  by_cases k : edgeAt w t+1 < d
  · left
    rw [a,show cutAt d (w.take t ++ [edgeAt w t]) = cutAt d (w.take t) ++ [edgeAt w t] by simp [cutAt,k]]
    exact orientGate _ _ b
  exact Or.inr ⟨by change q.val < edgeAt w t+1; omega,by simp [a,cutAt,k]⟩

def detected (m : ℕ) (e : ℝ) (x : Pair (Fin N)) :=
  (∃ i, 2*e ≤ |x.a i-x.b i|) ∨ (∃ i, m ≤ i.val+1 ∧ e^2 ≤ center x i ^ 2)

theorem actualTrace (he : 0 ≤ e) (small : e < 1/2) (_mp : 1 ≤ m) (h : witness n T m e) :
    ∃ (N : ℕ) (np : 0<N) (w : List ℕ) (v : ValidWord N w) (d : ℕ),
      m ≤ N ∧ m ≤ d ∧ w.length ≤ T ∧ detected m e (traceAt np w v d w.length) := by
  rcases h with ⟨mn,a|a⟩
  · obtain ⟨p,w,l,v,b⟩ := (reachSpec T).1.1
    let R := reachRadius T
    change 1 ≤ R at p
    change ValidWord R w at v
    let i : Fin R := ⟨R-1,by omega⟩
    refine ⟨R,p,w,v,R,a,a,l,Or.inr ⟨i,?_,?_⟩⟩
    · change m ≤ R-1+1
      change m ≤ R at a
      omega
    have eq : cutAt R w = w := List.filter_eq_self.mpr fun k hk => decide_eq_true (v k hk)
    have c : center (traceAt p w v R w.length) i = orient R w i := by
      simp [center,mid,traceAt,eq]
    rw [c,← sq_abs (orient R w i)]
    have t : |orient R w i| = |run w (R-1)| := by simp [orient,i,abs_mul,abs_pow]
    rw [t]
    exact pow_le_pow_left₀ he (small.le.trans b) 2
  · unfold CloseRows at a
    push Not at a
    obtain ⟨w,l,v,i,j,b⟩ := a
    let k : Fin n := ⟨i,j⟩
    refine ⟨n,by omega,w,v,m,mn,le_rfl,l,Or.inl ⟨k,?_⟩⟩
    simp only [traceAt,orient,List.take_length,← mul_sub,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
    rw [abs_sub_comm]
    exact b.le

def lowerEdge (np : 0<N) (w : List ℕ) (h : ValidWord N w) (t : ℕ) : Fin N :=
  if l : t<w.length then ⟨edgeAt w t,by have := edgeAtBound w h t l; omega⟩ else ⟨0,np⟩
def upperEdge (np : 0<N) (w : List ℕ) (h : ValidWord N w) (t : ℕ) : Fin N :=
  if l : t<w.length then ⟨edgeAt w t+1,edgeAtBound w h t l⟩ else ⟨0,np⟩

def windowPath (np : 0<N) (w : List ℕ) (h : ValidWord N w) (p q : Fin N) (e : ℝ) :=
  ∃ (f : ℕ → Frame (Fin N)) (A : ∀ k, Lift (f k)),
    (A 0).l = 1 ∧ (A 0).r = 0 ∧ (∀ k, (f 0).x k = 0) ∧
    (∀ k, Valid (f k)) ∧ (∀ k i, (i ≤ p ∨ q < i) → (f k).x i = 0) ∧
    (∀ k < w.length, Ideal p q (lowerEdge np w h k) (upperEdge np w h k) (A k) (A (k+1))) ∧
    e ≤ (A w.length).r

theorem actualWindows (he : 0 ≤ e) (small : e < 1/2) (mp : 1 ≤ m) (h : witness n T m e) :
    ∃ (N : ℕ) (np : 0<N) (w : List ℕ) (v : ValidWord N w),
      m ≤ N ∧ w.length ≤ T ∧ ∀ p q : Fin N, p < q → q.val+1 < m → windowPath np w v p q e := by
  obtain ⟨N,np,w,v,d,mn,md,l,hit⟩ := actualTrace he small mp h
  refine ⟨N,np,w,v,mn,l,?_⟩
  intro p q pq qm
  let P := traceAt np w v d
  have steps (t) (a : t<w.length) : Step q (lowerEdge np w v t) (upperEdge np w v t) (P t) (P (t+1)) := by
    simp only [lowerEdge,upperEdge,dite_eq_left a]
    exact traceStep np w v d q (by omega) t a
  have start : Transport.energy (L p (center (P 0))) = 1 := by
    have eq : L p (center (P 0)) = orient N [] := by
      funext i
      by_cases k : i ≤ p
      · simp [P,traceAt,center,mid,L,Transport.Pulse.mask,k,cutAt]
      have a : i.val ≠ 0 := by omega
      simp [L,Transport.Pulse.mask,k,orient,run,HorizonProof.start,a]
    rw [eq]
    exact orientUnit np [] (by simp [ValidWord])
  have endp : (∃ k, 2*e ≤ |(P w.length).a k - (P w.length).b k|) ∨
      (∃ k, q < k ∧ e^2 ≤ center (P w.length) k ^ 2) := by
    rcases hit with a|⟨i,b,c⟩
    · exact .inl a
    exact .inr ⟨i,by omega,c⟩
  obtain ⟨f,A,a,b,c,x,u,s,r⟩ := transfer pq P w.length _ _ steps start e he endp
  refine ⟨f,A,a,b,c,u,?_,s,r⟩
  intro k i out
  rw [x]
  have no : ¬(p < i ∧ i≤q) := by omega
  simp [M,Transport.Pulse.mask,no]

def hits (w : List ℕ) (j : ℕ) :=
  ∑ t ∈ range w.length, if edgeAt w t = j then 1 else 0

theorem totalHits (w : List ℕ) (B b : ℕ) :
    (∑ i : Fin B, ∑ j ∈ range b, hits w (i.val*b+j)) ≤ w.length := by
  rw [Fin.sum_univ_eq_sum_range (fun i => ∑ j ∈ range b, hits w (i*b+j))]
  have eq (a : ℕ) : (∑ i ∈ range a, ∑ j ∈ range b, hits w (i*b+j)) =
      ∑ k ∈ range (a*b), hits w k := by
    induction a with
    | zero => simp
    | succ a ih => rw [sum_range_succ,ih,Nat.succ_mul,sum_range_add]
  rw [eq]
  unfold hits
  rw [sum_comm]
  calc
    _ ≤ ∑ _t ∈ range w.length, 1 := by
      apply sum_le_sum
      intro t _
      rw [sum_ite_eq]
      split <;> simp
    _ = _ := by simp

theorem pulseLater {k U : ℕ} {a : ℝ} (h : strongPulse k U a) (le : U ≤ T) : strongPulse k T a := by
  obtain ⟨w,l,v,r⟩ := h
  exact ⟨w,l.trans le,v,r⟩

def directCost (C : ℕ) (a : ℝ) :=
  ∀ b k : ℕ, 1 ≤ k → k ≤ b → strongPulse k (C*b^2) a

def localCost (C : ℕ) (e a : ℝ) :=
  ∀ (N : ℕ) (np : 0<N) (w : List ℕ) (v : ValidWord N w) (p q : Fin N),
    p < q → windowPath np w v p q e →
    ∀ (u b : ℕ), u ≤ p.val → q.val < u+b →
    strongPulse (q.val-p.val+6)
      (C*((∑ j ∈ range b, hits w (u+j)) + (hits w p.val + hits w q.val + 1)^2 + (b+6))) a

theorem compileWindow {a : ℝ} {C B : ℕ} (he : 0 ≤ e) (small : e < 1/2)
    (cp : 0<C) (big : 100*C ≤ B) (direct : directCost C a) (localize : localCost C e a)
    (h : witness n T m e) (k : ℕ) (kp : 1 ≤ k) (len : (12*B)*k ≤ m) :
    strongPulse k (T/2) a := by
  have bp : 0 < B := by omega
  have mid : 12*B ≤ m := (Nat.le_mul_of_pos_right _ kp).trans len
  let b := (m-1)/B
  have ub : B*b ≤ m-1 := Nat.mul_div_le _ _
  have u := witnessBound he h
  have lo : 6 ≤ b := (Nat.le_div_iff_mul_le bp).mpr (by omega)
  have kl : 2*k ≤ b := by
    apply (Nat.le_div_iff_mul_le bp).mpr
    rw [mul_assoc]
    rw [mul_assoc, mul_comm B k] at len
    omega
  have : NeZero B := ⟨bp.ne'⟩
  obtain ⟨N,np,w,v,mn,l,paths⟩ := actualWindows he small (by omega) h
  have costs := linearPrecision (α:=Fin B) (fun i j => hits w (i.val*b+j)) b T C
    ((totalHits w B b).trans l) (by rw [Fintype.card_fin]; omega)
    (by rw [Fintype.card_fin]; omega) lo
  by_cases tiny : k ≤ 6
  · apply pulseLater (direct 6 k kp tiny)
    rw [Nat.le_div_iff_mul_le (by norm_num : 0<2)]
    norm_num
    omega
  rcases costs with fast|⟨i,get⟩
  · apply pulseLater (direct b k kp (by omega))
    rw [Nat.le_div_iff_mul_le (by norm_num : 0<2)]
    exact le_trans (le_of_eq (by ring)) fast
  obtain ⟨j,jb,price⟩ := get (k-6) (by omega)
  have block : i.val*b+b ≤ B*b := by
    simpa [Nat.succ_mul] using Nat.mul_le_mul_right b i.isLt
  let p : Fin N := ⟨i.val*b+j,by omega⟩
  let q : Fin N := ⟨i.val*b+(j+(k-6)),by omega⟩
  have pq : p < q := by unfold p q; simp only [Fin.mk_lt_mk]; omega
  have path := paths p q pq (by unfold q; simp; omega)
  have z := localize N np w v p q pq path (i.val*b) b (by simp [p]) (by simp [q,jb])
  rw [show q.val-p.val+6=k by unfold p q; simp only; omega] at z
  apply pulseLater z
  rw [Nat.le_div_iff_mul_le (by norm_num : 0<2),mul_comm]
  exact price

theorem scalingFromLocal {a : ℝ} {C : ℕ} (he : 0 ≤ e) (small : e < 1/2)
    (half : 1/2 ≤ a) (ah : a < 1) (gap : 2*e < a*a)
    (cp : 0<C) (direct : directCost C a) (localize : localCost C e a) :
    ∃ B : ℕ, 1 ≤ B ∧ ∀ n T : ℕ, 3 ≤ n →
      (min n (reachRadius T):ℝ) ≤ B*(96/(a*a-2*e)^2+1)*(Real.log (levels n T e)/Real.log 2) ∧
      Real.log (levels n T e)/Real.log 2 ≤ B*(min n (reachRadius T):ℝ) :=
  pulseComparison e a he small half ah gap (12*(100*C))
    (fun _ _ _ _ h => compileWindow he small cp le_rfl direct localize h)
end
end RotationMemory
end

/- Compile -/
section
namespace RotationMemory
open Finset HorizonProof Transport Transport.Pulse
noncomputable section
variable {N n m T : ℕ} {e : ℝ}

def nearRow (w : List ℕ) (x : Transport.Pulse.Vec n) (r : ℝ) :=
  Transport.energy (fun i => orient n w i - x i) ≤ r^2

def planeStep (k : ℕ) (x y : Transport.Pulse.Vec n) :=
  ∃ (i j : Fin n), i.val = k ∧ j.val = k+1 ∧
    (∀ t, t ≠ i → t ≠ j → x t = y t) ∧
    x i^2+x j^2 = y i^2+y j^2 ∧ x i^2+x j^2 ≤ 1

/-- One approximate plane turn on a chain with at least three available sites. -/
def turnCost (K : ℕ) (δ : ℝ) := ∀ n : ℕ, 3 ≤ n → ∀ (k : ℕ) (x y : Transport.Pulse.Vec n),
  planeStep k x y → (∀ i, x i ^ 2 ≤ 1) → ∀ (s : ℕ) (w : List ℕ) (r : ℝ), ValidWord n w → 0 ≤ r → nearRow w x r →
    ∃ v : List ℕ, ValidWord n v ∧ v.length ≤ w.length + K*(s+1) ∧
      nearRow v y (r+δ/((s:ℝ)+1))

theorem nearHit (w : List ℕ) (x : Transport.Pulse.Vec n) (i : Fin n) {r : ℝ} (p : 0 ≤ r)
    (h : nearRow w x r) : x i-r ≤ |run w i.val| := by
  have a := (coordinate _ i).trans h
  change (orient n w i - x i)^2 ≤ r^2 at a
  have b : |orient n w i| = |run w i.val| := by simp [orient,abs_mul,abs_pow]
  rw [← b]
  nlinarith [le_abs_self (orient n w i)]

theorem nearGate (w : List ℕ) (x y : Transport.Pulse.Vec n) {r : ℝ} (h : nearRow w x r)
    (i j : Fin n) (a : j.val = i.val+1) (g : Gate i j x y) :
    nearRow (w++[i.val]) y r := by
  have z : Gate i j (orient n w) (orient n (w++[i.val])) := by
    have b := orientGate w i.val (show i.val+1 < n by omega)
    simpa only [show (⟨i.val+1,by omega⟩ : Fin n) = j from Fin.ext a.symm] using b
  have d : Gate i j (fun t => orient n w t-x t) (fun t => orient n (w++[i.val]) t-y t) := by
    constructor
    · rw [z.fst,g.fst]; ring
    · rw [z.snd,g.snd]; ring
    · intro t u v; rw [z.away t u v,g.away t u v]
  exact (d.preserve (by omega)).symm.trans_le h

def basisAt (n k : ℕ) : Transport.Pulse.Vec n := fun i => if i.val = k then 1 else 0

theorem nearStart (n : ℕ) : nearRow [] (basisAt n 0) 0 := by
  have a : orient n [] = basisAt n 0 := by
    funext i
    by_cases h : i.val = 0 <;> simp [orient,start,run,basisAt,h]
  simp [nearRow,a,Transport.energy]

theorem walkTurn {k : ℕ} (h : k+1<n) : planeStep k (basisAt n k) (basisAt n (k+1)) := by
  refine ⟨⟨k,by omega⟩,⟨k+1,h⟩,rfl,rfl,?_,?_,?_⟩
  · intro i u v
    simp [basisAt,show i.val ≠ k from fun e => u (Fin.ext e),
      show i.val ≠ k+1 from fun e => v (Fin.ext e)]
  · simp [basisAt]
  simp [basisAt]

theorem directFromTurns {a δ : ℝ} {K : ℕ} (ha : 0 ≤ a) (ah : a < 1) (dp : 0 ≤ δ)
    (da : δ ≤ 1-a) (turns : turnCost K δ) :
    ∃ C, 0 < C ∧ directCost C a := by
  obtain ⟨t,q⟩ := allShorter 2 a ha ah
  let C := 2*K+2*t+1
  refine ⟨C,by unfold C; omega,?_⟩
  intro b k kp kb
  by_cases z : k ≤ 2
  · apply pulseLater (q k kp z)
    exact (show 2*t ≤ C by unfold C; omega).trans (Nat.le_mul_of_pos_right _ (pow_pos (by omega : 0 < b) 2))
  let ε := δ/((b:ℝ)+1)
  have ep : 0 ≤ ε := by unfold ε; positivity
  have marchTo (j : ℕ) (l : j < k) : ∃ w, ValidWord k w ∧ w.length ≤ j*(K*(b+1)) ∧
      nearRow w (basisAt k j) (j*ε) := by
    induction j with
    | zero => exact ⟨[],by simp [ValidWord],by simp,by simpa using nearStart k⟩
    | succ j ih =>
      obtain ⟨w,v,len,r⟩ := ih (by omega)
      obtain ⟨u,f,d,h⟩ := turns k (by omega) j _ _ (walkTurn l) (by intro i; unfold basisAt; split <;> norm_num) b w _ v (by positivity) r
      exact ⟨u,f,by rw [Nat.succ_mul]; omega,by push_cast; rw [add_mul,one_mul]; exact h⟩
  obtain ⟨w,v,len,r⟩ := marchTo (k-1) (by omega)
  refine ⟨w,len.trans ?_,v,?_⟩
  · have u := Nat.mul_le_mul (show k-1 ≤ b by omega) (Nat.mul_le_mul_left K (show b+1 ≤ 2*b by omega))
    apply u.trans
    calc
      _ = 2*K*b^2 := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (by unfold C; omega)
  let i : Fin k := ⟨k-1,by omega⟩
  have hit := nearHit w _ i (by positivity) r
  have p : (↑(k-1:ℕ):ℝ) ≤ (b:ℝ)+1 := by exact_mod_cast (show k-1 ≤ b+1 by omega)
  have e := mul_le_mul_of_nonneg_right p ep
  rw [show ((b:ℝ)+1)*ε = δ from mul_div_cancel₀ _ (by positivity)] at e
  have b1 : basisAt k (k-1) i = 1 := by simp [basisAt,i]
  rw [b1] at hit
  exact le_trans (by linarith) hit

variable {p q u v : Fin N} {f g : Frame (Fin N)}
def width (p q : Fin N) := q.val-p.val+2
def packed (p q : Fin N) (A : Lift f) : Transport.Pulse.Vec (width p q) :=
  fun j => if j.val = 0 then A.l else if j.val = q.val-p.val+1 then A.r
    else if h : p.val+j.val < N then f.x ⟨p.val+j.val,h⟩ else 0

theorem packedInner (A : Lift f) (i : Fin N) (l : p < i) (r : i ≤ q)
    (j : Fin (width p q)) (e : j.val = i.val-p.val) :
    packed p q A j = f.x i := by
  have a : p.val+j.val = i.val := by omega
  have b : (⟨p.val+j.val,by omega⟩ : Fin N) = i := Fin.ext a
  unfold packed
  split
  · omega
  split
  · omega
  split
  · rw [b]
  omega

theorem packedAway (A : Lift f) (B : Lift g) (j : Fin (width p q))
    (hl : j.val = 0 → A.l = B.l) (hr : j.val = q.val-p.val+1 → A.r = B.r)
    (hi : ∀ i : Fin N, i.val = p.val+j.val → f.x i = g.x i) :
    packed p q A j = packed p q B j := by
  unfold packed
  split
  next h => exact hl h
  split
  next h => exact hr h
  split
  · exact hi _ rfl
  rfl

theorem turnEnergy {a b c d : ℝ} (t : Turn a b c d) : a^2+b^2 = c^2+d^2 := by
  obtain ⟨x,y,h,rfl,rfl⟩ := t
  linear_combination -(a^2+b^2)*h

theorem packedStep (pq : p < q) (adj : v.val = u.val+1) (A : Lift f) (B : Lift g)
    (vf : Valid f) (s : Transport.Pulse.Ideal p q u v A B) :
    ((v ≤ p ∨ q < u) ∧ packed p q A = packed p q B) ∨
    ((p < u ∧ v ≤ q) ∧ ∃ i j : Fin (width p q), j.val = i.val+1 ∧
        Gate i j (packed p q A) (packed p q B)) ∨
    ((u = p ∨ u = q) ∧ planeStep (u.val-p.val) (packed p q A) (packed p q B)) := by
  rcases s with ⟨h,x,l,r⟩|⟨h,t,l,r⟩|⟨a,h,r,t⟩|⟨a,h,l,t⟩
  · exact .inl ⟨h,funext fun j => packedAway A B j (fun _ => l) (fun _ => r) (fun i _ => congrFun x i)⟩
  · let i : Fin (width p q) := ⟨u.val-p.val,by unfold width; omega⟩
    let j : Fin (width p q) := ⟨v.val-p.val,by unfold width; omega⟩
    refine .inr (.inl ⟨h,i,j,by unfold i j; simp; omega,?_⟩)
    constructor
    · rw [packedInner B u h.1 (by omega) i rfl,packedInner A u h.1 (by omega) i rfl,
        packedInner A v (by omega) h.2 j rfl,t.fst]
    · rw [packedInner B v (by omega) h.2 j rfl,packedInner A u h.1 (by omega) i rfl,
        packedInner A v (by omega) h.2 j rfl,t.snd]
    intro k ki kj
    apply packedAway _ _ _ (fun _ => l) (fun _ => r)
    intro z eq
    apply t.away z
    · intro e; apply ki; apply Fin.ext; change k.val = u.val-p.val; omega
    intro e; apply kj; apply Fin.ext; change k.val = v.val-p.val; omega
  · subst u
    let i : Fin (width p q) := ⟨0,by unfold width; omega⟩
    let j : Fin (width p q) := ⟨1,by unfold width; omega⟩
    refine .inr (.inr ⟨Or.inl rfl,i,j,by simp [i],by simp [j],?_,?_⟩)
    · intro k ki kj
      apply packedAway _ _ _ (fun e => (ki (Fin.ext e)).elim) (fun _ => r)
      intro z eq
      apply h z
      intro e; apply kj; apply Fin.ext; change k.val = 1; omega
    rw [packedInner A v (by omega) (by omega) j (by simp [j]; omega),
      packedInner B v (by omega) (by omega) j (by simp [j]; omega)]
    simp only [i,packed,↓reduceIte]
    exact ⟨turnEnergy t,by rw [A.lsq]; linarith [vf.2.1,vf.2.2,coordinate f.x v]⟩
  · subst u
    let i : Fin (width p q) := ⟨q.val-p.val,by unfold width; omega⟩
    let j : Fin (width p q) := ⟨q.val-p.val+1,by unfold width; omega⟩
    refine .inr (.inr ⟨Or.inr rfl,i,j,rfl,rfl,?_,?_⟩)
    · intro k ki kj
      apply packedAway _ _ _ (fun _ => l) (fun e => (kj (Fin.ext e)).elim)
      intro z eq
      apply h z
      intro e; apply ki; apply Fin.ext; change k.val = q.val-p.val; omega
    rw [packedInner A q pq le_rfl i rfl,packedInner B q pq le_rfl i rfl]
    simp [j,packed]
    constructor
    · linarith [turnEnergy t]
    rw [A.rsq]
    linarith [vf.1,vf.2.2,coordinate f.x q]

def paid (a b k : ℕ) := ∑ j ∈ range b, if k=a+j then 1 else 0
def ends (p q : Fin N) (k : ℕ) := (if k=p.val then 1 else 0 : ℕ)+(if k=q.val then 1 else 0)

theorem paidPos {a b k : ℕ} (lo : a ≤ k) (hi : k < a+b) : 1 ≤ paid a b k := by
  unfold paid
  exact le_trans (show 1 ≤ (if k=a+(k-a) then 1 else 0 : ℕ) by rw [Nat.add_sub_of_le lo]; simp)
    (single_le_sum (f:=fun j => if k=a+j then (1:ℕ) else 0) (fun j _ => Nat.zero_le _) (mem_range.mpr (by omega)))

theorem packedLe (p q : Fin N) (A : Lift f) (vf : Valid f) (i : Fin (width p q)) :
    packed p q A i ^ 2 ≤ 1 := by
  unfold packed
  split
  · rw [A.lsq]; linarith [vf.2.1,vf.2.2,Transport.nonneg f.x]
  split
  · rw [A.rsq]; linarith [vf.1,vf.2.2,Transport.nonneg f.x]
  split
  next h => linarith [vf.1,vf.2.1,vf.2.2,coordinate f.x ⟨p.val+i.val,h⟩]
  norm_num

theorem compileStep {a b K s : ℕ} {δ r : ℝ} (_dp : 0 ≤ δ) (turns : turnCost K δ)
    (pq : p < q) (ap : a ≤ p.val) (qb : q.val < a+b) (adj : v.val = u.val+1)
    (A : Lift f) (B : Lift g) (vf : Valid f) (step : Transport.Pulse.Ideal p q u v A B)
    (w : List ℕ) (hw : ValidWord (width p q) w) (rp : 0 ≤ r) (hr : nearRow w (packed p q A) r) :
    ∃ z : List ℕ, ValidWord (width p q) z ∧
      z.length ≤ w.length + paid a b u.val + ends p q u.val*(K*(s+1)) ∧
      nearRow z (packed p q B) (r+ends p q u.val*(δ/((s:ℝ)+1))) := by
  rcases packedStep pq adj A B vf step with ⟨out,eq⟩|⟨inside,i,j,h,g⟩|⟨hit,k⟩
  · have zero : ends p q u.val = 0 := by unfold ends; split_ifs <;> omega
    exact ⟨w,hw,by omega,by simpa [zero,← eq] using hr⟩
  · have zero : ends p q u.val = 0 := by unfold ends; split_ifs <;> omega
    have one := paidPos (a:=a) (b:=b) (k:=u.val) (by omega) (by omega)
    refine ⟨w++[i.val],?_,by simp only [List.length_append,List.length_singleton]; omega,?_⟩
    · intro k hk
      rcases List.mem_append.mp hk with l|l
      · exact hw k l
      rw [List.mem_singleton.mp l,← h]
      exact j.isLt
    simpa [zero] using nearGate w _ _ hr i j h g
  · have one : ends p q u.val = 1 := by unfold ends; split_ifs <;> omega
    obtain ⟨z,d,l,h⟩ := turns (width p q) (by unfold width; omega) _ _ _ k (packedLe p q A vf) s w r hw rp hr
    rw [one,one_mul,Nat.cast_one,one_mul]
    exact ⟨z,d,by omega,h⟩

theorem packWord {a b K : ℕ} {δ : ℝ} (dp : 0 ≤ δ) (turns : turnCost K δ)
    (np : 0<N) (w : List ℕ) (v : ValidWord N w) (pq : p < q)
    (ap : a ≤ p.val) (qb : q.val < a+b) (path : windowPath np w v p q e) :
    strongPulse (width p q)
      ((∑ j ∈ range b, hits w (a+j)) + K*(hits w p.val + hits w q.val + 1)^2) (e-δ) := by
  obtain ⟨f,A,l,r,z,good,_,steps,last⟩ := path
  let s := hits w p.val + hits w q.val
  let ε := δ/((s:ℝ)+1)
  have ep : 0 ≤ ε := by unfold ε; positivity
  let I := fun t => ∑ k ∈ range t, paid a b (edgeAt w k)
  let H := fun t => ∑ k ∈ range t, ends p q (edgeAt w k)
  have sim (t : ℕ) (ht : t ≤ w.length) :
      ∃ u : List ℕ, ValidWord (width p q) u ∧ u.length ≤ I t + H t * (K*(s+1)) ∧
      nearRow u (packed p q (A t)) (H t*ε) := by
    induction t with
    | zero =>
      have init : packed p q (A 0) = basisAt (width p q) 0 := by
        funext j
        unfold packed basisAt
        split_ifs <;> simp [l,r,z]
      refine ⟨[],by simp [ValidWord],by simp,?_⟩
      rw [init]
      simpa [H] using nearStart (width p q)
    | succ t ih =>
      obtain ⟨u,d,c,h⟩ := ih (by omega)
      have tl : t < w.length := ht
      have adj : (upperEdge np w v t).val = (lowerEdge np w v t).val+1 := by
        simp [upperEdge,lowerEdge,tl]
      obtain ⟨y,dy,cy,hy⟩ := compileStep (s:=s) dp turns pq ap qb adj (A t) (A (t+1))
        (good t) (steps t tl) u d (by positivity) h
      have ee : (lowerEdge np w v t).val = edgeAt w t := by simp [lowerEdge,tl]
      rw [ee] at cy hy
      have i : I (t+1) = I t + paid a b (edgeAt w t) := sum_range_succ _ _
      have j : H (t+1) = H t + ends p q (edgeAt w t) := sum_range_succ _ _
      refine ⟨y,dy,?_,?_⟩
      · rw [i,j,add_mul]; omega
      rw [j,Nat.cast_add,add_mul]
      exact hy
  obtain ⟨u,d,c,h⟩ := sim w.length le_rfl
  have ie : I w.length = (∑ j ∈ range b, hits w (a+j)) := by
    unfold I paid hits
    rw [sum_comm]
  have he : H w.length = s := by unfold H s hits ends; rw [sum_add_distrib]
  rw [ie,he] at c
  rw [he] at h
  refine ⟨u,c.trans (Nat.add_le_add_left ?_ _),d,?_⟩
  · calc
      _ ≤ (s+1)*(K*(s+1)) := Nat.mul_le_mul_right _ (by omega)
      _ = K*(s+1)^2 := by ring
  let i : Fin (width p q) := ⟨q.val-p.val+1,by unfold width; omega⟩
  have hit := nearHit u _ i (by positivity) h
  have fin : packed p q (A w.length) i = (A w.length).r := by simp [packed,i]
  rw [fin] at hit
  have dlt : ((s:ℝ)+1)*ε = δ := mul_div_cancel₀ _ (by positivity)
  rw [show width p q - 1 = i.val by simp [width,i]]
  exact (show e-δ ≤ (A w.length).r - s*ε by linarith).trans hit

def boostCost (J : ℕ) (b a : ℝ) := ∀ n T : ℕ, 3 ≤ n →
  strongPulse n T b → strongPulse (n+4) (J*(T+n+4)) a

theorem localFromTurns {δ a : ℝ} {K J : ℕ} (dp : 0 ≤ δ) (turns : turnCost K δ)
    (boost : boostCost J (e-δ) a) :
    localCost (J*(K+1)) e a := by
  intro N np w v p q pq path u b up qb
  have z := packWord dp turns np w v pq up qb path
  have pulse := boost _ _ (by unfold width; omega) z
  change strongPulse (width p q+4) _ _
  apply pulseLater pulse
  rw [Nat.mul_assoc J]
  apply Nat.mul_le_mul_left
  let I := ∑ j ∈ range b, hits w (u+j)
  let H := (hits w p.val + hits w q.val + 1)^2
  have l : width p q ≤ b+2 := by unfold width; omega
  change I + K*H + width p q + 4 ≤ (K+1)*(I+H+(b+6))
  nlinarith

theorem scalingFromTurns {δ a : ℝ} {K J : ℕ} (he : 0 ≤ e) (small : e < 1/2)
    (half : 1/2 ≤ a) (ah : a < 1) (gap : 2*e < a*a)
    (dp : 0 ≤ δ) (da : δ ≤ 1-a) (turns : turnCost K δ) (boost : boostCost J (e-δ) a) :
    ∃ B : ℕ, 1 ≤ B ∧ ∀ n T : ℕ, 3 ≤ n →
      (min n (reachRadius T):ℝ) ≤ B*(96/(a*a-2*e)^2+1)*(Real.log (levels n T e)/Real.log 2) ∧
      Real.log (levels n T e)/Real.log 2 ≤ B*(min n (reachRadius T):ℝ) := by
  obtain ⟨C,cp,dc⟩ := directFromTurns (by linarith) ah dp da turns
  have lc := localFromTurns dp turns boost
  apply scalingFromLocal he small half ah gap (show 0<C+J*(K+1) by omega)
  · intro b k p q
    exact pulseLater (dc b k p q) (Nat.mul_le_mul_right _ (by omega))
  intro N np w v p q pq path u b up qb
  exact pulseLater (lc N np w v p q pq path u b up qb) (Nat.mul_le_mul_right _ (by omega))
end
end RotationMemory

namespace RotationMemory
open Finset HorizonProof Transport Transport.Pulse
noncomputable section
abbrev AV (n : ℕ) := Transport.Pulse.Vec n
variable {n : ℕ}

def forwardStep (k : ℕ) (x : AV n) : AV n :=
  if a : k+1 < n then
    fun i => if i.val = k then (3*x ⟨k,by omega⟩ - 4*x ⟨k+1,a⟩)/5
      else if i.val=k+1 then (4*x ⟨k,by omega⟩+3*x ⟨k+1,a⟩)/5 else x i
  else x

theorem forwardGate (k : ℕ) (a : k+1 < n) (x : AV n) :
    Gate ⟨k,by omega⟩ ⟨k+1,a⟩ x (forwardStep k x) := by
  constructor
  · simp [forwardStep,a]
  · simp [forwardStep,a]
  intro i b c
  simp [forwardStep,a,show i.val ≠ k from fun e => b (Fin.ext e),
    show i.val ≠ k+1 from fun e => c (Fin.ext e)]

def execute (u : List ℕ) (x : AV n) := u.foldl (fun y k => forwardStep k y) x

theorem executeAppend (u : List ℕ) (k : ℕ) (x : AV n) :
    execute (u++[k]) x = forwardStep k (execute u x) := by simp [execute]

theorem follow (w u : List ℕ) (h : ValidWord n u) (x : AV n) {r : ℝ}
    (d : nearRow w x r) : nearRow (w++u) (execute u x) r := by
  induction u using List.reverseRecOn with
  | nil => simpa [execute] using d
  | append_singleton u k ih =>
    rw [executeAppend,← List.append_assoc]
    have b := h k (by simp)
    have z := ih (fun j a => h j (by simp [a]))
    exact nearGate (w++u) (execute u x) (forwardStep k (execute u x)) z
      ⟨k,by omega⟩ ⟨k+1,b⟩ rfl (forwardGate k b _)

theorem addError (w : List ℕ) (x y : AV n) {r s : ℝ} (hr : 0 ≤ r) (hs : 0 < s)
    (a : nearRow w x r) (b : Transport.energy (fun i => x i-y i) ≤ s^2) : nearRow w y (r+s) := by
  let u := fun i => orient n w i-x i
  let v := fun i => x i-y i
  change Transport.energy u ≤ r^2 at a
  change Transport.energy v ≤ s^2 at b
  rcases hr.eq_or_lt with z|pos
  · subst r
    have eq : orient n w = x := by
      funext i
      have t := (coordinate u i).trans a
      unfold u at t
      nlinarith
    unfold nearRow
    rw [eq,zero_add]
    exact b
  have h : r*s * Transport.energy (fun i => orient n w i-y i) ≤
      (s^2+r*s)*Transport.energy u + (r^2+r*s)*Transport.energy v := by
    unfold Transport.energy
    rw [mul_sum,mul_sum,mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro i _
    have e : orient n w i-y i = u i+v i := by unfold u v; ring
    dsimp only
    rw [e]
    nlinarith only [sq_nonneg (r*v i-s*u i)]
  unfold nearRow
  apply le_of_mul_le_mul_left _ (mul_pos pos hs)
  linarith only [h,mul_le_mul_of_nonneg_left a (show 0 ≤ s^2+r*s by positivity),
    mul_le_mul_of_nonneg_left b (show 0 ≤ r^2+r*s by positivity)]

def tripleCost (K : ℕ) (δ : ℝ) := ∀ (x y : AV 3), Transport.energy x = Transport.energy y →
  Transport.energy x ≤ 3 → ∀ s : ℕ, ∃ u : List ℕ, ValidWord 3 u ∧ u.length ≤ K*(s+1) ∧
    Transport.energy (fun i => execute u x i-y i) ≤ (δ/((s:ℝ)+1))^2

def embed3 (a : ℕ) (ha : a+3 ≤ n) (i : Fin 3) : Fin n := ⟨a+i.val,by omega⟩
def restrict3 (a : ℕ) (ha : a+3 ≤ n) (x : AV n) : AV 3 := fun i => x (embed3 a ha i)

theorem restrictMove (a : ℕ) (ha : a+3 ≤ n) (k : ℕ) (hk : k+1 < 3) (x : AV n) :
    restrict3 a ha (forwardStep (a+k) x) = forwardStep k (restrict3 a ha x) := by
  funext i
  simp [restrict3,forwardStep,embed3,hk,show a+k+1<n by omega,← add_assoc]
  simp only [show (a+i.val=a+k+1) ↔ i.val=k+1 by omega]

theorem restrictRun (a : ℕ) (ha : a+3 ≤ n) (u : List ℕ) (h : ValidWord 3 u) (x : AV n) :
    restrict3 a ha (execute (u.map (a+·)) x) = execute u (restrict3 a ha x) ∧
      ∀ i : Fin n, (i.val < a ∨ a+3 ≤ i.val) → execute (u.map (a+·)) x i = x i := by
  induction u using List.reverseRecOn with
  | nil => exact ⟨rfl,fun _ _ => rfl⟩
  | append_singleton u k ih =>
    obtain ⟨eq,out⟩ := ih (fun j a => h j (by simp [a]))
    have b := h k (by simp)
    rw [List.map_append,List.map_singleton,executeAppend,executeAppend]
    refine ⟨by rw [restrictMove _ _ _ b,eq],?_⟩
    intro i hv
    simp [forwardStep,show a+k+1 < n by omega,show i.val ≠ a+k by omega,
      show i.val ≠ a+k+1 by omega,out i hv]

theorem onlyThree (a : ℕ) (ha : a+3 ≤ n) (f : Fin n → ℝ)
    (out : ∀ i : Fin n, i.val < a ∨ a+3 ≤ i.val → f i = 0) :
    ∑ i, f i = ∑ j, f (embed3 a ha j) := by
  have inj : Function.Injective (embed3 a ha) := by
    intro i j h
    exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))
  rw [← sum_image inj.injOn]
  symm
  apply sum_subset (subset_univ _)
  intro i _ h
  apply out
  by_contra! no
  exact h (mem_image.mpr ⟨⟨i.val-a,by omega⟩,mem_univ _,Fin.ext (by simp [embed3]; omega)⟩)

theorem turnsFromTriples {K : ℕ} {δ : ℝ} (dp : 0 < δ) (local3 : tripleCost K δ) :
    turnCost K δ := by
  intro n hn k x y step bound s w r v rp d
  obtain ⟨i,j,hk,hj,away,eq,_⟩ := step
  let a := min k (n-3)
  have ha : a+3 ≤ n := by unfold a; omega
  have out (t : Fin n) (z : t.val < a ∨ a+3 ≤ t.val) : x t = y t :=
    away t (by unfold a at z; omega) (by unfold a at z; omega)
  have energyEq : Transport.energy (restrict3 a ha x) = Transport.energy (restrict3 a ha y) := by
    unfold Transport.energy restrict3
    rw [← sub_eq_zero,← sum_sub_distrib,← onlyThree a ha (fun t => x t^2-y t^2)
      (fun t h => by rw [out t h,sub_self])]
    have e : i ≠ j := by omega
    rw [← sum_subset (s₁:={i,j}) (s₂:=univ) (subset_univ _) (by
      intro t _ h
      simp only [mem_insert,mem_singleton,not_or] at h
      rw [away t h.1 h.2,sub_self])]
    simp [e]; linarith
  have small : Transport.energy (restrict3 a ha x) ≤ 3 := by
    calc
      _ ≤ ∑ _i : Fin 3, (1:ℝ) := sum_le_sum fun i _ => bound _
      _ = _ := by simp
  obtain ⟨u,ok,c,b⟩ := local3 _ _ energyEq small s
  let l := u.map (a+·)
  have valid : ValidWord n l := by
    intro i hi
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hi
    have := ok k hk
    omega
  refine ⟨w++l,?_,by simpa [l] using Nat.add_le_add_left c w.length,?_⟩
  · intro k h
    exact (List.mem_append.mp h).elim (v k) (valid k)
  obtain ⟨f,g⟩ := restrictRun a ha u ok x
  apply addError _ _ _ rp (by positivity) (follow w l valid x d)
  rw [← f] at b
  unfold Transport.energy
  rw [onlyThree a ha _ (by
    intro i h
    change (execute (u.map (a+·)) x i-y i)^2=0
    rw [g i h,out i h,sub_self]; norm_num)]
  exact b
end
end RotationMemory

namespace RotationMemory
open Real
theorem scalingFromTriples (e : ℝ) (he : 0 < e) (small : e < 1/2)
    (compile3 : ∀ δ : ℝ, 0 < δ → ∃ K, tripleCost K δ)
    (amplify : ∀ a b : ℝ, 0 < b → b < a → a < 1 → ∃ J, boostCost J b a) :
    ∃ B : ℕ, 1 ≤ B ∧ ∀ n T : ℕ, 3 ≤ n →
      (min n (reachRadius T):ℝ) ≤ B*(96/(((3+2*e)/4)^2-2*e)^2+1)*
        (log (levels n T e)/log 2) ∧
      log (levels n T e)/log 2 ≤ B*(min n (reachRadius T):ℝ) := by
  let a := (3+2*e)/4
  have half : 1/2 ≤ a := by unfold a; linarith
  have ah : a < 1 := by unfold a; linarith
  have gap : 2*e < a*a := by unfold a; nlinarith [sq_nonneg (1-2*e)]
  let δ := min (e/2) (1-a)
  have dp : 0 < δ := lt_min (by linarith) (by linarith)
  have de : δ ≤ e/2 := min_le_left _ _
  obtain ⟨K,t⟩ := compile3 δ dp
  obtain ⟨J,b⟩ := amplify a (e-δ) (by linarith) (by linarith) ah
  simpa only [a,← sq] using scalingFromTurns he.le small half ah gap dp.le (min_le_right _ _)
    (turnsFromTriples dp t) b
end RotationMemory
end

/- Diagonal -/
section
namespace RotationMemory
open HorizonProof Transport Transport.Pulse Finset Real
noncomputable section
variable {n : ℕ}

/-- Sign of an edge operation. A negative edge multiplies both endpoints by -1. -/
def mark (f : ℕ → Bool) (j : ℕ) : ℝ := if f j then -1 else 1
def paint (f : ℕ → Bool) (x : AV n) : AV n :=
  fun i => (if i.val = 0 then 1 else mark f (i.val-1)) * mark f i.val * x i

theorem markSq (f : ℕ → Bool) (i : ℕ) : mark f i ^ 2 = 1 := by
  unfold mark; split <;> norm_num

theorem paintedEnergy (f : ℕ → Bool) (x : AV n) : Transport.energy (paint f x) = Transport.energy x := by
  unfold Transport.energy
  apply sum_congr rfl
  intro i _
  simp only [paint,mul_pow,markSq]
  split <;> simp [markSq]

theorem poweredAction (t : ℕ) (i j : Fin n) (a : j.val=i.val+1) (x : AV n) :
    let y := execute (List.replicate t i.val) x
    y i = cos (t*angle35)*x i-sin (t*angle35)*x j ∧
    y j = sin (t*angle35)*x i+cos (t*angle35)*x j ∧
    ∀ k, k ≠ i → k ≠ j → y k = x k := by
  induction t with
  | zero => simp [execute]
  | succ t ih =>
    dsimp only
    rw [List.replicate_succ',executeAppend]
    have g : Gate i j (execute (List.replicate t i.val) x)
        (forwardStep i.val (execute (List.replicate t i.val) x)) := by
      have h := forwardGate i.val (show i.val+1<n by omega) (execute (List.replicate t i.val) x)
      simpa only [show (⟨i.val+1,by omega⟩ : Fin n) = j from Fin.ext a.symm] using h
    push_cast
    rw [g.fst,g.snd,ih.1,ih.2.1,add_mul,one_mul,cos_add,sin_add,cos35,sin35]
    refine ⟨by ring,by ring,?_⟩
    intro k b c
    rw [← g.away k b c,ih.2.2 k b c]

theorem pairError (t : ℕ) (i j : Fin n) (a : j.val=i.val+1) (x : AV n) :
    let y := execute (List.replicate t i.val) x
    (y i+x i)^2 + (y j+x j)^2 = 2*(1+cos (t*angle35))*(x i^2+x j^2) := by
  dsimp only
  obtain ⟨l,r,_⟩ := poweredAction t i j a x
  rw [l,r]
  linear_combination (x i^2+x j^2)*(sin_sq_add_cos_sq (t*angle35))

def pass (t : ℕ) (f : ℕ → Bool) : ℕ → List ℕ
  | 0 => []
  | k+1 => pass t f k ++ List.replicate (if f k then t else 0) k

theorem passBound (t : ℕ) (f : ℕ → Bool) (m : ℕ) :
    (pass t f m).length ≤ m*t ∧ ValidWord (m+1) (pass t f m) := by
  induction m with
  | zero => simp [pass,ValidWord]
  | succ k ih =>
    rw [pass]
    refine ⟨by rw [List.length_append,List.length_replicate,Nat.succ_mul]; split <;> omega,?_⟩
    intro j hj
    rcases List.mem_append.mp hj with h|h
    · have := ih.2 j h; omega
    have := (List.mem_replicate.mp h).2
    omega

theorem passOutside (t : ℕ) (f : ℕ → Bool) (x : AV n) (m : ℕ) (mn : m<n)
    (i : Fin n) (lo : m ≤ i.val) (blank : i.val = m → 0 < m → f (m-1) = false) :
    execute (pass t f m) x i = x i := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [pass,show ∀ u v : List ℕ, execute (u++v) x = execute v (execute u x) by
      intros; simp [execute]]
    have h := ih (by omega) (by omega) (by intro h; omega)
    by_cases z : i.val=m+1
    · have k := blank z (by omega)
      simp only [Nat.add_sub_cancel] at k
      simpa [k,execute] using h
    exact ((poweredAction _ ⟨m,by omega⟩ ⟨m+1,by omega⟩ rfl (execute (pass t f m) x)).2.2
      i (by simp [Fin.ext_iff]; omega) (by simp [Fin.ext_iff]; omega)).trans h

def spaced (f : ℕ → Bool) := ∀ k, f k = true → f (k+1) = false
def partialSign (f : ℕ → Bool) (m : ℕ) (i : Fin n) : ℝ :=
  if (i.val<m ∧ f i.val = true) ∨ (0 < i.val ∧ i.val ≤ m ∧ f (i.val-1) = true) then -1 else 1

theorem onePass (t : ℕ) (f : ℕ → Bool) (s : spaced f) (x : AV n) (m : ℕ) (mn : m<n) :
    let c := 2*(1+cos (t*angle35))
    let E := fun k (i : Fin n) => (execute (pass t f k) x i - partialSign f k i*x i)^2 -
      c*(if partialSign f k i = -1 then x i^2 else 0)
    (∑ i, E m i) = 0 := by
  intro c E
  induction m with
  | zero =>
    apply sum_eq_zero
    intro i _
    have a : partialSign f 0 i = 1 := by
      unfold partialSign
      split
      · omega
      rfl
    norm_num [E,a,pass,execute]
  | succ m ih =>
    rw [← ih (by omega),← sub_eq_zero,← sum_sub_distrib]
    by_cases h : f m = true
    · let i : Fin n := ⟨m,by omega⟩
      let j : Fin n := ⟨m+1,by omega⟩
      have z : i ≠ j := by simp [i,j]
      have a : 0 < m → f (m-1) = false := by
        intro p
        by_contra! bad
        have b := s (m-1) (by simpa using bad)
        rw [Nat.sub_add_cancel p,h] at b
        contradiction
      let y := execute (pass t f m) x
      have u : y i = x i := passOutside t f x m (by omega) i le_rfl (fun _ => a)
      have v : y j = x j := passOutside t f x m (by omega) j (by simp [j]) (by simp [j])
      have step : execute (pass t f (m+1)) x = execute (List.replicate t m) y := by
        simp [pass,h,y,execute]
      have eq (k : Fin n) (ki : k ≠ i) (kj : k ≠ j) : E (m+1) k - E m k = 0 := by
        have l : k.val ≠ m := fun e => ki (Fin.ext e)
        have r : k.val ≠ m+1 := fun e => kj (Fin.ext e)
        have sign : partialSign f (m+1) k = partialSign f m k := by
          unfold partialSign
          simp only [show k.val < m+1 ↔ k.val < m by omega,show k.val ≤ m+1 ↔ k.val ≤ m by omega]
        have g : execute (List.replicate t m) y k = y k :=
          (poweredAction t i j rfl y).2.2 _ ki kj
        unfold E
        rw [step,g,sign]
        exact sub_self _
      rw [← sum_subset (s₁:={i,j}) (s₂:=univ) (subset_univ _) (by
        intro k _ hk; simp only [mem_insert,mem_singleton,not_or] at hk; exact eq k hk.1 hk.2)]
      have b1 : partialSign f (m+1) i = -1 := by simp [partialSign,i,h]
      have b2 : partialSign f (m+1) j = -1 := by simp [partialSign,j,h]
      have b3 : partialSign f m i = 1 := by
        by_cases k : 0 < m
        · simp [partialSign,i,a k]
        simp [partialSign,i,k]
      have b4 : partialSign f m j = 1 := by simp [partialSign,j]
      have e := pairError t i j rfl y
      change (execute (List.replicate t m) y i+y i)^2 + (execute (List.replicate t m) y j+y j)^2 =
        c*(y i^2+y j^2) at e
      rw [u,v] at e
      simp only [sum_insert (show i ∉ ({j}:Finset _) by simp [z]),sum_singleton,E,step,b1,b2,b3,b4,
        show execute (pass t f m) x = y by rfl,u,v]
      norm_num
      linarith
    · apply sum_eq_zero
      intro i _
      have sign : partialSign f (m+1) i = partialSign f m i := by
        by_cases l : i.val=m
        · simp [partialSign,l,h]
        by_cases r : i.val=m+1
        · simp [partialSign,r,h]
        unfold partialSign
        simp only [show i.val < m+1 ↔ i.val < m by omega,show i.val ≤ m+1 ↔ i.val ≤ m by omega]
      simp [E,sign,show pass t f (m+1) = pass t f m by simp [pass,h]]

theorem passError (t : ℕ) (f : ℕ → Bool) (s : spaced f) (x : AV n) (hn : 1 ≤ n)
    (blank : f (n-1) = false) (unit : Transport.energy x = 1) :
    Transport.energy (fun i => execute (pass t f (n-1)) x i - paint f x i) ≤
      2*(1+cos (t*angle35)) := by
  let c := 2*(1+cos (t*angle35))
  have cp : 0 ≤ c := by unfold c; linarith [neg_one_le_cos (t*angle35)]
  have e := onePass t f s x (n-1) (by omega)
  dsimp only at e
  rw [sum_sub_distrib,← mul_sum] at e
  have p (i : Fin n) : paint f x i = partialSign f (n-1) i * x i := by
    have a : (i.val < n-1 ∧ f i.val = true) ↔ f i.val = true := by
      refine ⟨And.right,fun h => ⟨?_,h⟩⟩
      by_contra! z
      rw [show i.val=n-1 by omega,blank] at h
      contradiction
    have b : i.val ≤ n-1 := by omega
    unfold paint partialSign mark
    simp only [a]
    by_cases h : i.val = 0
    · simp [h]
    have q : f (i.val-1) = true → f i.val = false := by
      intro z
      simpa [Nat.sub_add_cancel (show 1 ≤ i.val by omega)] using s _ z
    by_cases z : f (i.val-1) = true
    · simp [h,z,q z,b,show 0 < i.val by omega]
    simp [h,z]
  unfold Transport.energy
  simp only [p]
  rw [sub_eq_zero.mp e]
  apply le_trans (mul_le_mul_of_nonneg_left _ cp) (show c*Transport.energy x ≤ c by rw [unit,mul_one])
  apply sum_le_sum
  intro i _
  split
  · exact le_rfl
  exact sq_nonneg _

def lane (f : ℕ → Bool) (b : ℕ) (i : ℕ) := if i%2=b then f i else false

theorem laneSpaced (f : ℕ → Bool) (b : ℕ) : spaced (lane f b) := by
  intro i
  unfold lane
  split_ifs <;> first | simp | omega

theorem twoLanes (f : ℕ → Bool) (x : AV n) :
    paint (lane f 1) (paint (lane f 0) x) = paint f x := by
  have a (j : ℕ) : mark (lane f 1) j * mark (lane f 0) j = mark f j := by
    by_cases h : j%2=0
    · simp [lane,mark,h]
    simp [lane,mark,show j%2=1 by omega]
  funext i
  unfold paint
  split
  · rw [one_mul,one_mul,one_mul,← mul_assoc,a]
  rw [← a (i.val-1),← a i.val]
  ring

def diagonal (f : ℕ → Bool) (x : AV n) : AV n := fun i => mark f i.val * x i
def running (f : ℕ → Bool) : ℕ → Bool
  | 0 => f 0
  | k+1 => xor (running f k) (f (k+1))

theorem parityPaint (f : ℕ → Bool) (x : AV n) (spare : ∀ i : Fin n, i.val+1=n → x i=0) :
    ∃ g : ℕ → Bool, g (n-1) = false ∧ paint g x = diagonal f x := by
  let g := fun j => if j<n-1 then running f j else false
  refine ⟨g,by simp [g],?_⟩
  funext i
  by_cases k : i.val+1=n
  · simp [paint,diagonal,spare i k]
  have t : i.val < n-1 := by omega
  unfold paint diagonal
  cases e : i.val with
  | zero => simp [g,mark,running,show 0 < n-1 by omega]
  | succ j =>
    simp only [Nat.succ_ne_zero,↓reduceIte,Nat.add_sub_cancel]
    simp only [mark,g,show j < n-1 by omega,show j+1 < n-1 by omega,↓reduceIte,running]
    cases running f j <;> cases f (j+1) <;> simp

theorem applyLane {δ r : ℝ} (dp : 0 < δ) {t : ℕ} (cost : 2*(1+cos (t*angle35)) ≤ δ^2)
    (hn : 1 ≤ n) (f : ℕ → Bool) (blank : f (n-1) = false) (b : ℕ)
    (x : AV n) (unit : Transport.energy x = 1) (w : List ℕ) (h : ValidWord n w)
    (rp : 0 ≤ r) (d : nearRow w x r) :
    ∃ u, ValidWord n u ∧ u.length ≤ w.length+n*t ∧ nearRow u (paint (lane f b) x) (r+δ) := by
  let g := lane f b
  obtain ⟨l,v⟩ := passBound t g (n-1)
  rw [Nat.sub_add_cancel hn] at v
  refine ⟨w++pass t g (n-1),?_,?_,?_⟩
  · intro i hi
    exact (List.mem_append.mp hi).elim (h i) (v i)
  · rw [List.length_append]
    exact Nat.add_le_add_left (l.trans (Nat.mul_le_mul_right _ (by omega))) _
  exact addError _ _ _ rp dp (follow w _ v x d)
    ((passError t g (laneSpaced f b) x hn (by simp [g,lane,blank]) unit).trans cost)

def signCost (K : ℕ) (δ : ℝ) :=
  ∀ (n : ℕ), 1 ≤ n → ∀ (x : AV n), Transport.energy x = 1 →
    (∀ i : Fin n, i.val+1=n → x i=0) → ∀ (f : ℕ → Bool) (w : List ℕ) (r : ℝ),
    ValidWord n w → 0 ≤ r → nearRow w x r →
    ∃ u, ValidWord n u ∧ u.length ≤ w.length+K*n ∧ nearRow u (diagonal f x) (r+δ)

theorem arbitrarySigns (δ : ℝ) (dp : 0<δ) (small : δ ≤ 1) : ∃ K, signCost K δ := by
  obtain ⟨t,h⟩ := negativePower35 (1-(δ/2)^2/2) (by nlinarith) (by nlinarith)
  have c : 2*(1+cos (t*angle35)) ≤ (δ/2)^2 := by linarith
  have q : 0 < δ/2 := by positivity
  refine ⟨2*t,?_⟩
  intro n hn x unit spare f w r v rp d
  obtain ⟨g,b,e⟩ := parityPaint f x spare
  obtain ⟨u,j,l,a⟩ := applyLane q c hn g b 0 x unit w v rp d
  obtain ⟨z,y,m,k⟩ := applyLane q c hn g b 1 _ ((paintedEnergy _ _).trans unit)
    u j (by positivity) a
  rw [twoLanes,e,show r+δ/2+δ/2=r+δ by ring] at k
  exact ⟨z,y,by rw [show 2*t*n=n*t+n*t by ring]; omega,k⟩
end
end RotationMemory

namespace RotationMemory
open HorizonProof Transport Transport.Pulse Real Finset
noncomputable section
variable {n : ℕ}

def alt (i : ℕ) := decide (i%2=1)
def zig (x : AV n) := diagonal alt x

theorem altNext (i : ℕ) : mark alt (i+1) = -mark alt i := by
  by_cases h : i%2=0
  · simp [mark,alt,h,show (i+1)%2=1 by omega]
  simp [mark,alt,show i%2=1 by omega,show (i+1)%2=0 by omega]

theorem zigTwice (x : AV n) : zig (zig x) = x := by
  funext i
  simp [zig,diagonal,← mul_assoc,← sq,markSq]

theorem zigBack (k : ℕ) (h : k+1 < n) (x : AV n) :
    forwardStep k (zig (forwardStep k x)) = zig x := by
  funext i
  have a := forwardGate k h x
  have b := forwardGate k h (zig (forwardStep k x))
  by_cases s : i.val=k
  · rw [show i = ⟨k,by omega⟩ from Fin.ext s,b.fst]
    simp only [zig,diagonal,altNext,a.fst,a.snd]
    ring
  by_cases t : i.val=k+1
  · rw [show i = ⟨k+1,h⟩ from Fin.ext t,b.snd]
    simp only [zig,diagonal,altNext,a.fst,a.snd]
    ring
  have u : i ≠ ⟨k,by omega⟩ := by simp [Fin.ext_iff,s]
  have v : i ≠ ⟨k+1,h⟩ := by simp [Fin.ext_iff,t]
  rw [← b.away i u v]
  unfold zig diagonal
  rw [← a.away i u v]

theorem reverseLaw (w : List ℕ) (h : ValidWord n w) (x : AV n) :
    execute w.reverse (zig (execute w x)) = zig x := by
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton w k ih =>
    rw [executeAppend,List.reverse_append,List.reverse_singleton]
    change execute w.reverse (forwardStep k (zig (forwardStep k (execute w x)))) = _
    rw [zigBack k (h k (by simp)),ih (fun i l => h i (by simp [l]))]

theorem executeUnit (w : List ℕ) (h : ValidWord n w) (x : AV n) :
    Transport.energy (execute w x) = Transport.energy x := by
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton w k ih =>
    rw [executeAppend,← (forwardGate k (h k (by simp)) (execute w x)).preserve (by simp [Fin.ext_iff])]
    exact ih (fun i l => h i (by simp [l]))

theorem executeSpare (w : List ℕ) (h : ValidWord (n-1) w) (x : AV n) (i : Fin n)
    (last : i.val+1=n) : execute w x i = x i := by
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton w k ih =>
    have b := h k (by simp)
    rw [executeAppend]
    simp [forwardStep,show k+1<n by omega,show i.val ≠ k by omega,
      show i.val ≠ k+1 by omega,ih (fun j l => h j (by simp [l]))]

theorem diagEnergy (f : ℕ → Bool) (x : AV n) :
    Transport.energy (diagonal f x) = Transport.energy x := by
  unfold Transport.energy
  simp [diagonal,mul_pow,markSq]

theorem runBackward {δ r : ℝ} {K : ℕ} (cost : signCost K δ) (dp : 0 ≤ δ)
    (np : 1 ≤ n) (x : AV n) (unit : Transport.energy x = 1)
    (spare : ∀ i : Fin n, i.val+1=n → x i = 0) (u : List ℕ) (ok : ValidWord (n-1) u)
    (w : List ℕ) (h : ValidWord n w) (rp : 0 ≤ r) (d : nearRow w (execute u x) r) :
    ∃ z, ValidWord n z ∧ z.length ≤ w.length+u.length+2*(K*n) ∧ nearRow z x (r+2*δ) := by
  have v : ValidWord n u := fun i l => (ok i l).trans_le (Nat.sub_le _ _)
  obtain ⟨a,va,la,da⟩ := cost n np (execute u x) ((executeUnit u v x).trans unit)
    (fun i l => (executeSpare u ok x i l).trans (spare i l)) alt w r h rp d
  have rv : ValidWord n u.reverse := fun i l => v i (List.mem_reverse.mp l)
  have b := follow a u.reverse rv (zig (execute u x)) da
  rw [reverseLaw u v] at b
  have vc : ValidWord n (a++u.reverse) := fun i l => (List.mem_append.mp l).elim (va i) (rv i)
  obtain ⟨z,vz,lz,dz⟩ := cost n np (zig x) ((diagEnergy _ _).trans unit)
    (fun i l => by simp [zig,diagonal,spare i l]) alt _ _ vc (by positivity) b
  change nearRow z (zig (zig x)) _ at dz
  rw [zigTwice,show r+δ+δ=r+2*δ by ring] at dz
  rw [List.length_append,List.length_reverse] at lz
  exact ⟨z,vz,by omega,dz⟩
end
end RotationMemory
end

/- Amplify -/
section
namespace RotationMemory
open HorizonProof Transport Real Finset
noncomputable section
variable {n : ℕ}
def sound (x : AV n) := Transport.energy x = 1 ∧ ∀ i : Fin n, i.val+1=n → x i=0
def reach (C : ℕ) (δ : ℝ) (x y : AV n) :=
  ∀ (w : List ℕ) (r : ℝ), ValidWord n w → 0 ≤ r → nearRow w x r →
    ∃ z, ValidWord n z ∧ z.length ≤ w.length+C ∧ nearRow z y (r+δ)

theorem chain {x y z : AV n} {C D : ℕ} {δ ε : ℝ} (p : 0 ≤ δ)
    (u : reach C δ x y) (v : reach D ε y z) : reach (C+D) (δ+ε) x z := by
  intro w r b h d
  obtain ⟨a,j,l,f⟩ := u w r b h d
  obtain ⟨q,k,m,g⟩ := v a _ j (by positivity) f
  exact ⟨q,k,by omega,by rw [← add_assoc]; exact g⟩

def comb (a : ℝ) (x y : AV n) : AV n := fun i => a*x i - y i
def dotR (x y : AV n) := ∑ i, x i * y i

theorem dotFormula (x y : AV n) :
    2*dotR x y = Transport.energy x + Transport.energy y - Transport.energy (comb 1 x y) := by
  unfold Transport.energy dotR
  rw [mul_sum,← sum_add_distrib,← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  unfold comb; ring

structure MotionCost (F : AV n → AV n) (C : ℕ) (δ : ℝ) : Prop where
  linear : ∀ a x y, F (comb a x y) = comb a (F x) (F y)
  norm : ∀ x, Transport.energy (F x) = Transport.energy x
  free : ∀ x (i : Fin n), i.val+1=n → F x i = x i
  onto : Function.Surjective F
  go : ∀ x, sound x → reach C δ x (F x)
  back : ∀ x, sound x → reach C δ (F x) x

variable {F G : AV n → AV n} {C D : ℕ} {δ ε : ℝ}

theorem MotionCost.good (m : MotionCost F C δ) (x : AV n) :
    sound (F x) ↔ sound x := by
  unfold sound
  rw [m.norm]
  exact and_congr_right fun _ => ⟨fun h i a => (m.free x i a).symm.trans (h i a),
    fun h i a => (m.free x i a).trans (h i a)⟩

theorem MotionCost.dot (m : MotionCost F C δ) (x y : AV n) : dotR (F x) (F y) = dotR x y := by
  have k := dotFormula (F x) (F y)
  rw [← m.linear,m.norm,m.norm,m.norm,← dotFormula] at k
  linarith

theorem MotionCost.join (m : MotionCost F C δ) (k : MotionCost G D ε) (p : 0 ≤ δ) (q : 0 ≤ ε) :
    MotionCost (G ∘ F) (C+D) (δ+ε) := by
  refine ⟨fun a x y => by simp only [Function.comp_apply,m.linear,k.linear],
    fun x => by simp [m.norm,k.norm],fun x i h => (k.free _ i h).trans (m.free x i h),
    k.onto.comp m.onto,?_,?_⟩
  · intro x h
    exact chain p (m.go x h) (k.go _ ((m.good x).mpr h))
  intro x h
  rw [add_comm C D,add_comm δ ε]
  exact chain q (k.back _ ((m.good x).mpr h)) (m.back x h)

theorem pulseMotion {K : ℕ} (cost : signCost K δ) (dp : 0 ≤ δ) (np : 1 ≤ n)
    (u : List ℕ) (ok : ValidWord (n-1) u) :
    MotionCost (n:=n) (execute u) (u.length+2*(K*n)) (2*δ) := by
  have v : ValidWord n u := fun i l => (ok i l).trans_le (Nat.sub_le _ _)
  refine ⟨?_,executeUnit u v,executeSpare u ok,?_,?_,?_⟩
  · intro a x y
    clear ok
    induction u using List.reverseRecOn with
    | nil => rfl
    | append_singleton w k ih =>
      rw [executeAppend,executeAppend,executeAppend,ih (fun i h => v i (by simp [h]))]
      funext i
      simp only [forwardStep,dite_eq_left (v k (by simp)),comb]
      split_ifs <;> ring
  · intro y
    refine ⟨zig (execute u.reverse (zig y)),?_⟩
    have r := reverseLaw u.reverse (n:=n) (fun i h => v i (List.mem_reverse.mp h)) (zig y)
    rwa [List.reverse_reverse,zigTwice] at r
  · intro x _ w r h rp d
    refine ⟨w++u,fun i a => (List.mem_append.mp a).elim (h i) (v i),by simp,?_⟩
    exact (follow w u v x d).trans (by nlinarith)
  intro x s w r h rp d
  simpa only [Nat.add_assoc] using runBackward cost dp np x s.1 s.2 u ok w h rp d

def pivot (i j : Fin n) (c d : ℝ) (x : AV n) : AV n := fun k =>
  if k=i then c*x i-d*x j else if k=j then d*x i+c*x j else x k

theorem pivotMove (i j : Fin n) (a : j.val=i.val+1) (c d : ℝ) (cd : c^2+d^2=1) (x : AV n) :
    Transport.energy (pivot i j c d x) = Transport.energy x ∧
    (sound x → planeStep i.val x (pivot i j c d x)) := by
  have ne : i ≠ j := by omega
  let y := pivot i j c d x
  have out (k : Fin n) (p : k ≠ i) (q : k ≠ j) : x k = y k := by simp [y,pivot,p,q]
  have eq : x i^2+x j^2 = y i^2+y j^2 := by
    simp [y,pivot,Ne.symm ne]
    linear_combination -(x i^2+x j^2)*cd
  have localSum : ∑ k ∈ ({i,j} : Finset _), x k^2 = x i^2+x j^2 := by simp [ne]
  constructor
  · unfold Transport.energy
    rw [← sub_eq_zero,← sum_sub_distrib,← sum_subset (s₁:={i,j}) (s₂:=univ) (subset_univ _) (by
      intro k _ h
      simp only [mem_insert,mem_singleton,not_or] at h
      rw [out k h.1 h.2]; exact sub_self _)]
    change (∑ k ∈ ({i,j} : Finset _), (y k^2-x k^2)) = 0
    rw [sum_sub_distrib,localSum,eq]
    simp [ne]
  intro h
  refine ⟨i,j,rfl,a,out,eq,?_⟩
  rw [← localSum,← h.1]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)

theorem pivotMotion {K : ℕ} (cost : turnCost K δ) (hn : 3 ≤ n)
    (i j : Fin n) (a : j.val=i.val+1) (last : j.val+1<n)
    (c d : ℝ) (cd : c^2+d^2=1) : MotionCost (pivot i j c d) K δ := by
  have ne : i ≠ j := by omega
  have free (x : AV n) (k : Fin n) (h : k.val+1=n) : pivot i j c d x k = x k := by
    simp [pivot,show k ≠ i by omega,show k ≠ j by omega]
  have back (x : AV n) (z : ℝ) (e : c^2+z^2=1) :
      pivot i j c z (pivot i j c (-z) x) = x := by
    funext k
    by_cases b : k=i
    · subst k; simp [pivot,Ne.symm ne]; linear_combination (x i)*e
    by_cases f : k=j
    · subst k; simp [pivot,b]; linear_combination (x j)*e
    simp [pivot,b,f]
  have sim (x : AV n) (z : ℝ) (e : c^2+z^2=1) (h : sound x) :
      reach K δ x (pivot i j c z x) := by
    intro w r v rp g
    simpa using cost n hn i.val x _ ((pivotMove i j a c z e x).2 h)
      (fun k => (coordinate _ k).trans_eq h.1) 0 w r v rp g
  refine ⟨?_,fun x => (pivotMove i j a c d cd x).1,free,fun x => ⟨_,back x d cd⟩,
    fun x h => sim x d cd h,?_⟩
  · intro b x y
    funext k
    simp only [pivot,comb]
    split_ifs <;> ring
  intro x h
  have e : c^2+(-d)^2=1 := by simpa using cd
  have s : sound (pivot i j c d x) := ⟨((pivotMove i j a c d cd x).1).trans h.1,
    fun k r => (free x k r).trans (h.2 k r)⟩
  have u := sim _ (-d) e s
  have t := back x (-d) e
  rw [neg_neg] at t
  rwa [t] at u

def unitAt (i : Fin n) : AV n := fun j => if j=i then 1 else 0
def bounce (p x : AV n) := comb (2*dotR p x) p x
def toggleAt (j : Fin n) (x : AV n) := diagonal (fun i => decide (i=j.val)) x

theorem unitSound (i : Fin n) (h : i.val+1<n) : sound (unitAt i) := by
  refine ⟨by simp [Transport.energy,unitAt,ite_pow],?_⟩
  intro j k
  simp [unitAt,show j ≠ i by omega]

theorem unitDot (i : Fin n) (x : AV n) : dotR (unitAt i) x = x i := by
  simp [dotR,unitAt]

theorem unitBounce (i : Fin n) (x : AV n) :
    bounce (unitAt i) x = diagonal (fun j => decide (j ≠ i.val)) x := by
  funext k
  rw [bounce,unitDot]
  by_cases b : k=i
  · subst k; simp [unitAt,comb,diagonal,mark]; ring
  simp [unitAt,comb,diagonal,mark,b,show k.val ≠ i.val from fun e => b (Fin.ext e)]

theorem diagSound (f : ℕ → Bool) {x : AV n} (s : sound x) : sound (diagonal f x) :=
  ⟨(diagEnergy f x).trans s.1,fun i h => by simp [diagonal,s.2 i h]⟩

theorem reflectPulse {K : ℕ} (cost : signCost K δ) (dp : 0 ≤ δ) (ep : 0 ≤ ε)
    (m : MotionCost F C ε) (i : Fin n) (x : AV n) (h : sound x) :
    sound (bounce (F (unitAt i)) x) ∧
    reach (C+K*n+C) (ε+δ+ε) x (bounce (F (unitAt i)) x) := by
  obtain ⟨y,rfl⟩ := m.onto x
  have hy := (m.good y).mp h
  have eq : bounce (F (unitAt i)) (F y) = F (bounce (unitAt i) y) := by
    rw [bounce,m.dot,bounce,m.linear]
  rw [eq,unitBounce]
  let f := fun j => decide (j ≠ i.val)
  have u := diagSound f hy
  exact ⟨(m.good _).mpr u,chain (add_nonneg ep dp)
    (chain ep (m.back y hy) (cost n (by have := i.isLt; omega) y hy.1 hy.2 f)) (m.go _ u)⟩

def arc (p : AV n) (j : Fin n) (θ t : ℝ) : AV n := fun i =>
  (cos t/cos θ)*p i + (sin t-(cos t/cos θ)*sin θ)*unitAt j i

theorem arcStep (p : AV n) (j : Fin n) (θ t : ℝ) (hp : Transport.energy p = 1)
    (pj : p j = sin θ) (cn : cos θ ≠ 0) :
    bounce p (toggleAt j (arc p j θ t)) = arc p j θ (t+2*θ) := by
  let a := cos t/cos θ
  let b := sin t+a*sin θ
  have e : toggleAt j (arc p j θ t) = fun i => a*p i-b*unitAt j i := by
    funext i
    by_cases z : i=j
    · subst i; simp [toggleAt,diagonal,mark,arc,a,b,pj,unitAt]
    simp [toggleAt,diagonal,mark,arc,a,b,z,unitAt,show i.val ≠ j.val from fun h => z (Fin.ext h)]
  have d : dotR p (toggleAt j (arc p j θ t)) = a-b*sin θ := by
    rw [e]
    unfold dotR
    have u (i) : p i*(a*p i-b*unitAt j i) = a*p i^2-b*(unitAt j i*p i) := by ring
    simp_rw [u,sum_sub_distrib,← mul_sum]
    change a*Transport.energy p-b*dotR (unitAt j) p = _
    rw [hp,unitDot,pj,mul_one]
  have ca : cos (t+2*θ)/cos θ = 2*(a-b*sin θ)-a := by
    rw [cos_add,cos_two_mul,sin_two_mul]
    unfold b a
    field_simp
    linear_combination 2*cos t*(sin_sq_add_cos_sq θ)
  have sa : sin (t+2*θ) - (2*(a-b*sin θ)-a)*sin θ = b := by
    rw [sin_add,cos_two_mul,sin_two_mul]
    unfold b a
    field_simp
    linear_combination 2*(sin t*cos θ+cos t*sin θ)*(sin_sq_add_cos_sq θ)
  funext i
  rw [bounce,d,e]
  simp only [comb,arc,ca,sa]
  ring

set_option maxHeartbeats 500000 in
theorem amplified {K : ℕ} (cost : signCost K δ) (dp : 0 ≤ δ) (ep : 0 ≤ ε)
    (m : MotionCost F C ε) (i j : Fin n) (ip : i.val+1<n)
    (θ : ℝ) (cn : cos θ ≠ 0) (pj : F (unitAt i) j = sin θ)
    (l : ℕ) (angle : (4*l+2:ℝ)*θ=π) :
    reach (C+l*(K*n+(C+K*n+C))) (ε+l*(δ+(ε+δ+ε))) (unitAt i) (unitAt j) := by
  let p := F (unitAt i)
  have hp := (m.good _).mpr (unitSound i ip)
  have loop (k : ℕ) :
      let x := arc p j θ ((2*k+1:ℝ)*θ)
      sound x ∧ reach (C+k*(K*n+(C+K*n+C))) (ε+k*(δ+(ε+δ+ε))) (unitAt i) x := by
    induction k with
    | zero =>
      have a : arc p j θ θ = p := by funext t; simp [arc,cn]
      simpa [a] using (show sound p ∧ reach C ε (unitAt i) p from ⟨hp,m.go _ (unitSound i ip)⟩)
    | succ k ih =>
      let t := (2*k+1:ℝ)*θ
      let x := arc p j θ t
      have f : sound x := ih.1
      have u : reach (K*n) δ x (toggleAt j x) :=
        cost n (by omega) x f.1 f.2 (fun b => decide (b=j.val))
      obtain ⟨z,r⟩ := reflectPulse cost dp ep m i (toggleAt j x) (diagSound _ f)
      have a : bounce (F (unitAt i)) (toggleAt j x) = arc p j θ ((2*↑(k+1:ℕ)+1:ℝ)*θ) := by
        rw [show (2*↑(k+1:ℕ)+1:ℝ)*θ=t+2*θ by unfold t; push_cast; ring]
        exact arcStep p j θ t hp.1 pj cn
      have b := chain (by positivity) ih.2 (chain dp u r)
      rw [a] at z b
      refine ⟨z,?_⟩
      rw [Nat.succ_mul,← Nat.add_assoc,Nat.cast_succ,add_mul _ _ (δ+(ε+δ+ε)),one_mul,← add_assoc ε]
      rw [Nat.cast_add,Nat.cast_one] at b
      exact b
  have e : arc p j θ ((2*l+1:ℝ)*θ) = unitAt j := by
    rw [show (2*l+1:ℝ)*θ=π/2 by linarith]
    funext t
    simp [arc]
  exact e ▸ (loop l).2

theorem endpointTurn {K : ℕ} (cost : turnCost K δ) (hn : 3 ≤ n) (k : ℕ) (h : k+1<n) :
    reach K δ (basisAt n k) (basisAt n (k+1)) := by
  intro w r v rp d
  simpa using cost n hn k _ _ (walkTurn h)
    (by intro i; unfold basisAt; split <;> norm_num) 0 w r v rp d

theorem liftedPulse (u : List ℕ) (v : ValidWord n u) :
    execute u (basisAt n 0) = orient n u := by
  induction u using List.reverseRecOn with
  | nil =>
    funext i
    by_cases h : i.val=0 <;> simp [execute,orient,run,start,basisAt,h]
  | append_singleton w k ih =>
    rw [executeAppend,ih (fun i l => v i (by simp [l]))]
    have b := v k (by simp)
    have g := orientGate w k b
    have f := forwardGate k b (orient n w)
    funext i
    by_cases a : i.val=k
    · rw [show i = ⟨k,by omega⟩ from Fin.ext a,f.fst,g.fst]
    by_cases l : i.val=k+1
    · rw [show i = ⟨k+1,b⟩ from Fin.ext l,f.snd,g.snd]
    have z : i ≠ ⟨k,by omega⟩ := by simp [Fin.ext_iff,a]
    have t : i ≠ ⟨k+1,b⟩ := by simp [Fin.ext_iff,l]
    rw [← f.away i z t,← g.away i z t]

theorem tunedMotion {K J : ℕ} (cost : turnCost K δ) (signs : signCost J δ)
    (dp : 0 ≤ δ) (hn : 3 ≤ n) (u : List ℕ) (ok : ValidWord n u)
    (θ : ℝ) (sp : 0 < sin θ) (s : sin θ ≤ |run u (n-1)|) :
    ∃ F : AV (n+4) → AV (n+4),
      MotionCost F (u.length+2*(J*(n+4))+K) (2*δ+δ) ∧
      F (unitAt ⟨0,by omega⟩) ⟨n,by omega⟩ = sin θ := by
  let i : Fin (n+4) := ⟨n-1,by omega⟩
  let j : Fin (n+4) := ⟨n,by omega⟩
  let y := orient (n+4) u
  have h : sin θ ≤ |y i| := by simpa [y,i,orient,abs_mul,abs_pow] using s
  have z : y j = 0 := by simp [y,j,orient,beyondWord (by omega) ok n le_rfl]
  have nz := abs_pos.mp (sp.trans_le h)
  let d := sin θ / y i
  let c := √(1-d^2)
  have cd : c^2+d^2=1 := by
    have ad : |d| ≤ 1 := by
      unfold d
      rw [abs_div,abs_of_pos sp,div_le_iff₀ (abs_pos.mpr nz),one_mul]
      exact h
    rw [show c^2=1-d^2 from sq_sqrt (by nlinarith [sq_abs d,abs_nonneg d])]
    ring
  have a := pulseMotion (n:=n+4) signs dp (by omega) u
    (fun k h => (ok k h).trans_le (by omega))
  have b := pivotMotion cost (by omega) i j (by simp [i,j]; omega) (by simp [j]) c d cd
  refine ⟨_,a.join b (by positivity) dp,?_⟩
  have init : unitAt (⟨0,by omega⟩ : Fin (n+4)) = basisAt (n+4) 0 := by
    funext k; simp only [unitAt,basisAt,Fin.ext_iff]
  rw [Function.comp_apply,init,liftedPulse u (fun k h => (ok k h).trans_le (by omega))]
  change pivot i j c d y j = _
  have ne : j ≠ i := by simp [i,j,Fin.ext_iff]; omega
  simp [pivot,ne,z,d,div_mul_cancel₀ _ nz]

theorem boostFromTurns (turns : ∀ δ : ℝ, 0 < δ → ∃ K, turnCost K δ)
    (a b : ℝ) (bp : 0 < b) (ba : b < a) (ah : a < 1) :
    ∃ J, boostCost J b a := by
  obtain ⟨l,lp,θ,angle,θp,θh,sp,sb⟩ := PulseGain.tune b bp
  let δ := (1-a)/(6+8*(l:ℝ))
  have dp : 0<δ := by unfold δ; exact div_pos (by linarith) (by positivity)
  have de : (6+8*(l:ℝ))*δ = 1-a := mul_div_cancel₀ _ (by positivity)
  have ds : δ ≤ 1 := by nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) l) dp.le]
  obtain ⟨K,cost⟩ := turns δ dp
  obtain ⟨J,signs⟩ := arbitrarySigns δ dp ds
  let A := 1+2*J+K
  refine ⟨A+l*(J+(A+J+A))+(K+K+K),?_⟩
  intro n T hn pulse
  obtain ⟨u,len,v,d⟩ := pulse
  obtain ⟨F,m,h⟩ := tunedMotion cost signs dp.le hn u v θ sp (sb.trans d)
  let i : Fin (n+4) := ⟨0,by omega⟩
  let j : Fin (n+4) := ⟨n,by omega⟩
  have cn := (cos_pos_of_mem_Ioo (show θ ∈ Set.Ioo (-(π/2)) (π/2) from
    ⟨by linarith,θh⟩)).ne'
  have z := amplified signs dp.le (by positivity) m i j (by simp [i]) θ cn h l angle
  have ei : unitAt i = basisAt (n+4) 0 := by funext k; simp only [i,unitAt,basisAt,Fin.ext_iff]
  have ej : unitAt j = basisAt (n+4) n := by funext k; simp only [j,unitAt,basisAt,Fin.ext_iff]
  rw [ei,ej] at z
  have endgame := chain dp.le (endpointTurn (n:=n+4) cost (by omega) n (by omega))
    (chain dp.le (endpointTurn cost (by omega) (n+1) (by omega))
      (endpointTurn cost (by omega) (n+2) (by omega)))
  obtain ⟨w,ok,wlen,hit⟩ := chain (by positivity) z endgame [] 0 (by simp [ValidWord])
    le_rfl (nearStart _)
  refine ⟨w,wlen.trans ?_,ok,?_⟩
  · let M := T+n+4
    have nm : n+4 ≤ M := by unfold M; omega
    have tm : u.length ≤ M := by unfold M; omega
    have k : K ≤ K*M := Nat.le_mul_of_pos_right K (by omega)
    have g := Nat.mul_le_mul_left J nm
    have a1 : u.length+2*(J*(n+4))+K ≤ A*M := by unfold A; nlinarith
    have a2 := Nat.mul_le_mul_left l (show J*(n+4)+(u.length+2*(J*(n+4))+K+J*(n+4)+
      (u.length+2*(J*(n+4))+K)) ≤ (J+(A+J+A))*M by nlinarith)
    change 0 + _ ≤ _ * M
    rw [Nat.add_mul,Nat.add_mul, Nat.mul_assoc l]
    nlinarith
  · let k : Fin (n+4) := ⟨n+3,by omega⟩
    have x := nearHit w _ k (by positivity) hit
    rw [show basisAt (n+4) (n+1+1+1) k = 1 by simp [basisAt,k]] at x
    change a ≤ |run w k.val|
    linarith
end
end RotationMemory

namespace RotationMemory
open Real
theorem scalingFromSteering (e : ℝ) (he : 0 < e) (small : e < 1/2)
    (compiler : ∀ δ : ℝ, 0 < δ → ∃ K, tripleCost K δ) :
    ∃ B : ℕ, 1 ≤ B ∧ ∀ n T : ℕ, 3 ≤ n →
      (min n (reachRadius T):ℝ) ≤ B*(96/(((3+2*e)/4)^2-2*e)^2+1)*
        (log (levels n T e)/log 2) ∧
      log (levels n T e)/log 2 ≤ B*(min n (reachRadius T):ℝ) := by
  apply scalingFromTriples e he small compiler
  apply boostFromTurns
  intro δ p
  obtain ⟨K,h⟩ := compiler δ p
  exact ⟨K,turnsFromTriples p h⟩
end RotationMemory
end

/- Local -/
section
namespace Steering
open Matrix Finset Real Filter Topology
open scoped Matrix.Norms.Operator
noncomputable section

abbrev M := Matrix (Fin 3) (Fin 3) ℝ
def R (i : Fin 3) (c d : ℝ) : M :=
  if i=0 then !![c,-d,0;d,c,0;0,0,1]
  else if i=1 then !![1,0,0;0,c,-d;0,d,c]
  else !![c,0,d;0,1,0;-d,0,c]

def axis (i : Fin 3) : M := R i 0 1 - R i 0 0
def orth (A : M) := A*Aᵀ=1 ∧ Aᵀ*A=1

theorem Rtr (i : Fin 3) (c d : ℝ) : (R i c d)ᵀ = R i c (-d) := by
  fin_cases i <;> ext a b <;> fin_cases a <;> fin_cases b <;> norm_num [R]

theorem Rmul (i : Fin 3) (c d x y : ℝ) :
    R i c d * R i x y = R i (c*x-d*y) (d*x+c*y) := by
  fin_cases i <;> ext a b <;> fin_cases a <;> fin_cases b <;>
    norm_num [R,Matrix.mul_apply,Fin.sum_univ_succ] <;> ring

theorem Rid (i : Fin 3) : R i 1 0 = 1 := by
  fin_cases i <;> ext a b <;> fin_cases a <;> fin_cases b <;> norm_num [R,Matrix.one_apply]

theorem Rorth (i : Fin 3) {c d : ℝ} (h : c^2+d^2=1) : orth (R i c d) := by
  unfold orth
  rw [Rtr,Rmul,Rmul,show c*c-d*(-d)=1 by linarith,
    show c*c- -d*d=1 by linarith,show d*c+c*(-d)=0 by ring,show -d*c+c*d=0 by ring,Rid]
  simp

theorem orth.mul {A B : M} (a : orth A) (b : orth B) : orth (A*B) := by
  unfold orth
  rw [transpose_mul,mul_assoc,← mul_assoc B,b.1,one_mul,a.1,mul_assoc,← mul_assoc Aᵀ,a.2,one_mul,b.2]
  simp

def gen (i : ℕ) := R (if i=0 then 0 else 1) (3/5) (4/5)
def evalW (w : List ℕ) : M := (w.map gen).prod

theorem evalOrtho (w : List ℕ) : orth (evalW w) := by
  induction w with
  | nil => simp [evalW,orth]
  | cons i l ih =>
    rw [show evalW (i::l) = gen i * evalW l by simp [evalW]]
    exact (Rorth _ (by norm_num : (3/5:ℝ)^2+(4/5:ℝ)^2=1)).mul ih

def made (N : ℕ) (A : M) := ∃ w, RotationMemory.ValidWord 3 w ∧ w.length ≤ N ∧ evalW w = A
theorem made.mul {N L : ℕ} {A B : M} (a : made N A) (b : made L B) : made (N+L) (A*B) := by
  obtain ⟨u,h,t,rfl⟩ := a
  obtain ⟨v,g,s,rfl⟩ := b
  exact ⟨u++v,fun i m => (List.mem_append.mp m).elim (h i) (g i),by simp; omega,by simp [evalW]⟩

theorem made.raise {N L : ℕ} {A : M} (a : made N A) (h : N ≤ L) : made L A := by
  obtain ⟨u,v,t,rfl⟩ := a
  exact ⟨u,v,t.trans h,rfl⟩

theorem made.ortho {N : ℕ} {A : M} (a : made N A) : orth A := by
  obtain ⟨w,_,_,rfl⟩ := a
  exact evalOrtho w

def net (N : ℕ) (ε : ℝ) :=
  ∀ (i : Fin 3) (c d : ℝ), c^2+d^2=1 → ∃ A, made N A ∧ ‖A-R i c d‖ ≤ ε

abbrev U := ((Ultrafilter.of (atTop : Filter ℕ)) : Filter ℕ)
abbrev Seq := ℕ → M
def tr (a : Seq) : Seq := fun i => (a i)ᵀ
def C (A : M) : Seq := fun _ => A
def lim (a : Seq) (A : M) := Tendsto a U (𝓝 A)
def der (e : ℕ → ℝ) (a b : Seq) (D : M) :=
  lim (fun i => (e i)⁻¹ • (a i - b i)) D
structure scale (e : ℕ → ℝ) : Prop where
  pos : ∀ i, 0 < e i
  zero : Tendsto e U (𝓝 0)
variable {e : ℕ → ℝ} {a b c d : Seq} {A B D E : M}

theorem bounded {X : Type} [NormedAddCommGroup X] [ProperSpace X]
    (f : ℕ → X) (r : ℝ) (h : ∀ i, ‖f i‖ ≤ r) : ∃ x, Tendsto f U (𝓝 x) := by
  obtain ⟨x,_,hx⟩ := (isCompact_closedBall (0:X) r).ultrafilter_le_nhds
    ((Ultrafilter.of atTop).map f) (le_principal_iff.mpr (show ∀ᶠ i in U, f i ∈ Metric.closedBall 0 r from
    Eventually.of_forall fun i => by simpa [Metric.mem_closedBall] using h i))
  exact ⟨x,hx⟩

theorem close (s : scale e) (h : ∀ i, ‖a i-b i‖ ≤ e i) : ∃ D, der e a b D := by
  apply bounded _ 1
  intro i
  rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos (s.pos i),inv_mul_le_iff₀ (s.pos i),mul_one]
  exact h i

theorem lc (A : M) : lim (C A) A := tendsto_const_nhds
theorem lo : lim 1 1 := tendsto_const_nhds
theorem lim.prod (h : lim a A) (g : lim b B) : lim (a*b) (A*B) := Tendsto.mul h g
theorem lim.transp (h : lim a A) : lim (tr a) Aᵀ := by
  have k : Continuous (fun X : M => Xᵀ) := by fun_prop
  exact (k.tendsto _).comp h
theorem der.same (e : ℕ → ℝ) (a : Seq) : der e a a 0 := by
  simp [der,lim]
theorem der.plus (h : der e a b D) (k : der e b c E) : der e a c (D+E) := by
  unfold der lim at *
  simpa only [← smul_add,sub_add_sub_cancel] using h.add k
theorem der.base (h : der e a b D) (s : scale e) (g : lim b B) : lim a B := by
  unfold der lim at *
  have l := (s.zero.smul h).add g
  rw [zero_smul,zero_add] at l
  exact l.congr (fun i => by simp [smul_smul,(s.pos i).ne'])
theorem der.prod (h : der e a b D) (g : der e c d E) (hb : lim b A) (hc : lim c B) :
    der e (a*c) (b*d) (D*B+A*E) := by
  unfold der lim at *
  apply ((h.mul hc).add (hb.mul g)).congr
  exact fun i => by
    simp only [Pi.mul_apply,smul_mul_assoc,mul_smul_comm,← smul_add,sub_mul,mul_sub]
    abel_nf
theorem der.transp (h : der e a b D) : der e (tr a) (tr b) Dᵀ := by
  have k := lim.transp h
  unfold der lim
  apply Tendsto.congr _ k
  intro i
  simp [tr]
theorem skew (s : scale e) (h : der e a 1 D) (o : ∀ i, orth (a i)) : D+Dᵀ=0 := by
  have k := h.prod h.transp lo (h.base s lo).transp
  rw [show a*tr a=1 from funext fun i => (o i).1,one_mul,show tr 1=1 from funext fun i => transpose_one,
    transpose_one,mul_one,one_mul] at k
  exact tendsto_nhds_unique k (der.same e 1)


def P := R 0 (-1) 0
def F := R 1 (-1) 0
def H := P*F
theorem Hsq : H*H=1 := by
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [H,P,F,R,Matrix.mul_apply,Fin.sum_univ_succ,Matrix.one_apply]
theorem flip (h : D+Dᵀ=0) (g : D*H=H*D) : D+F*D*Fᵀ=0 := by
  ext i j
  have w := congrArg (fun m : M => m i j) h
  have z := congrArg (fun m : M => m i j) g
  simp only [Matrix.add_apply,Matrix.mul_apply,Matrix.transpose_apply,Fin.sum_univ_succ] at w z ⊢
  fin_cases i <;> fin_cases j <;>
    norm_num [H,P,F,R] at w z ⊢ <;> linarith

theorem commute (s : scale e) (h : der e (a*a) 1 D) (g : lim a H) (o : ∀ i, orth (a i)) :
    D+F*D*Fᵀ=0 := by
    apply flip (skew s h fun i => (o i).mul (o i))
    unfold der lim at *
    apply tendsto_nhds_unique (h.mul g)
    apply (g.mul h).congr
    intro i
    simp [mul_sub,sub_mul,mul_assoc]


theorem fix (s : scale e) (x y : Seq) (ox : ∀ i, orth (x i)) (oy : ∀ i, orth (y i))
    (dx : der e x (C P) A) (dy : der e y (C F) B) :
    der e (x*y*(x*y)*(y*x*(y*x))) 1 0 := by
  have ly := dy.base s (lc F)
  have dz : der e (x*y) (C H) (A*F+P*B) := dx.prod dy (lc P) ly
  have lz := dz.base s (lc H)
  have dl := dz.prod dz (lc H) lz
  rw [show C H * C H = 1 from funext fun _ => Hsq] at dl
  have f := commute s dl lz (fun i => (ox i).mul (oy i))
  have dr : der e (y*x*(y*x)) 1 (F*(A*F+P*B |> fun m => m*H+H*m)*Fᵀ) := by
    unfold der lim at *
    apply ((ly.mul dl).mul (lim.transp ly)).congr
    intro i
    simp only [Pi.mul_apply,Pi.one_apply,tr,mul_smul_comm,smul_mul_assoc,mul_sub,sub_mul,
      mul_one,mul_assoc,(oy i).1]
  have k := dl.prod dr lo (dr.base s lo)
  simp only [one_mul,mul_one,f] at k
  exact k

def built (n : ℕ → ℕ) (a : Seq) := ∀ i, made (n i) (a i)
variable {n : ℕ → ℕ}
theorem pick (s : scale e) (networks : ∀ i, net (n i) (e i)) (j : ℕ → Fin 3) (x y : ℕ → ℝ)
    (h : ∀ i, x i ^ 2 + y i ^ 2 = 1) :
    ∃ a D, built n a ∧ der e a (fun i => R (j i) (x i) (y i)) D := by
  choose a ma ha using fun i => networks i (j i) (x i) (y i) (h i)
  obtain ⟨D,g⟩ := close (a:=a) (b:=fun i => R (j i) (x i) (y i)) s ha
  exact ⟨a,D,ma,g⟩


theorem inverse (s : scale e) (networks : ∀ i, net (n i) (e i))
    (j : Fin 3) (x y : ℕ → ℝ) (h : ∀ i, x i ^ 2 + y i ^ 2 = 1)
    (l : lim (fun i => R j (x i) (y i)) 1)
    (ma : built n a) (da : der e a (fun i => R j (x i) (y i)) D) :
    ∃ b, built (fun i => 15*n i) b ∧ der e b (tr a) 0 := by
  obtain ⟨w,W,mw,dw⟩ := pick s networks (fun _ => j) x (fun i => -y i) (by simpa using h)
  obtain ⟨p,V,mp,dp⟩ := pick s networks (fun _ => 0) (fun _ => -1) (fun _ => 0) (by norm_num)
  obtain ⟨q,Q,mq,dq⟩ := pick s networks (fun _ => 1) (fun _ => -1) (fun _ => 0) (by norm_num)
  let r := fun i => R j (x i) (y i)
  rw [show (fun i => R j (x i) (-y i)) = tr r from funext fun i => (Rtr j _ _).symm] at dw
  change der e a r D at da
  have dl := da.prod dw l (dw.base s l.transp)
  rw [show r*tr r=1 from funext fun i => (Rorth j (h i)).1] at dl
  change der e p (C P) V at dp
  change der e q (C F) Q at dq
  have dx := dl.prod dp lo (dp.base s (lc P))
  rw [one_mul] at dx
  let t := a*w*p
  have mt : ∀ i, made (n i+n i+n i) (t i) := fun i => ((ma i).mul (mw i)).mul (mp i)
  have k := fix s t q (fun i => (mt i).ortho) (fun i => (mq i).ortho) dx dq
  let b := w*p*q*(t*q)*(q*t*(q*t))
  have eq : t*q*(t*q)*(q*t*(q*t))=a*b := by simp [b,t,mul_assoc]
  rw [eq] at k
  refine ⟨b,fun i => ?_,?_⟩
  · have z := (mq i).mul (mt i)
    exact (((((mw i).mul (mp i)).mul (mq i)).mul ((mt i).mul (mq i))).mul (z.mul z)).raise (by dsimp; omega)
  · have u := (der.same e (tr a)).prod k (da.base s l).transp (k.base s lo)
    rwa [← mul_assoc,show tr a*a=1 from funext fun i => (ma i).ortho.2,
      one_mul,mul_one,zero_mul,mul_zero,add_zero] at u

end
end Steering
end

/- Refine -/
section
namespace Steering
open Matrix Finset Real Filter Topology
open scoped Matrix.Norms.Operator
noncomputable section
variable {e t : ℕ → ℝ} {n : ℕ → ℕ} {a b c d : Seq} {A B D E : M}

def cx (r : ℝ) := (1-r^2)/(1+r^2)
def sy (r : ℝ) := 2*r/(1+r^2)
theorem unit (r : ℝ) : cx r ^ 2 + sy r ^ 2 = 1 := by
  unfold cx sy
  field_simp
  ring
theorem linear (j : Fin 3) (x y : ℝ) :
    R j x y - 1 = (x-1) • (1-R j 0 0) + y • axis j := by
  fin_cases j <;> ext i k <;> fin_cases i <;> fin_cases k <;>
    norm_num [axis,R,Matrix.one_apply]
theorem tangent (s : scale t) (j : Fin 3) (x : ℝ) :
    der t (fun i => R j (cx (t i*x/2)) (sy (t i*x/2))) 1 (x • axis j) := by
  have h := s.zero
  have g : Tendsto (fun i => 1+(t i*x/2)^2) U (𝓝 1) := by
    simpa using (tendsto_const_nhds (x:=(1:ℝ)) (f:=U)).add
      (((h.mul_const x).div_const 2).pow 2)
  have u : Tendsto (fun i => -t i*x^2/2/(1+(t i*x/2)^2)) U (𝓝 0) := by
    have k := ((h.neg.mul_const (x^2)).div_const 2).div g one_ne_zero
    rw [neg_zero,zero_mul,zero_div,zero_div] at k; exact k
  have v : Tendsto (fun i => x/(1+(t i*x/2)^2)) U (𝓝 x) := by
    have k := (tendsto_const_nhds (x:=x)).div g one_ne_zero
    rw [div_one] at k; exact k
  have l := (u.smul (lc (1-R j 0 0))).add (v.smul (lc (axis j)))
  rw [zero_smul,zero_add] at l
  unfold der lim
  apply l.congr
  intro i
  simp only [Pi.one_apply,linear,smul_add,smul_smul,C,cx,sy]
  have p := s.pos i
  congr 2 <;> field_simp; ring


theorem pulse (s : scale e) (u : scale t) (sq : ∀ i, e i = t i*t i)
    (nets : ∀ i, net (n i) (e i)) (j : Fin 3) (x : ℝ) :
    ∃ a b, built n a ∧ built (fun i => 15*n i) b ∧ der t a 1 (x • axis j) ∧ der e b (tr a) 0 := by
  obtain ⟨a,D,ma,da⟩ := pick s nets (fun _ => j) _ _ (fun i => unit (t i*x/2))
  have g := tangent u j x
  obtain ⟨b,mb,db⟩ := inverse s nets j _ _ (fun i => unit (t i*x/2)) (g.base u lo) ma da
  refine ⟨a,b,ma,mb,?_,db⟩
  have l := u.zero.smul (show Tendsto _ U (𝓝 D) from da)
  rw [zero_smul] at l
  have v : der t a (fun i => R j (cx (t i*x/2)) (sy (t i*x/2))) 0 := by
    apply l.congr
    intro i
    simp [smul_smul,sq,(u.pos i).ne']
  simpa using v.plus g

theorem bracket (s : scale t) (sq : ∀ i, e i = t i*t i)
    (ha : der t a 1 A) (hb : der t b 1 B) (oa : ∀ i, orth (a i)) (ob : ∀ i, orth (b i)) :
    der e (a*b*tr a*tr b) 1 (A*B-B*A) := by
  have la := (ha.base s lo).transp
  have lb := (hb.base s lo).transp
  unfold der lim at *
  have l := (((ha.mul hb).sub (hb.mul ha)).mul la).mul lb
  rw [transpose_one,mul_one,mul_one] at l
  apply l.congr
  intro i
  simp only [Pi.mul_apply,Pi.one_apply,tr,smul_mul_assoc,mul_smul_comm,smul_smul,← smul_sub,sq,_root_.mul_inv_rev]
  congr 1
  rw [show (a i - 1)*(b i - 1)-(b i - 1)*(a i - 1)=a i*b i-b i*a i by noncomm_ring,
    sub_mul,sub_mul,mul_assoc (b i), (oa i).1,mul_one,(ob i).1]

theorem turn (s : scale e) (nets : ∀ i, net (n i) (e i)) (j k : Fin 3) (x : ℝ) :
    ∃ a, built (fun i => 32*n i) a ∧ der e a 1 (x • (axis j*axis k-axis k*axis j)) := by
  let t := fun i => √(e i)
  have u : scale t := ⟨fun i => sqrt_pos.2 (s.pos i),by simpa [t] using s.zero.sqrt⟩
  have sq : ∀ i, e i=t i*t i := fun i => (mul_self_sqrt (s.pos i).le).symm
  obtain ⟨a,c,ma,mc,da,dc⟩ := pulse s u sq nets j x
  obtain ⟨b,d,mb,md,db,dd⟩ := pulse s u sq nets k 1
  rw [one_smul] at db
  refine ⟨a*b*c*d,fun i => ?_,?_⟩
  · exact ((((ma i).mul (mb i)).mul (mc i)).mul (md i)).raise (by dsimp; omega)
  have z := bracket u sq da db (fun i => (ma i).ortho) (fun i => (mb i).ortho)
  have la := da.base u lo
  have lb := db.base u lo
  have v := dc.prod dd la.transp (dd.base s lb.transp)
  have w := (der.same e (a*b)).prod v (la.prod lb) (v.base s (la.transp.prod lb.transp))
  rw [← mul_assoc,← mul_assoc (a*b)] at w
  simpa [smul_mul_assoc,mul_smul_comm,smul_sub] using w.plus z


theorem span3 (h : D+Dᵀ=0) :
    D 1 0 • (axis 1*axis 2-axis 2*axis 1) +
    D 2 1 • (axis 2*axis 0-axis 0*axis 2) +
    D 0 2 • (axis 0*axis 1-axis 1*axis 0) = D := by
  ext i j
  have w := congrArg (fun m : M => m i j) h
  fin_cases i <;> fin_cases j <;>
    norm_num [axis,R,Matrix.mul_apply,Fin.sum_univ_succ] at w ⊢ <;> linarith

theorem correct (s : scale e) (nets : ∀ i, net (n i) (e i)) (h : D+Dᵀ=0) :
    ∃ a, built (fun i => 96*n i) a ∧ der e a 1 D := by
  obtain ⟨a,ma,da⟩ := turn s nets 1 2 (D 1 0)
  obtain ⟨b,mb,db⟩ := turn s nets 2 0 (D 2 1)
  obtain ⟨c,mc,dc⟩ := turn s nets 0 1 (D 0 2)
  refine ⟨a*b*c,fun i => ?_,?_⟩
  · exact (((ma i).mul (mb i)).mul (mc i)).raise (by dsimp; omega)
  simpa only [one_mul,mul_one,span3 h] using
    (da.prod db lo (db.base s lo)).prod dc (lo.prod lo) (dc.base s lo)

theorem rlim (j : Fin 3) {x y : ℕ → ℝ} {v w : ℝ}
    (h : Tendsto x U (𝓝 v)) (g : Tendsto y U (𝓝 w)) :
    lim (fun i => R j (x i) (y i)) (R j v w) := by
  have f : ∀ z r, R j z r = (z-1) • (1-R j 0 0) + r • axis j + 1 :=
    fun z r => sub_eq_iff_eq_add.mp (linear j z r)
  rw [f v w]
  exact Tendsto.congr (fun i => (f _ _).symm) ((((h.sub_const 1).smul (lc (1-R j 0 0))).add (g.smul (lc (axis j)))).add lo)


theorem circle (j : ℕ → Fin 3) (x y : ℕ → ℝ) (h : ∀ i, x i ^ 2 + y i ^ 2 = 1) :
    ∃ k v w, v^2+w^2=1 ∧ lim (fun i => R (j i) (x i) (y i)) (R k v w) := by
  obtain ⟨v,hv⟩ := bounded x 1 (fun i => by rw [Real.norm_eq_abs,abs_le]; constructor <;> nlinarith [h i,sq_nonneg (y i)])
  obtain ⟨w,hw⟩ := bounded y 1 (fun i => by rw [Real.norm_eq_abs,abs_le]; constructor <;> nlinarith [h i,sq_nonneg (x i)])
  obtain ⟨k,_,hk⟩ := (isCompact_univ (X:=Fin 3)).ultrafilter_le_nhds
    ((Ultrafilter.of atTop).map j) (by simp)
  have hj : Tendsto j U (𝓝 k) := hk
  refine ⟨k,v,w,tendsto_nhds_unique ((hv.pow 2).add (hw.pow 2))
    (tendsto_const_nhds.congr fun i => (h i).symm),?_⟩
  apply Tendsto.congr' _ (rlim k hv hw)
  filter_upwards [hj.eventually (show ∀ᶠ z in 𝓝 k, z=k by simp [nhds_discrete])] with i hi
  rw [hi]

theorem refinement : ∃ ε : ℝ, 0<ε ∧ ∀ r : ℝ, 0<r → r ≤ ε →
    ∀ N, net N r → net (128*N) (r/128) := by
  by_contra! bad
  have fail : ∀ i : ℕ, ∃ r : ℝ, 0<r ∧ r ≤ 1/((i:ℝ)+1) ∧ ∃ N, net N r ∧
      ∃ (j : Fin 3) (x y : ℝ), x^2+y^2=1 ∧ ∀ A, made (128*N) A → r/128 < ‖A-R j x y‖ := by
    intro i
    obtain ⟨r,p,l,N,g,q⟩ := bad (1/((i:ℝ)+1)) (by positivity)
    unfold net at q
    push Not at q
    exact ⟨r,p,l,N,g,q⟩
  choose e p l n networks j x y h bad' using fail
  have s : scale e := ⟨p,by
    apply Tendsto.mono_left _ (Ultrafilter.of_le _)
    exact squeeze_zero (fun i => (p i).le) l tendsto_one_div_add_atTop_nhds_zero_nat⟩
  let r := fun i => R (j i) (x i) (y i)
  obtain ⟨k,v,w,_,lr⟩ := circle j x y h
  obtain ⟨a,D,ma,da⟩ := pick s networks j x y h
  have la := da.base s lr
  have g := (der.same e r).prod da.transp lr la.transp
  rw [show r*tr r=1 from funext fun i => (Rorth _ (h i)).1] at g
  have o : ∀ i, orth ((r*tr a) i) :=
    fun i => (Rorth _ (h i)).mul (by simpa [orth,tr] using And.symm (ma i).ortho)
  obtain ⟨c,mc,dc⟩ := correct s networks (skew s g o)
  have b := dc.prod (der.same e a) lo la
  have z := g.prod (der.same e a) lo la
  rw [mul_assoc,show tr a*a=1 from funext fun i => (ma i).ortho.2,mul_one] at z
  have u : der e (c*a) r 0 := by
    unfold der lim at *
    simpa only [sub_self,← smul_sub,sub_sub_sub_cancel_right] using b.sub z
  obtain ⟨i,hi⟩ := ((show Tendsto _ U (𝓝 (0:M)) from u).norm.eventually
    (gt_mem_nhds (show ‖(0:M)‖ < (1:ℝ)/128 by norm_num))).exists
  rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos (p i),inv_mul_lt_iff₀ (p i)] at hi
  exact (bad' i _ (((mc i).mul (ma i)).raise (by dsimp; omega))).not_ge
    (hi.le.trans (by ring_nf; exact le_rfl))

end
end Steering
namespace Steering
open Matrix Finset Real Filter Topology RotationMemory
open scoped Matrix.Norms.Operator
noncomputable section

theorem powers (j : Fin 3) (hj : j ≠ 2) (n : ℕ) :
    made n (R j (cos (n*angle35)) (sin (n*angle35))) := by
  induction n with
  | zero => simp [Rid]; exact ⟨[],by simp [ValidWord],by simp,by simp [evalW]⟩
  | succ n ih =>
    have u : made 1 (R j (cos angle35) (sin angle35)) := by
      refine ⟨[j.val],?_,by simp,?_⟩
      · intro k hk
        simp at hk
        subst k
        fin_cases j <;> simp_all
      · fin_cases j <;> simp_all [evalW,gen,cos35,sin35]
    simpa only [Nat.cast_succ,add_mul,one_mul,cos_add,sin_add,Rmul] using ih.mul u

theorem approxAngle (v : ℝ) (p : 0 ≤ v) (h : v ≤ 2*π) (δ : ℝ) (d : 0<δ) :
    ∃ (m : ℕ) (a : ℝ), |a-v| < δ ∧ cos a = cos (m*angle35) ∧ sin a = sin (m*angle35) := by
  obtain ⟨n,z,q,b⟩ := smallStep35 δ d
  let r := (n:ℝ)*angle35-z*(2*π)
  have eq (k : ℕ) : (k:ℝ)*r = (↑(k*n):ℝ)*angle35 - (↑((k:ℤ)*z):ℝ)*(2*π) := by
    unfold r; push_cast; ring
  have step (u : ℝ) (g : 0 ≤ u) : ∃ k : ℕ, |(k:ℝ)*|r|-u| < δ := by
    let k := ⌊u/|r|⌋₊
    change 0 < |r| at q
    change |r|<δ at b
    have l : (k:ℝ)*|r| ≤ u := (le_div_iff₀ q).mp (Nat.floor_le (by positivity))
    have w : u < ((k:ℝ)+1)*|r| := (div_lt_iff₀ q).mp (Nat.lt_floor_add_one _)
    exact ⟨k,abs_lt.mpr ⟨by linarith,by linarith⟩⟩
  rcases le_total 0 r with l|l
  · obtain ⟨k,u⟩ := step v p
    rw [abs_of_nonneg l] at u
    exact ⟨k*n,k*r,u,by rw [eq,cos_sub_int_mul_two_pi],by rw [eq,sin_sub_int_mul_two_pi]⟩
  obtain ⟨k,u⟩ := step (2*π-v) (by linarith)
  rw [abs_of_nonpos l] at u
  refine ⟨k*n,k*r+2*π,?_,by rw [cos_add_two_pi,eq,cos_sub_int_mul_two_pi],
    by rw [sin_add_two_pi,eq,sin_sub_int_mul_two_pi]⟩
  rw [← abs_neg,show -(k*r+2*π-v)=(k:ℝ)* -r-(2*π-v) by ring]
  exact u

def reachable (A : M) := ∃ f : Seq, (∀ i, ∃ n, made n (f i)) ∧ lim f A

theorem reachable.prod {A B : M} (a : reachable A) (b : reachable B) : reachable (A*B) := by
  obtain ⟨f,h,l⟩ := a
  obtain ⟨g,k,r⟩ := b
  exact ⟨f*g,fun i => by
    obtain ⟨_,u⟩ := h i
    obtain ⟨_,v⟩ := k i
    exact ⟨_,u.mul v⟩, l.prod r⟩

theorem adj (j : Fin 3) (hj : j ≠ 2) (x y : ℝ) (h : x^2+y^2=1) : reachable (R j x y) := by
  have z : cos (arccos x) = x := cos_arccos (by nlinarith [sq_nonneg y]) (by nlinarith [sq_nonneg y])
  have u := sin_sq_add_cos_sq (arccos x)
  rw [z] at u
  have l := arccos_nonneg x
  have g := arccos_le_pi x
  obtain ⟨v,p,q,hx,hy⟩ : ∃ v, 0≤v ∧ v≤2*π ∧ cos v=x ∧ sin v=y := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (show sin (arccos x)^2=y^2 by linarith) with r|r
    · exact ⟨_,l,by linarith,z,r⟩
    exact ⟨2*π-arccos x,by linarith,by linarith,by rw [cos_two_pi_sub,z],by rw [sin_two_pi_sub,r,neg_neg]⟩
  choose m a d c b using fun i : ℕ => approxAngle v p q (1/((i:ℝ)+1)) (by positivity)
  have ha : Tendsto a U (𝓝 v) := by
    apply Tendsto.mono_left _ (Ultrafilter.of_le _)
    apply tendsto_iff_dist_tendsto_zero.mpr
    exact squeeze_zero (fun i => dist_nonneg) (fun i => by rw [Real.dist_eq]; exact (d i).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  refine ⟨fun i => R j (cos (a i)) (sin (a i)),fun i => ⟨m i,by dsimp; rw [c,b]; exact powers j hj _⟩,?_⟩
  rw [← hx,← hy]
  exact rlim j ((Real.continuous_cos.tendsto v).comp ha) ((Real.continuous_sin.tendsto v).comp ha)

theorem allAxes (j : Fin 3) (x y : ℝ) (h : x^2+y^2=1) : reachable (R j x y) := by
  by_cases hj : j = 2
  · subst j
    rw [show R 2 x y = R 1 0 (-1)*R 0 x y*R 1 0 1 by
      ext i k; fin_cases i <;> fin_cases k <;> norm_num [R,Matrix.mul_apply,Fin.sum_univ_succ]]
    exact ((adj 1 (by decide) 0 (-1) (by norm_num)).prod (adj 0 (by decide) x y h)).prod
      (adj 1 (by decide) 0 1 (by norm_num))
  exact adj j hj x y h

theorem seed (r : ℝ) (hr : 0<r) : ∃ N, net N r := by
  by_contra! bad
  unfold net at bad
  push Not at bad
  choose j x y h g using bad
  obtain ⟨k,v,w,q,l⟩ := circle j x y h
  obtain ⟨f,m,b⟩ := allAxes k v w q
  obtain ⟨i,hi⟩ := (b.eventually (Metric.ball_mem_nhds _ (half_pos hr))).exists
  obtain ⟨n,mn⟩ := m i
  obtain ⟨t,ht,ge⟩ := ((l.eventually (Metric.ball_mem_nhds _ (half_pos hr))).and
    ((Ultrafilter.of_le (atTop : Filter ℕ)) (eventually_ge_atTop n))).exists
  have a := dist_triangle_right (f i) (R (j t) (x t) (y t)) (R k v w)
  rw [dist_eq_norm] at a
  exact (g t _ (mn.raise ge)).not_ge (a.trans (by
    linarith))

theorem linearNet (δ : ℝ) (p : 0 < δ) : ∃ K : ℕ, ∀ s : ℕ, net (K*(s+1)) (δ/(s+1:ℝ)) := by
  obtain ⟨ε,q,g⟩ := refinement
  let r := min ε δ
  have u := lt_min q p
  obtain ⟨N,h⟩ := seed r u
  have z (k : ℕ) : net (128^k*N) (r/128^k) := by
    induction k with
    | zero => simpa using h
    | succ k ih =>
      have l : r/(128:ℝ)^k ≤ ε := (div_le_self u.le (one_le_pow₀ (by norm_num))).trans (min_le_left _ _)
      simpa only [pow_succ',mul_assoc,div_div,mul_comm (128:ℝ)] using
        g _ (by positivity) l _ ih
  refine ⟨128*N,fun s => ?_⟩
  have a : ∃ k : ℕ, s+1 ≤ 128^k := ⟨s,by
    induction s with
    | zero => simp
    | succ i ih => rw [pow_succ]; omega⟩
  let k := Nat.find a
  have b : s+1 ≤ 128^k := Nat.find_spec a
  have c : 128^k ≤ 128*(s+1) := by
    by_cases hk : k=0
    · simp [hk]; omega
    have w : ¬s+1 ≤ 128^(k-1) := Nat.find_min a (show k-1<k by omega)
    calc
      128^k = 128^(k-1)*128 := by rw [← pow_succ,Nat.sub_add_cancel (by omega)]
      _ ≤ _ := by omega
  intro i x y l
  obtain ⟨A,m,f⟩ := z k i x y l
  exact ⟨A,m.raise (by convert Nat.mul_le_mul_right N c using 1; ring),
    f.trans (div_le_div₀ p.le (min_le_right _ _) (by positivity) (by exact_mod_cast b))⟩
end
end Steering
namespace Steering
open Matrix Finset Real Filter Topology RotationMemory HorizonProof Transport
open scoped Matrix.Norms.Operator
noncomputable section

theorem run3 (w : List ℕ) (h : ValidWord 3 w) (x : AV 3) :
    execute w.reverse x = evalW w *ᵥ x := by
  induction w with
  | nil => simp [execute,evalW]
  | cons k w ih =>
    rw [List.reverse_cons,executeAppend,ih (fun j m => h j (by simp [m])),
      show evalW (k::w) = gen k * evalW w by simp [evalW],← mulVec_mulVec]
    generalize evalW w *ᵥ x = y
    have z := h k (by simp)
    have a : k=0 ∨ k=1 := by omega
    rcases a with rfl|rfl <;> funext j <;> fin_cases j <;>
      norm_num [forwardStep,gen,R,mulVec,dotProduct,Fin.sum_univ_succ] <;> ring

theorem orthoBound (A : M) (o : orth A) (i j : Fin 3) : |A i j| ≤ 1 := by
  have h := congrArg (fun m : M => m i i) o.1
  simp only [Matrix.mul_apply,Matrix.transpose_apply,Matrix.one_apply_eq] at h
  have t := single_le_sum (s:=univ) (f:=fun k => A i k * A i k)
    (fun k _ => mul_self_nonneg _) (mem_univ j)
  rw [h] at t
  rw [abs_le]
  constructor <;> nlinarith

def near (A B : M) (r : ℝ) := ∀ i j, |A i j-B i j| ≤ r
theorem near.prod {A B D E : M} {r t : ℝ} (h : near A B r) (g : near D E t)
    (o : orth A) (u : orth E) : near (A*D) (B*E) (3*(r+t)) := by
  intro i j
  rw [Matrix.mul_apply,Matrix.mul_apply,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _ : Fin 3, (r+t) := by
      apply sum_le_sum
      intro k _
      rw [show A i k*D k j-B i k*E k j=(A i k-B i k)*E k j+A i k*(D k j-E k j) by ring]
      apply (abs_add_le _ _).trans
      rw [abs_mul,abs_mul]
      exact add_le_add ((mul_le_of_le_one_right (abs_nonneg _) (orthoBound _ u _ _)).trans (h _ _))
        ((mul_le_of_le_one_left (abs_nonneg _) (orthoBound _ o _ _)).trans (g _ _))
    _ = _ := by simp; ring

def planeM (A : M) := ∃ (j : Fin 3) (x y : ℝ), x^2+y^2=1 ∧ A=R j x y

theorem planeM.ortho {A : M} (h : planeM A) : orth A := by
  obtain ⟨j,x,y,g,rfl⟩ := h
  exact Rorth j g
theorem planeM.transp {A : M} (h : planeM A) : planeM Aᵀ := by
  obtain ⟨j,x,y,g,rfl⟩ := h
  exact ⟨j,x,-y,by simpa using g,Rtr _ _ _⟩
theorem planeM.approx {A : M} {N : ℕ} {r : ℝ} (h : planeM A) (g : net N r) :
    ∃ B, made N B ∧ near B A r := by
  obtain ⟨j,x,y,q,rfl⟩ := h
  obtain ⟨B,b,w⟩ := g j x y q
  exact ⟨B,b,fun i k => (norm_apply_le_linfty_opNorm (B-R j x y) i k).trans w⟩

theorem foldPair (x y : ℝ) : ∃ c d : ℝ, c^2+d^2=1 ∧
    c*x + -d*y = √(x^2+y^2) ∧ d*x+c*y=0 := by
  let r := √(x^2+y^2)
  have v : r^2 = x^2+y^2 := sq_sqrt (by positivity)
  by_cases h : r=0
  · have hx : x=0 := by nlinarith [sq_nonneg y]
    have hy : y=0 := by nlinarith [sq_nonneg x]
    exact ⟨1,0,by norm_num,by simp [hx,hy],by simp [hx,hy]⟩
  refine ⟨x/r,-y/r,?_,?_,?_⟩
  · field_simp; nlinarith
  · change _ = r
    field_simp; nlinarith
  · field_simp; ring

theorem gather (x : AV 3) : ∃ A B, planeM A ∧ planeM B ∧
    (A*B) *ᵥ x = ![√(Transport.energy x),0,0] := by
  obtain ⟨c,d,h,f,g⟩ := foldPair (x 1) (x 2)
  let r := √(x 1^2+x 2^2)
  obtain ⟨u,v,q,k,l⟩ := foldPair (x 0) r
  have t : Transport.energy x = x 0 ^ 2+r^2 := by
    simp [Transport.energy,Fin.sum_univ_succ,r,sq_sqrt (show 0 ≤ x 1^2+x 2^2 by positivity)]
  refine ⟨R 0 u v,R 1 c d,⟨0,_,_,q,rfl⟩,⟨1,_,_,h,rfl⟩,?_⟩
  rw [← mulVec_mulVec,t]
  change c*x 1 + -d*x 2=r at f
  simp only [neg_mul] at f k
  funext i
  fin_cases i <;> norm_num [R,mulVec,dotProduct,Fin.sum_univ_succ,f,g,k,l]

theorem pair {A B : M} {N : ℕ} {r : ℝ} (h : planeM A) (g : planeM B) (q : net N r) :
    ∃ W, made (N+N) W ∧ near W (A*B) (6*r) := by
  obtain ⟨a,m,u⟩ := h.approx q
  obtain ⟨b,n,v⟩ := g.approx q
  rw [show 6*r=3*(r+r) by ring]
  exact ⟨_,m.mul n,u.prod v m.ortho g.ortho⟩

theorem map3 {N : ℕ} {r : ℝ} (q : net N r) (x y : AV 3) (h : Transport.energy x=Transport.energy y) :
    ∃ W A, made (N+N+(N+N)) W ∧ near W A (36*r) ∧ A *ᵥ x=y := by
  obtain ⟨A,B,a,b,l⟩ := gather x
  obtain ⟨D,E,d,e,u⟩ := gather y
  obtain ⟨v,m,f⟩ := pair a b q
  obtain ⟨w,n,g⟩ := pair e.transp d.transp q
  refine ⟨_,Eᵀ*Dᵀ*(A*B),n.mul m,?_,?_⟩
  · rw [show 36*r=3*(6*r+6*r) by ring]
    exact g.prod f n.ortho (a.ortho.mul b.ortho)
  rw [← transpose_mul,← mulVec_mulVec,l,h,← u,mulVec_mulVec,(d.ortho.mul e.ortho).2,one_mulVec]

theorem vecError {W A : M} {r : ℝ} (h : near W A (36*r)) (x : AV 3) (p : Transport.energy x ≤ 3)
    (i : Fin 3) : |(W *ᵥ x) i - (A *ᵥ x) i| ≤ 216*r := by
  simp only [mulVec,dotProduct,← sum_sub_distrib,← sub_mul]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _ : Fin 3, 36*r*2 := by
      apply sum_le_sum
      intro j _
      have a := (coordinate x j).trans p
      rw [abs_mul]
      exact mul_le_mul (h i j) (show |x j| ≤ 2 by rw [abs_le]; constructor <;> nlinarith)
        (abs_nonneg _) ((abs_nonneg _).trans (h i j))
    _ = _ := by simp; ring

theorem compileTriples
    (nets : ∀ δ : ℝ, 0<δ → ∃ K : ℕ, ∀ s : ℕ, net (K*(s+1)) (δ/(s+1:ℝ))) :
    ∀ δ : ℝ, 0 < δ → ∃ K, tripleCost K δ := by
  intro δ p
  obtain ⟨K,g⟩ := nets (δ/432) (by positivity)
  refine ⟨4*K,?_⟩
  intro x y h b s
  obtain ⟨W,A,⟨w,u,l,rfl⟩,q,rfl⟩ := map3 (g s) x y h
  refine ⟨w.reverse,fun i m => u i (by simpa using m),?_,?_⟩
  · rw [List.length_reverse]; convert l using 1; ring
  rw [run3 w u]
  let r := δ/432/(s+1:ℝ)
  unfold Transport.energy
  calc
    _ ≤ ∑ _ : Fin 3, (216*r)^2 := by
      apply sum_le_sum
      intro i _
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (vecError q x b i) _
    _ ≤ _ := by
      rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
      push_cast
      rw [show δ/(s+1:ℝ)=432*r by unfold r; ring]
      nlinarith [sq_nonneg r]


theorem positiveSteering : ∀ δ : ℝ, 0 < δ → ∃ K, tripleCost K δ :=
  compileTriples linearNet

theorem theoremFive (e : ℝ) (he : 0 < e) (small : e < 1/2)
    :
    ∃ B : ℕ, 1 ≤ B ∧ ∀ n T : ℕ, 3 ≤ n →
      (min n (reachRadius T):ℝ) ≤ B*(96/(((3+2*e)/4)^2-2*e)^2+1)*
        (log (levels n T e)/log 2) ∧
      log (levels n T e)/log 2 ≤ B*(min n (reachRadius T):ℝ) := by
  exact scalingFromSteering e he small positiveSteering
end
end Steering
end
