import UV.HeatLinkMarkedWard

/-! Mixed differences in the external photon momenta. We keep both a
uniform bound and, for factors containing at least one mark, a charged
loop integral bound. The difference rule is exact for ordered products. -/
noncomputable section
open MeasureTheory Real Set UV.SectorPlane
open scoped Classical Matrix.Norms.L2Operator
namespace UV.HeatLinkMarks.Soft
local instance instMeasurableSpaceHeatLinkMixedBounds : MeasurableSpace DiracMatrix := borel _
local instance instBorelSpaceHeatLinkMixedBounds : BorelSpace DiracMatrix := ⟨rfl⟩

abbrev K := OSFourSpace
abbrev M := DiracMatrix
abbrev Q (r : ℕ) := Fin r → K
abbrev Field (r : ℕ) := Q r → K → M

structure Cap (b : Bool) (C : ℝ) (f : K → M) : Prop where
  meas : Measurable f
  bd : ∀ k, ‖f k‖ ≤ C
  mass : b=true → Integrable f ∧ (∫ k, ‖f k‖) ≤ C

variable {b c : Bool} {C D : ℝ} {f g : K → M}

theorem Cap.nonneg (h : Cap b C f) : 0 ≤ C := (norm_nonneg _).trans (h.bd 0)
theorem Cap.mono (h : Cap b C f) (hcd : C≤D) : Cap b D f :=
  ⟨h.meas,fun k => (h.bd k).trans hcd, fun hb => ⟨(h.mass hb).1,(h.mass hb).2.trans hcd⟩⟩

theorem Cap.minus (h : Cap b C f) : Cap b C (-f) :=
  ⟨h.meas.neg,fun k => by simpa using h.bd k,fun hb => ⟨(h.mass hb).1.neg,by simpa using (h.mass hb).2⟩⟩

theorem Cap.add (h : Cap b C f) (j : Cap b D g) : Cap b (C+D) (f+g) := by
  refine ⟨h.meas.add j.meas,fun k => (norm_add_le ..).trans (add_le_add (h.bd k) (j.bd k)),fun hb => ?_⟩
  obtain ⟨hf,hfc⟩ := h.mass hb
  obtain ⟨hg,hgc⟩ := j.mass hb
  refine ⟨hf.add hg, (integral_mono (hf.add hg).norm (hf.norm.add hg.norm) (fun _ => norm_add_le ..)).trans ?_⟩
  simp only [Pi.add_apply]
  rw [integral_add hf.norm hg.norm]
  exact add_le_add hfc hgc

theorem Cap.scale (h : Cap b C f) (a : ℝ) : Cap b (|a| *C) (a • f) := by
  refine ⟨h.meas.const_smul _,fun k => ?_,fun hb => ?_⟩
  · rw [Pi.smul_apply,norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (h.bd k) (abs_nonneg _)
  · refine ⟨(h.mass hb).1.smul a,?_⟩
    simp only [Pi.smul_apply,norm_smul,Real.norm_eq_abs,integral_const_mul]
    exact mul_le_mul_of_nonneg_left (h.mass hb).2 (abs_nonneg _)

theorem Cap.mul (h : Cap b C f) (j : Cap c D g) : Cap (b || c) (C*D) (f*g) := by
  have hm : Measurable (f*g) := h.meas.mul j.meas
  refine ⟨hm,fun k => (norm_mul_le ..).trans (mul_le_mul (h.bd k) (j.bd k) (norm_nonneg _) h.nonneg),fun hb => ?_⟩
  rcases Bool.or_eq_true_iff.mp hb with hh|hh
  · have hi := (h.mass hh).1.norm.mul_const D
    have he (k) : ‖(f*g) k‖ ≤ ‖f k‖*D := (norm_mul_le ..).trans
      (mul_le_mul_of_nonneg_left (j.bd k) (norm_nonneg _))
    have hu := hi.mono' hm.aestronglyMeasurable (ae_of_all _ he)
    refine ⟨hu,(integral_mono hu.norm hi he).trans ?_⟩
    rw [integral_mul_const]
    exact mul_le_mul_of_nonneg_right (h.mass hh).2 j.nonneg
  · have hi := (j.mass hh).1.norm.const_mul C
    have he (k) : ‖(f*g) k‖ ≤ C*‖g k‖ := (norm_mul_le ..).trans
      (mul_le_mul_of_nonneg_right (h.bd k) (norm_nonneg _))
    have hu := hi.mono' hm.aestronglyMeasurable (ae_of_all _ he)
    refine ⟨hu,(integral_mono hu.norm hi he).trans ?_⟩
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (j.mass hh).2 h.nonneg

variable {r n : ℕ} {F G : Field r}

def step (i : Fin r) (x : K) (F : Field r) : Field r :=
  fun q => F (q+Pi.single i x)-F q

def w (x : K) := min 1 ‖x‖

theorem w_nn (x : K) : 0≤w x := le_min zero_le_one (norm_nonneg _)

def Mixed (b : Bool) : ℕ → ℝ → Field r → Prop
  | 0,C,F => ∀ q, Cap b C (F q)
  | n+1,C,F => (∀ q, Cap b C (F q)) ∧ ∀ i x, Mixed b n (C*w x) (step i x F)

theorem Mixed.cap (h : Mixed b n C F) (q : Q r) : Cap b C (F q) := by
  cases n with
  | zero => exact h q
  | succ n => exact h.1 q

theorem Mixed.nn (h : Mixed b n C F) : 0 ≤ C := (h.cap 0).nonneg
theorem Mixed.drop (h : Mixed b (n+1) C F) : Mixed b n C F := by
  induction n generalizing C F with
  | zero => exact h.1
  | succ n ih => exact ⟨h.1,fun i x => ih (h.2 i x)⟩

theorem Mixed.mono (h : Mixed b n C F) (he : C≤D) : Mixed b n D F := by
  induction n generalizing F C D with
  | zero => exact fun q => (h q).mono he
  | succ n ih => exact ⟨fun q => (h.1 q).mono he,fun i x =>
      ih (h.2 i x) (mul_le_mul_of_nonneg_right he (w_nn _))⟩

theorem Mixed.shift (h : Mixed b n C F) (a : Q r) : Mixed b n C (fun q => F (q+a)) := by
  induction n generalizing F C with
  | zero => exact fun q => h _
  | succ n ih =>
    refine ⟨fun q => h.1 _, fun i x => ?_⟩
    simpa only [step,add_right_comm _ a (Pi.single i x)] using ih (h.2 i x)

theorem Mixed.neg (h : Mixed b n C F) : Mixed b n C (-F) := by
  induction n generalizing F C with
  | zero => exact fun q => (h q).minus
  | succ n ih =>
    refine ⟨fun q => (h.1 q).minus,fun i x => ?_⟩
    rw [show step i x (-F) = -step i x F by funext q; simp [step]; abel]
    exact ih (h.2 i x)

theorem Mixed.scale (h : Mixed b n C F) (a : ℝ) : Mixed b n (|a| *C) (a • F) := by
  induction n generalizing F C with
  | zero => exact fun q => (h q).scale _
  | succ n ih =>
    refine ⟨fun q => (h.1 q).scale _,fun i x => ?_⟩
    rw [show step i x (a • F) = a • step i x F by funext q; simp [step,smul_sub],mul_assoc]
    exact ih (h.2 i x)

theorem Mixed.add (h : Mixed b n C F) (j : Mixed b n D G) : Mixed b n (C+D) (F+G) := by
  induction n generalizing C D F G with
  | zero => exact fun q => (h q).add (j q)
  | succ n ih =>
    refine ⟨fun q => (h.1 q).add (j.1 q),fun i x => ?_⟩
    rw [show step i x (F+G) = step i x F + step i x G by funext q; simp only [step,Pi.add_apply]; abel,add_mul]
    exact ih (h.2 i x) (j.2 i x)

theorem Mixed.mul (h : Mixed b n C F) (j : Mixed c n D G) :
    Mixed (b || c) n (2^n*C*D) (F*G) := by
  induction n generalizing C D F G with
  | zero =>
    rw [pow_zero,one_mul]
    exact fun q => (h q).mul (j q)
  | succ n ih =>
    refine ⟨fun q => ((h.1 q).mul (j.1 q)).mono ?_,fun i x => ?_⟩
    · rw [mul_assoc]
      exact le_mul_of_one_le_left (mul_nonneg h.nn j.nn) (one_le_pow₀ (by norm_num))
    · have he : step i x (F*G) = step i x F * G + (fun q => F (q+Pi.single i x)) * step i x G := by
        funext q
        simp only [step,Pi.mul_apply,Pi.add_apply,sub_mul,mul_sub]
        abel
      rw [he]
      exact ((ih (h.2 i x) j.drop).add (ih (h.drop.shift _) (j.2 i x))).mono (by rw [pow_succ]; exact le_of_eq (by ring))

theorem mixed_zero (b : Bool) (r n : ℕ) : Mixed b n 0 (0:Field r) := by
  have h (q : Q r) : Cap b 0 ((0:Field r) q) :=
    ⟨measurable_const,by simp,fun _ => ⟨integrable_zero _ _ _, by simp⟩⟩
  induction n with
  | zero => exact h
  | succ n ih => exact ⟨h,fun i x => by rw [zero_mul, show step i x (0:Field r) = 0 by funext q; simp [step]]; exact ih⟩

theorem mixed_sum {α : Type*} (s : Finset α) (f : α → Field r) (d : α → ℝ)
    (h : ∀ i∈s,Mixed b n (d i) (f i)) : Mixed b n (∑ i∈s,d i) (∑ i∈s,f i) := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact mixed_zero ..
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self ..)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

variable {S : Type*} [MeasurableSpace S] (ν : Measure S) [IsProbabilityMeasure ν]

theorem cap_average (f : S → K → M) (hm : Measurable (fun z : K × S => f z.2 z.1))
    (h : ∀ᵐ t ∂ν,Cap true C (f t)) : Cap true C (fun k => ∫ t,f t k ∂ν) := by
  have hn : Integrable (fun t => ∫ k, ‖f t k‖) ν := by
    apply (integrable_const C).mono' (hm.aestronglyMeasurable.prod_swap.norm.integral_prod_right')
    filter_upwards [h] with t ht
    rw [Real.norm_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
    exact (ht.mass rfl).2
  have hi : Integrable (fun z : K × S => f z.2 z.1) (volume.prod ν) :=
    (integrable_prod_iff' hm.aestronglyMeasurable).mpr ⟨h.mono fun _ ht => (ht.mass rfl).1,hn⟩
  refine ⟨hm.stronglyMeasurable.integral_prod_right'.measurable,fun k => ?_,fun _ => ⟨hi.integral_prod_left,?_⟩⟩
  · simpa [Measure.real_def] using norm_integral_le_of_norm_le_const
      (μ := ν) (f := fun t => f t k) (h.mono fun _ ht => ht.bd k)
  · calc
      _ ≤ ∫ k, ∫ t, ‖f t k‖ ∂ν := integral_mono hi.integral_prod_left.norm hi.norm.integral_prod_left
          (fun k => norm_integral_le_integral_norm _)
      _ = ∫ t, (∫ k, ‖f t k‖) ∂ν := integral_integral_swap hi.norm
      _ ≤ ∫ _ : S, C ∂ν := integral_mono_ae hn (integrable_const C) (h.mono fun _ ht => (ht.mass rfl).2)
      _ = C := by simp

theorem mixed_average (F : S → Field r) (hm : ∀ q,Measurable (fun z : K × S => F z.2 q z.1))
    (h : ∀ᵐ t ∂ν,Mixed true n C (F t)) : Mixed true n C (fun q k => ∫ t,F t q k ∂ν) := by
  induction n generalizing F C with
  | zero => exact fun q => cap_average ν (fun t => F t q) (hm q) (h.mono fun _ ht => ht.cap q)
  | succ n ih =>
    refine ⟨fun q => cap_average ν (fun t => F t q) (hm q) (h.mono fun _ ht => ht.cap q),fun i x => ?_⟩
    have hi (q k) : Integrable (fun t => F t q k) ν :=
      (integrable_const C).mono' (((hm q).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable)
        (h.mono fun _ ht => (ht.cap q).bd k)
    have he : step i x (fun q k => ∫ t,F t q k ∂ν) = fun q k => ∫ t,step i x (F t) q k ∂ν := by
      funext q k
      exact (integral_sub (hi _ _) (hi _ _)).symm
    rw [he]
    exact ih (fun t => step i x (F t)) (fun _ => (hm _).sub (hm _)) (h.mono fun _ ht => ht.2 i x)

end UV.HeatLinkMarks.Soft
