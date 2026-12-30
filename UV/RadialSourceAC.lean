import UV.CompletionWeightedRadialCurvatureAC

/-! Absolute continuity up to the prepared endpoint follows from the
original primitive bounds. No extra endpoint differentiability is used. -/
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology
namespace UV.WeightedRadialCurvatureSource
open AbsoluteContinuity WeightedRadialCurvature

theorem smooth_ac {f g : ℝ → ℝ} {a b : ℝ} (hab : a≤b) (hg : ContinuousOn g (Icc a b))
    (hd : ∀ r ∈ Icc a b, HasDerivAt f (g r) r) :
    AbsolutelyContinuousOnInterval f a b := by
  have hi : IntervalIntegrable g volume a b := by
    apply ContinuousOn.intervalIntegrable; rwa [uIcc_of_le hab]
  have hc : AbsolutelyContinuousOnInterval (fun _ => f a) a b :=
    (LipschitzWith.const _).lipschitzOnWith.absolutelyContinuousOnInterval
  refine congr_on ((interval_primitive_absoluteContinuous hi left_mem_uIcc).fun_add hc) ?_
  rw [uIcc_of_le hab]
  intro r hr
  have hs : uIcc a r ⊆ Icc a b := by rw [uIcc_of_le hr.1];exact Icc_subset_Icc le_rfl hr.2
  exact (congrArg (· + f a) (intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x hx => hd x (hs hx)) (hg.mono hs).intervalIntegrable)).trans (sub_add_cancel _ _)

theorem identity_ac (a b : ℝ) : AbsolutelyContinuousOnInterval (fun r : ℝ => r) a b :=
  LipschitzWith.id.lipschitzOnWith.absolutelyContinuousOnInterval

theorem power_ac (a b : ℝ) (n : ℕ) :
    AbsolutelyContinuousOnInterval (fun r : ℝ => r^n) a b := by
  induction n with
  | zero =>
    simp only [pow_zero]
    exact (LipschitzWith.const _).lipschitzOnWith.absolutelyContinuousOnInterval
  | succ n ih => simpa only [pow_succ] using ih.fun_mul (identity_ac a b)

theorem inv_derivative (n : ℕ) {r : ℝ} (hr : 0<r) :
    HasDerivAt (fun x : ℝ => (x^n)⁻¹) (-(n:ℝ)/r^(n+1)) r := by
  have h := ((hasDerivAt_id' r).pow n).inv (show r^n ≠ 0 from pow_ne_zero n hr.ne')
  refine h.congr_deriv ?_
  cases n with
  | zero => simp
  | succ n =>
    simp only [Pi.pow_apply,Nat.add_sub_cancel,mul_one,pow_succ,neg_div]
    field_simp

theorem reciprocal_ac {a b : ℝ} (ha : 0<a) (hab : a≤b) (n : ℕ) :
    AbsolutelyContinuousOnInterval (fun r : ℝ => (r^n)⁻¹) a b := by
  refine smooth_ac (g:=fun r => -(n:ℝ)/r^(n+1)) hab
    (continuousOn_const.div (continuousOn_id.pow _) (fun x hx => pow_ne_zero _ (ha.trans_le hx.1).ne'))
    (fun r hr => inv_derivative n (ha.trans_le hr.1))

variable {f g : ℝ → ℝ} (D : SourceFiniteCurvatureProfile f g)
include D

theorem action_ac : AbsolutelyContinuousOnInterval f 0 1 ∧ AbsolutelyContinuousOnInterval g 0 1 := by
  have hF := (toIntegralData D)
  have hf : IntervalIntegrable g volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le zero_le_one]; exact D.slope_continuous
  have hg : IntervalIntegrable (deriv g) volume 0 1 := by
    apply IntegrableOn.intervalIntegrable; rw [uIcc_of_le zero_le_one]
    exact source_acceleration_integrable D
  constructor
  · refine congr_on (interval_primitive_absoluteContinuous hf left_mem_uIcc) ?_
    rw [uIcc_of_le zero_le_one]
    exact fun _ hx => profile_primitive hF hx
  refine congr_on (interval_primitive_absoluteContinuous hg left_mem_uIcc) ?_
  rw [uIcc_of_le zero_le_one]
  exact fun _ hx => slope_primitive hF hx

theorem segment_ac {a : ℝ} (ha : 0<a) (hb : a≤1) :
    AbsolutelyContinuousOnInterval f a 1 ∧ AbsolutelyContinuousOnInterval g a 1 := by
  have h : uIcc a 1 ⊆ uIcc (0:ℝ) 1 := by
    rw [uIcc_of_le hb,uIcc_of_le zero_le_one]
    exact Icc_subset_Icc ha.le le_rfl
  exact ⟨(action_ac D).1.mono h,(action_ac D).2.mono h⟩

theorem segment_deriv {a : ℝ} (ha : 0<a) (hb : a≤1) :
    ∀ᵐ r ∂volume.restrict (uIcc a 1),
      0<r ∧ 0<f r ∧ HasDerivAt f (g r) r ∧ HasDerivAt g (deriv g r) r := by
  have hd := ac_ae_hasDerivAt (segment_ac D ha hb).2
  rw [uIcc_of_le hb] at hd ⊢
  have h1 : ∀ᵐ r ∂volume.restrict (Icc a 1), r ≠ (1:ℝ) :=
    ae_restrict_of_ae (by simp [ae_iff])
  filter_upwards [hd,ae_restrict_mem measurableSet_Icc,h1] with r hr hx hn
  have hi : r ∈ Ioo (0:ℝ) 1 := ⟨ha.trans_le hx.1,lt_of_le_of_ne hx.2 hn⟩
  exact ⟨hi.1,D.profile_positive r hi,D.profile_derivative r hi,hr⟩

end UV.WeightedRadialCurvatureSource
