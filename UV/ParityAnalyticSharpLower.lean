import UV.ParityAnalyticSharpAverage

/-! Sharp rather than exponential upper limit for the signed
phase. Optical inclusivity gives the lower bound at any fixed
strictly positive reference v, uniformly for large R. -/

noncomputable section
open MeasureTheory Filter Set Complex Matrix
open scoped Topology Matrix ComplexConjugate
namespace UV.ParityFinish

set_option maxHeartbeats 1200000

variable {b : ℝ → ℝ} {M A B R m : ℝ} {r : ℕ}

theorem threshold_sharp (hm : 0<m) (hR : m^2≤R) :
    sharp (step m) (m^2) R=Real.log (R/(m^2)) := by
  have hp := sq_pos_of_pos hm
  rw [sharp,←integral_inv_of_pos hp (hp.trans_le hR),
    intervalIntegral.integral_of_le hR,intervalIntegral.integral_of_le hR]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
  simp [step,hv.1]

theorem compare_sharp (hb : Measurable b) (hM : ∀ v,|b v|≤M)
    (h : Includes b m r) (hA : 0<A) (hR : A≤R) :
    (r:ℝ)*sharp (parityPhaseCut (step m)) A R ≤ sharp (parityPhaseCut b) A R := by
  have hp := hA.trans_le hR
  have ht := (sharp_int (parity_phase_cut_measurable (step_measurable m))
    (parity_phase_cut_bound (step_abs m)) hA hp).1
  have hi := (sharp_int (parity_phase_cut_measurable hb) (parity_phase_cut_bound hM) hA hp).1
  simp only [sharp,intervalIntegral.integral_of_le hR,←integral_const_mul]
  apply integral_mono_ae (ht.const_mul _) hi
  have hs : Ioc A R⊆Ioi (0:ℝ) := fun _ hy => hA.trans hy.1
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hs h,ae_restrict_mem measurableSet_Ioc]
    with S hS hS'
  rw [←mul_div_assoc]
  exact div_le_div_of_nonneg_right hS (hA.trans hS'.1).le

theorem sharp_lower (hb : Measurable b) (hM : ∀ v,|b v|≤M)
    (hm : 0<m) (h : Includes b m r) (hB : 0<B) :
    ∃ C : ℝ,∀ R≥m^2,(r:ℝ)*Real.log (R/B)-C≤sharp b B R := by
  let p := m^2
  have hp : 0<p := sq_pos_of_pos hm
  refine ⟨6*(loss M p B+(r:ℝ)*loss 1 p p)+(r:ℝ)*Real.log (p/B),?_⟩
  intro R hR
  have hi := compare_sharp hb hM h hp hR
  have hu := (abs_le.mp (average_error hb hM hp hB hR)).2
  have hl := (abs_le.mp (average_error (step_measurable m) (step_abs m) hp hp hR)).1
  have ht : sharp (step m) p R=Real.log (R/p) := threshold_sharp hm hR
  rw [ht] at hl
  have he : Real.log (R/B)=Real.log (R/p)+Real.log (p/B) := by
    have hs := hp.trans_le hR
    rw [Real.log_div hs.ne' hB.ne',Real.log_div hs.ne' hp.ne',Real.log_div hp.ne' hB.ne']
    ring
  rw [he]
  linarith only [hi,hu,mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg r)]

end UV.ParityFinish
