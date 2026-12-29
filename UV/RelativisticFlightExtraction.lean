import UV.RelativisticFlightVariance

/-! Power extraction uses cosh minus one, retaining the entire small factor from an independent visit. Keeping the constant term here would lose the required summability. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.Flight

set_option maxHeartbeats 1300000

open UV.SectorPlane ProbabilityTheory
open scoped NNReal RealInnerProductSpace Classical
local notation "S" => Spatial

theorem extract_cosh {n:ℕ} (hn:0<n) (x:ℝ):
    |x|^(2*n)≤((2*n).factorial:ℝ)*(cosh x-1):=by
  have h:=(Real.hasSum_cosh x).summable.sum_le_tsum {0,n} (fun i _=>by
    rw [pow_mul];positivity)
  rw [(Real.hasSum_cosh x).tsum_eq,Finset.sum_pair (Ne.symm hn.ne')] at h
  simp only [mul_zero,pow_zero,Nat.factorial_zero,Nat.cast_one,div_one] at h
  rw [pow_mul,sq_abs,←pow_mul,mul_comm ((2*n).factorial:ℝ),←div_le_iff₀ (by positivity)]
  linarith

theorem moment_from_cosh {W:Type} [MeasurableSpace W] {P:Measure W} [IsProbabilityMeasure P]
    {v:W→ℝ} (m:Measurable v) {C:ℝ} (p:0≤C)
    (h:(∫⁻ w,ENNReal.ofReal (cosh (v w)) ∂P)≤ENNReal.ofReal (1+C)) {n:ℕ} (hn:0<n):
    (∫⁻ w,ENNReal.ofReal (|v w|^(2*n)) ∂P)≤ENNReal.ofReal (((2*n).factorial:ℝ)*C):=by
  have g:∀ w,0≤cosh (v w)-1:=fun w=>sub_nonneg.mpr (Real.one_le_cosh _)
  have e (w:W):ENNReal.ofReal (cosh (v w))=
      ENNReal.ofReal 1+ENNReal.ofReal (cosh (v w)-1):=by
    rw [←ENNReal.ofReal_add zero_le_one (g w),add_sub_cancel]
  simp_rw [e] at h
  rw [lintegral_add_left measurable_const,lintegral_const,measure_univ,mul_one,
    ENNReal.ofReal_add zero_le_one p,ENNReal.add_le_add_iff_left ENNReal.ofReal_ne_top] at h
  have a:0≤((2*n).factorial:ℝ):=by positivity
  rw [ENNReal.ofReal_mul a]
  refine le_trans (lintegral_mono fun w=>ENNReal.ofReal_le_ofReal (extract_cosh hn (v w))) ?_
  simp_rw [ENNReal.ofReal_mul a]
  rw [lintegral_const_mul _ ((cosh_meas m).sub measurable_const).ennreal_ofReal]
  exact mul_le_mul_of_nonneg_left h bot_le


end UV.Flight
