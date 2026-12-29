import UV.RelativisticFlightVariance

/-! Absolute summability of shell totals on a full-measure set. This statement concerns the compensated shell sum, never the sum of absolute individual jumps. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.Flight

set_option maxHeartbeats 1300000

open UV.SectorPlane ProbabilityTheory
open scoped NNReal RealInnerProductSpace Classical
local notation "S" => Spatial
variable {W E:Type} [MeasurableSpace W] {P:Measure W} [IsProbabilityMeasure P]
variable [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]


theorem geom_first {f:W→E} (m:Measurable f) {C:ℝ} (p:0≤C) (n:ℕ)
    (h:(∫⁻ w,ENNReal.ofReal (‖f w‖^2) ∂P)≤ENNReal.ofReal (C/(4:ℝ)^n)):
    (∫⁻ w,ENNReal.ofReal (‖f w‖) ∂P)≤ENNReal.ofReal ((1+C)*(1/2:ℝ)^n):=by
  let r:ℝ:=(1/2)^n
  let t:ℝ:=2^n
  have rt:0<r:=by unfold r;positivity
  have tp:0<t:=by unfold t;positivity
  have e:t*r=1:=by unfold t r;rw [←mul_pow];norm_num
  have u (x:ℝ):x≤r+t*x^2:=by
    apply le_of_mul_le_mul_left _ rt
    rw [mul_add,←mul_assoc,mul_comm r t,e]
    nlinarith [sq_nonneg (x-r)]
  calc
    _ ≤ ∫⁻ w,ENNReal.ofReal (r+t*‖f w‖^2) ∂P:=lintegral_mono fun _=>ENNReal.ofReal_le_ofReal (u _)
    _ = ENNReal.ofReal r+ENNReal.ofReal t*(∫⁻ w,ENNReal.ofReal (‖f w‖^2) ∂P):=by
      simp_rw [ENNReal.ofReal_add rt.le (mul_nonneg tp.le (sq_nonneg _)),ENNReal.ofReal_mul tp.le]
      rw [lintegral_add_left measurable_const,lintegral_const_mul _ (m.norm.pow_const 2).ennreal_ofReal,
        lintegral_const,measure_univ,mul_one]
    _ ≤ ENNReal.ofReal r+ENNReal.ofReal t*ENNReal.ofReal (C/(4:ℝ)^n):=by gcongr
    _ = _ :=by
      rw [←ENNReal.ofReal_mul tp.le,←ENNReal.ofReal_add rt.le (by positivity)]
      congr 1
      unfold t r
      rw [show (4:ℝ)=2^2 from by norm_num,←pow_mul,mul_comm 2 n,pow_mul,one_div,inv_pow]
      field_simp

theorem geometric_ae [CompleteSpace E] {f:ℕ→W→E} (m:∀ n,Measurable (f n)) {C:ℝ} (p:0≤C)
    (h:∀ n,(∫⁻ w,ENNReal.ofReal (‖f (n+1) w‖^2) ∂P)≤ENNReal.ofReal (C/(4:ℝ)^n)):
    ∀ᵐ w ∂P,Summable fun n=>f n w:=by
  have a:Summable (fun n:ℕ=>(1+C)*(1/2:ℝ)^n):=(summable_geometric_of_lt_one (by norm_num)
    (show (1/2:ℝ)<1 by norm_num)).mul_left _
  let g:=fun n w=>ENNReal.ofReal (‖f (n+1) w‖)
  have b:∀ n,Measurable (g n):=fun n=>(m _).norm.ennreal_ofReal
  have c:(∫⁻ w,∑' n,g n w ∂P)<⊤:=by
    rw [lintegral_tsum (fun n=>(b n).aemeasurable)]
    refine lt_of_le_of_lt (ENNReal.tsum_le_tsum fun n=>geom_first (m _) p n (h n)) ?_
    rw [←ENNReal.ofReal_tsum_of_nonneg (fun n=>by positivity) a]
    exact ENNReal.ofReal_lt_top
  filter_upwards [ae_lt_top (Measurable.ennreal_tsum b) c.ne] with w hw
  apply (summable_nat_add_iff 1).mp
  apply Summable.of_norm
  have d:Summable (fun n=>‖f (n+1) w‖₊):=by
    rw [←ENNReal.tsum_coe_ne_top_iff_summable]
    simpa only [g,ofReal_norm_eq_enorm,coe_nnnorm] using hw.ne
  exact NNReal.summable_coe.mpr d


end UV.Flight
