import UV.PhotonLimitWeyl
import UV.ZeroKuboProduct

/-! A positive bounded density defines a probability. Free square-integrable tests remain square-integrable under the normalized tilt. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology RealInnerProductSpace ComplexConjugate ENNReal
namespace UV.PhotonLimit

set_option maxHeartbeats 1300000

open ProbabilityTheory


structure Weight {Ω:Type} [MeasurableSpace Ω] (μ:Measure Ω) where
  f:Ω→ℝ
  meas:Measurable f
  pos:∀ i,0≤f i
  bounded:∃ C,∀ i,‖f i‖≤C
  int:Integrable f μ
  nonzero:0<∫ i,f i ∂μ

namespace Weight
variable {Ω:Type} [MeasurableSpace Ω] {μ:Measure Ω} (W:Weight μ)

def mass:=∫ i,W.f i ∂μ
theorem large:0<W.mass:=W.nonzero
def lawMeasure:=μ.withDensity (fun i=>ENNReal.ofReal (W.f i/W.mass))

theorem ratio (i:Ω):0≤W.f i/W.mass:=div_nonneg (W.pos i) W.large.le

theorem probability:IsProbabilityMeasure W.lawMeasure:=by
  refine ⟨?_⟩
  rw [lawMeasure,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ←ofReal_integral_eq_lintegral_ofReal (W.int.div_const W.mass) (ae_of_all _ W.ratio),
    integral_div,show (∫ i,W.f i ∂μ)=W.mass from rfl,div_self W.large.ne',ENNReal.ofReal_one]
def law:Law:=⟨Ω,inferInstance,W.lawMeasure,W.probability⟩
theorem ac:W.lawMeasure≪μ:=withDensity_absolutelyContinuous _ _

theorem lp (x:Lp ℝ 2 μ):MemLp x 2 W.lawMeasure:=by
  obtain ⟨C,b⟩:=W.bounded
  refine MemLp.of_measure_le_smul (c:=ENNReal.ofReal (C/W.mass)) ENNReal.ofReal_ne_top ?_ (Lp.memLp x)
  rw [←withDensity_const]
  exact withDensity_mono (ae_of_all _ fun i=>ENNReal.ofReal_le_ofReal
    (div_le_div_of_nonneg_right ((le_abs_self _).trans (b i)) W.large.le))

theorem integral (g:Ω→ℝ):(∫ i,g i ∂W.lawMeasure)=(∫ i,g i*W.f i ∂μ)/W.mass:=by
  rw [lawMeasure,integral_withDensity_eq_integral_toReal_smul
    (W.meas.div_const _).ennreal_ofReal (ae_of_all _ fun _=>ENNReal.ofReal_lt_top),←integral_div]
  apply integral_congr_ae
  filter_upwards with i
  rw [ENNReal.toReal_ofReal (W.ratio _),smul_eq_mul]
  ring

theorem complex_integral (g:Ω→ℂ):(∫ i,g i ∂W.lawMeasure)=(∫ i,g i*W.f i ∂μ)/(W.mass:ℂ):=by
  rw [lawMeasure,integral_withDensity_eq_integral_toReal_smul
    (W.meas.div_const _).ennreal_ofReal (ae_of_all _ fun _=>ENNReal.ofReal_lt_top),←integral_div]
  apply integral_congr_ae
  filter_upwards with i
  rw [ENNReal.toReal_ofReal (W.ratio _),Complex.real_smul,Complex.ofReal_div]
  ring

end Weight
end UV.PhotonLimit
