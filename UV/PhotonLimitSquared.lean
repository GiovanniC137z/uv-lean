import UV.PhotonLimitMixing
import UV.PhotonMass

/-! The physical squared-frequency measure is the pushforward of the weighted positive rate law. Its finiteness will follow from the comparisons. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology RealInnerProductSpace ComplexConjugate ENNReal
namespace UV.PhotonLimit

set_option maxHeartbeats 1300000

open ProbabilityTheory
namespace Spectral


open UV.PhotonBand

def squared (μ:Measure ℝ):=(μ.withDensity (fun E=>ENNReal.ofReal (2*E))).map (fun E=>E^2)
theorem supported (μ:Measure ℝ):∀ᵐ s ∂squared μ,0≤s:=by
  apply (ae_map_iff (by fun_prop : AEMeasurable (fun E:ℝ=>E^2) _) measurableSet_Ici).mpr
  exact ae_of_all _ fun E=>sq_nonneg E

variable (μ:Measure ℝ) [IsFiniteMeasure μ] (s:∀ᵐ E ∂μ,0≤E)
include s

omit [IsFiniteMeasure μ] in
theorem resolution (ω:ℝ):response (squared μ) (ω^2)=2*∫ E,value ω E ∂μ:=by
  rw [response,squared,integral_map (by fun_prop : AEMeasurable (fun E:ℝ=>E^2) _)
    (by apply Measurable.aestronglyMeasurable;fun_prop : AEStronglyMeasurable (fun x:ℝ=>(ω^2+x)⁻¹) _),
    integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (ae_of_all _ fun _=>ENNReal.ofReal_lt_top),←integral_const_mul]
  apply integral_congr_ae
  filter_upwards [s] with E u
  rw [ENNReal.toReal_ofReal (by positivity),smul_eq_mul,value,div_eq_mul_inv,mul_assoc]

theorem resolved {ω:ℝ} (w:0<ω):
    Tendsto (fun n=>∫ E,value ω (E+gap n) ∂μ) atTop (𝓝 (∫ E,value ω E ∂μ)):=by
  apply tendsto_integral_of_dominated_convergence (fun _=>1/ω)
  · intro n;apply Measurable.aestronglyMeasurable;unfold value;fun_prop
  · exact integrable_const _
  · intro n
    filter_upwards [s] with E u
    exact v_bound w (add_nonneg u (gap_pos n).le)
  filter_upwards with E
  have e:=gaps.const_add E
  rw [add_zero] at e
  exact e.div (tendsto_const_nhds.add (e.pow 2)) (by positivity)

end Spectral
end UV.PhotonLimit
