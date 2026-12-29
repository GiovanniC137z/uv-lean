import UV.RadialLipschitzDominated

/-! Simultaneous strong convergence of the smooth coefficients and their differentiated multipliers for every L² vector. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.WilsonForm.Decay.Localization

set_option maxHeartbeats 1300000

open Band
open scoped NNReal

variable {w:ℝ→ℝ} (t:Sequence w)
    {S:Type} [NormedAddCommGroup S] [InnerProductSpace ℂ S] (u:Chart.Space S)

namespace Sequence
theorem coefficients (j:ℕ):Bound (t.W j).w t.B:=t.uniform j ▸ bounded (t.W j)
theorem slopes (j:ℕ):Bound (deriv (t.W j).w) t.B:=t.uniform j ▸ bounded_deriv (t.W j)
theorem pointwise:∀ᵐ r ∂dr,Tendsto (fun j=>(t.W j).w r) atTop (𝓝 (w r)):=
  radial_ae.mono fun r h=>t.value r h
theorem limit:Bound w t.B:=bound_limit t.pointwise t.coefficients
theorem gradient:Bound (deriv w) t.B:=bound_limit t.derivs t.slopes

theorem strong_value :
    Tendsto (fun j=>(bounded (t.W j)).act u) atTop (𝓝 (t.limit.act u)):=
  strong t.coefficients u (v:=t.limit) t.pointwise

theorem strong_slope :
    Tendsto (fun j=>(bounded_deriv (t.W j)).act u) atTop (𝓝 (t.gradient.act u)):=
  strong t.slopes u (v:=t.gradient) t.derivs

end Sequence


end UV.WilsonForm.Decay.Localization
