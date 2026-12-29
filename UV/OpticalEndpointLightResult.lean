import UV.OpticalEndpointLightFreeTransfer
import UV.OpticalEndpointLightPhoton
import UV.OpticalEndpointLightShift

/-! Final statement in free product spectral coordinates. The prepared state is evolved with H itself (no additive normalization shift), while the transition law uses gaps from its actual bottom. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.RadialLight

set_option maxHeartbeats 1300000

variable {Ω:Type} [MeasurableSpace Ω] {P:Measure Ω}
variable {I A C:Type} [Countable I] [IsProbabilityMeasure P]
  {R:Depth P} {L:Torus I} (U:Product A C P) (B:Bath R L) (e k:ℝ) (hk:0<k)

open Resolution.Realized Transfer

theorem unit_speed_radial_light:
    let M:=Hamiltonian U.form U.positive B e k hk
    (∀ᵐ w ∂P,HasSum (fun i=>gain (R.r w) e (L.k i)^2*B.ξ i w^2) ((B.other e).W w^2)) ∧
    ∃ μ x,M.Bottom μ ∧ ‖M.base x‖=1 ∧ M.Wave μ x ∧
    Tendsto (fun t=>prepared (flow M.basis (Mode.one 0 (vacuum P)) (M.freq 1) t))
      atTop (𝓝 (M.base x)) ∧
    M.Features R.R e μ x ∧
    (e≠0→P.map R.r ≪ volume→∃ u v:ℝ,u≠v ∧ 0<M.law μ x {u} ∧ 0<M.law μ x {v}):=by
  intro M
  obtain ⟨g,μ,x,s,m,z⟩:=radial_light U.form U.positive B e k hk
  exact ⟨g,μ,x,s.1,s.2.1,s.2.2.1,M.original s,m,z⟩


end UV.RadialLight
