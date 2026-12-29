import UV.OpticalEndpointLightNonconstant
import UV.OpticalEndpointLightIntegrated
import UV.OpticalEndpointLightHeatData
import UV.OpticalEndpointLightSeparation
import UV.OpticalEndpointLightObservables

/-! Unit-speed photon spectral weight with fluctuating depth. The inputs are free ground and transfer data, nonzero torus frequencies, and a finite fourth inverse moment. The interaction uses the same radial coordinate for every photon. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.RadialLight

set_option maxHeartbeats 1300000

variable {V:Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
variable {Ω:Type} [MeasurableSpace Ω] {P:Measure Ω}
variable {I:Type} [Countable I] [CompleteSpace V] [IsProbabilityMeasure P]
  {R:Depth P} {L:Torus I}
variable (H:Heat V P) (p:Preserves H.spectrum) (B:Bath R L) (e k:ℝ) (hk:0<k)

abbrev Hamiltonian:=(H.domain p).coupled (B.other e) R e k hk

theorem spring_at (v:State P):∀ᵐ w ∂P,(Hamiltonian H p B e k hk).spring v w=
    (UV.RadialPhoton.radialStiffness e k (R.r w):ℂ)*v w:=
  (H.domain p).force_at (B.other e) R e k hk v

theorem radial_light:
    let M:=Hamiltonian H p B e k hk
    (∀ᵐ w ∂P,HasSum (fun i=>gain (R.r w) e (L.k i)^2*B.ξ i w^2) ((B.other e).W w^2)) ∧
    ∃ μ x,M.Selected (vacuum P) μ x ∧ M.Features R.R e μ x ∧
    (e≠0→P.map R.r ≪ volume→∃ u v:ℝ,u≠v ∧ 0<M.law μ x {u} ∧ 0<M.law μ x {v}):=by
  intro M
  have g:=(H.domain p).cone (B.other e) R e k hk
  obtain ⟨μ,x,h⟩:=M.selected vacuum_norm g
  obtain ⟨f,t,a,u⟩:=h
  exact ⟨B.all_modes e,μ,x,⟨f,t,a,u⟩,
    M.features a t f ((H.domain p).unit_bound (B.other e) R e k hk t),
    fun z r=>M.two_atoms a t f ((H.domain p).stiffness (B.other e) R e k hk z r)⟩


end UV.RadialLight
