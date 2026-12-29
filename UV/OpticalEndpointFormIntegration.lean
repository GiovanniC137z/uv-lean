import UV.OpticalEndpointFormFaithful

/-! Integrating fibrewise Hermitian forms on tests and bounding columns by the unweighted chart norm. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.WilsonForm

set_option maxHeartbeats 1300000

open scoped ComplexInnerProductSpace
variable {V S:Type} [AddCommGroup V] [Module ℂ V]
  [NormedAddCommGroup S] [InnerProductSpace ℂ S]
  {π₀:V→ₗ[ℂ] S}


theorem integrate_pairing {p:ℝ→V→V→ℂ} (s:∀ r∈interval,Pairing (p r))
    (i:∀ x y,Integrable (fun r=>p r x y) dr):Pairing (fun x y=>∫ r,p r x y ∂dr):=by
  refine ⟨fun x y=>?_,fun x y z=>?_,fun x y c=>?_⟩
  · rw [←integral_conj]
    exact integral_congr_ae (radial_ae.mono fun r h=>(s r h).swap x y)
  · rw [←integral_add (i ..) (i ..)]
    exact integral_congr_ae (radial_ae.mono fun r h=>(s r h).add x y z)
  rw [←integral_const_mul]
  exact integral_congr_ae (radial_ae.mono fun r h=>(s r h).scale x y c)

end UV.WilsonForm
