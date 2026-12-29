import UV.PhotonLimitTame
import UV.PhotonLimitDouble

/-! Fubini with explicit control before cancellation. The resulting unsmoothed Maxwell and spectral formulas are absolutely integrable in momentum. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology RealInnerProductSpace ComplexConjugate ENNReal
namespace UV.PhotonLimit

set_option maxHeartbeats 1300000

open ProbabilityTheory
open SlabPhoton SlabPhoton.Vacuum
open UV.SectorPlane UV.SectorPlane.OrderedTwoBandPath
open Join Comparison
namespace Cell
open Parameters Mesh
namespace Family
variable {P:Parameters} {C q:ℝ} (G:Family P C q)

set_option synthInstance.maxHeartbeats 120000


namespace Tame
variable {K:Spatial→ℝ→ℝ} (h:Tame K) (f g:Profile)

theorem joint_outer (u:Spatial):
    (∫ z,joined K f g (z,u))=fuel u*cross (K u) u f g:=
  integral_const_mul (fuel u) (integrand (K u) u f g)

theorem joint_inner (z:PairSpace):
    (∫ u,joined K f g (z,u))=weight f g z*dressed K z:=by
  rw [dressed,←integral_const_mul]
  apply integral_congr_ae
  filter_upwards with u
  unfold joined integrand
  dsimp only
  ring

include h
theorem joint_raw:
    (fun u=>∫ z,joined K (restore f) (restore g) (z,u))=ᵐ[volume]raw K f g:=by
  obtain ⟨M,e⟩:=h.1
  filter_upwards [e] with u b
  let L:Envelope:=⟨K u,b.1,M,b.2⟩
  rw [joint_outer,raw,fuel,←L.cancel_both u f g]
  change _=Mesh.coeff*‖u‖⁻¹*(smooth u^2*cross (K u) u (restore f) (restore g))
  ring

theorem raw_int:Integrable (raw K f g):=
  (h.joint (restore f) (restore g)).integral_prod_right.congr (h.joint_raw f g)

theorem transfer:(∫ z,weight (restore f) (restore g) z*dressed K z)=∫ u,raw K f g u:=by
  simp_rw [←joint_inner]
  rw [←integral_prod _ (h.joint (restore f) (restore g)),
    integral_prod_symm _ (h.joint (restore f) (restore g))]
  exact integral_congr_ae (h.joint_raw f g)
end Tame

end Family
end Cell
end UV.PhotonLimit
