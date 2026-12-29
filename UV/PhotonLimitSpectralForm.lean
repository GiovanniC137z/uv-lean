import UV.PhotonLimitPolar
import UV.PhotonLimitExactForms

/-! The physical mode transform represents the tested covariance of the extracted photon law in every real direction. The exceptional set is chosen independently of the real transverse unit vector. -/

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


def spectral (F:Spatial→ℝ→ℝ) (f g:Profile) (u:Spatial):=
  (2*π)⁻¹^3*cross (F u) u f g
namespace Average
variable {G} (W:G.Average)

theorem as_physical (f g:Profile) (v:Spatial):
    raw (fun ξ=>W.kernel ξ v v) f g=spectral (fun ξ=>W.physical ξ v) f g:=by
  funext u
  unfold raw spectral cross
  dsimp only
  rw [←integral_const_mul,←integral_const_mul]
  apply integral_congr_ae
  filter_upwards with z
  simp only [Family.integrand,physical,Mesh.coeff,div_eq_mul_inv,mul_inv_rev]
  ring

theorem spectral_form (v:Spatial) (f g:Profile):
    Integrable (spectral (fun ξ=>W.physical ξ v) f g) ∧
    ⟪G.potential (polar v f) plain,G.potential (polar v g) plain⟫=
    ∫ u,spectral (fun ξ=>W.physical ξ v) f g u:=by
  rw [←W.as_physical f g v,polar_potential,polar_potential]
  exact ⟨(W.tame v v).raw_int f g,W.scalar_pair f g v⟩
end Average

end Family
end Cell
end UV.PhotonLimit
