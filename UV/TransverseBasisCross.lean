import UV.PauliFierzPolarization
import UV.MagneticConversionPhoton

/-! The spatial curl is transverse in both arguments. Its norm identity provides the missing axis at zero without discarding either unit vector. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.SliceFrame

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.PauliFierz UV.Conversion
local notation "S" => Spatial

def curl (u v:S) : S:=WithLp.toLp 2 (fun i=>rot i u v)

theorem curl_left (u v:S):inner ℝ u (curl u v)=0:=by
  simp [PiLp.inner_apply, RCLike.inner_apply, Fin.sum_univ_succ,curl,rot,Fin.add_def]
  ring

theorem curl_right (u v:S):inner ℝ v (curl u v)=0:=by
  simp [PiLp.inner_apply, RCLike.inner_apply, Fin.sum_univ_succ,curl,rot,Fin.add_def]
  ring

theorem lagrange (k u v:S):
    inner ℝ (curl k u) (curl k v) =
      ‖k‖^2 * inner ℝ u v - inner ℝ k u * inner ℝ k v:=by
  rw [←real_inner_self_eq_norm_sq]
  simp [PiLp.inner_apply, RCLike.inner_apply, Fin.sum_univ_succ,curl,rot,Fin.add_def]
  ring

theorem curl_unit {u v:S} (a:‖u‖=1) (b:‖v‖=1) (c:inner ℝ u v=0):
    ‖curl u v‖=1:=by
  have d:=lagrange u v v
  rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,c,a,b] at d
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by linarith)

theorem curl_swap (u v:S):curl u v= -curl v u:=by
  ext i
  simp [curl,rot]
  ring


end UV.SliceFrame
