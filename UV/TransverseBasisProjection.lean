import UV.TransverseBasisComplete

/-! The summed curl contraction on a real spatial slice. The unit frame is arbitrary. The value at the origin follows directly from the curl, without dividing by momentum. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.SliceFrame

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.PauliFierz UV.Conversion
local notation "S" => Spatial

theorem skew (k u v:S):
    inner ℝ u (curl k v)= -inner ℝ (curl k u) v:=by
  simp [PiLp.inner_apply,RCLike.inner_apply,Fin.sum_univ_succ,curl,rot,Fin.add_def]
  ring

variable (R:Polarization)

theorem null_axis (k u:S):inner ℝ (axis R k) (curl k u)=0:=by
  unfold axis
  split
  · subst k
    have a:curl 0 u=0:=by ext i;simp [curl,rot]
    rw [a,inner_zero_right]
  · rw [real_inner_smul_left,curl_left,mul_zero]

theorem on_transverse (k u v:S) (h:inner ℝ (axis R k) v=0):
    (∑ r:Fin 2,inner ℝ u (R.vec k r) * inner ℝ v (R.vec k r))=inner ℝ u v:=by
  have a:=(complete R k).sum_inner_mul_inner u v
  rw [complete_eq,Fin.sum_univ_succ] at a
  change inner ℝ u (axis R k) * inner ℝ (axis R k) v +
    (∑ r:Fin 2,inner ℝ u (R.vec k r)*inner ℝ (R.vec k r) v)=_ at a
  rw [h,mul_zero,zero_add] at a
  exact (Finset.sum_congr rfl fun i _=>congrArg _ (real_inner_comm (R.vec k i) v)).trans a

theorem curl_contraction (k u v:S):
    (∑ r:Fin 2,inner ℝ u (curl k (R.vec k r)) * inner ℝ v (curl k (R.vec k r)))=
       ‖k‖^2 * inner ℝ u v - inner ℝ k u * inner ℝ k v:=by
  simp only [skew k u,skew k v,neg_mul_neg]
  exact (on_transverse R k _ _ (null_axis R k v)).trans (lagrange k u v)

theorem rot_contraction (k:S) (i j:Fin 3):
    (∑ r:Fin 2,rot i k (R.vec k r)*rot j k (R.vec k r))=
      ‖k‖^2*(if i=j then 1 else 0) - k i*k j:=by
  have a:=curl_contraction R k (standard i) (standard j)
  rw [orthonormal_iff_ite.mp standard.orthonormal] at a
  simpa only [standard,EuclideanSpace.basisFun_apply,EuclideanSpace.inner_single_left,
    EuclideanSpace.inner_single_right, RCLike.conj_to_real, map_one,one_mul,curl,
    WithLp.ofLp_toLp,PiLp.toLp_apply] using a


end UV.SliceFrame
