import UV.PhotonLimitRow
import UV.PhotonLimitRotateTap
import UV.PhotonLimitTransverse

/-! One real cosine mode built from both signed reciprocal sites and a projected three-vector. The pair occurs twice in the signed sum. -/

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
variable (S:Cell)

variable (k:Mode) (t:ℝ) (v:Spatial)

def pair:Spatial→ₗ[ℝ] Input:=
  ((S.row k true t)+(S.row (rev k) true t)).comp (projection S.R k).toLinearMap

theorem pair_def:S.pair k t v=S.row k true t (projection S.R k v)+
    S.row (rev k) true t (projection S.R k v):=rfl
theorem pair_rev:S.pair (rev k) t v=S.pair k t v:=by
  rw [pair_def,rev_rev,rev_proj,pair_def,add_comm]

theorem pair_ct:Continuous (fun s=>S.pair k s v):=
  (S.row_cont ..).add (S.row_cont ..)
theorem pair_local (s:ℝ):S.Local (fun u=>S.pair k (u+s) v):=
  (S.row_local ..).add (S.row_local ..)
theorem pair_half (p:0≤t):S.Paired (S.pair k (-t) v) (S.pair k t v):=
  (S.row_pair _ _ _ p).add (S.row_pair _ _ _ p)

theorem pair_inner (s:ℝ) (w:Spatial):
    ⟪S.pair k t v,S.pair k s w⟫=2*⟪projection S.R k v,projection S.R k w⟫*
      Spectral.base (freq S.R k) (t-s):=by
  have a:=distinct k
  simp [pair_def,inner_add_left,inner_add_right,rows,a,Ne.symm a,rev_freq]
  ring

theorem pair_norm:‖S.pair k t v‖^2=‖projection S.R k v‖^2/freq S.R k:=by
  rw [←real_inner_self_eq_norm_sq,pair_inner,real_inner_self_eq_norm_sq,Spectral.base,sub_self,
    abs_zero,mul_zero,exp_zero]
  ring


end Cell
end UV.PhotonLimit
