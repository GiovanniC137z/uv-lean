import UV.PhotonLimitSecond
import UV.PhotonLimitFirstLimit

/-! Recover the interacting covariance and its invariance under simultaneous spatial translations or local shifts in time. -/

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
namespace TimeLimit
variable {S:Cell} (D:S.TimeLimit)

def cov (v w:Input):=⟪D.A v,D.A w⟫

theorem symm (v w:Input):D.cov v w=D.cov w v:=real_inner_comm ..
theorem sq_cov (v:Input):D.cov v v=‖D.A v‖^2:=real_inner_self_eq_norm_sq _

theorem by_char {v w:Input} (h:∀ a:ℝ,D.char (a • v)=D.char (a • w)):
    ‖D.A v‖^2=‖D.A w‖^2:=by
  apply D.P.weyl_norm
  intro a
  simpa only [char,map_smul] using h a

theorem space_pair (v w:Input) (y:Spatial):
    D.cov (S.rotateProbe y v) (S.rotateProbe y w)=D.cov v w:=by
  have l (x:Input):‖D.A (S.rotateProbe y x)‖^2=‖D.A x‖^2:=
    D.by_char fun a=>by rw [←map_smul,D.space]
  have q:=l (v-w)
  rw [map_sub,map_sub,map_sub,norm_sub_sq_real,norm_sub_sq_real,l,l] at q
  unfold cov
  linarith

theorem time_norm {f:ℝ→Input} (h:S.Local f) (t:ℝ):‖D.A (f t)‖^2=‖D.A (f 0)‖^2:=
  D.by_char fun a=>D.time (h.smul a) t

theorem time_pair {f g:ℝ→Input} (h:S.Local f) (b:S.Local g) (t:ℝ):
    D.cov (f t) (g t)=D.cov (f 0) (g 0):=by
  have q:=D.time_norm (h.add b) t
  simp only [map_add,norm_add_sq_real,D.time_norm h t,D.time_norm b t] at q
  unfold cov
  linarith

end TimeLimit
end Cell
end UV.PhotonLimit
