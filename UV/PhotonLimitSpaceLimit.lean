import UV.PhotonLimitSpaceStable
import UV.PhotonLimitSpaceAction
import UV.PhotonLimitSpaceIso

/-! Original action in a translated chart, with the same finite Gaussian panels. No stationarity assumption is supplied concerning the interacting measure. -/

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
open Space
variable (K:Mode→ℂ)

variable (u:Input)
def rotated (n:ℕ):Sheet Sample where
  j k p:=truncated (k:=k) S.pos S.a n (p.1,rotate (turnBack K) p.2)
  mj k:=(partial_meas S.pos S.a k n).comp (measurable_fst.prodMk
    ((rotate_m (turnBack K)).comp measurable_snd))
  p:=circleRead K n u
  mp:=by unfold circleRead SlabPhoton.cylinder;fun_prop

theorem rot_left (p:∀ k,‖K k‖=1) (L:ℝ):
    Tendsto (fun n=>∫ x,(S.params L).weight (S.rotated K u n) x ∂white Key)
      atTop (𝓝 (S.raw L u)):=by
  refine (Space.stable S.pos S.ha K p).weight (S.params L)
    (U:=S.rotated K u) (V:=S.target u)
    ⟨?_,fun _ P=>(Join.full_probe S.pos S.ha P).symm,u,fun _ _=>rfl,EventuallyEq.rfl⟩
  intro n k P x
  exact (circle K (panels n) (feature S.pos S.a P) x).symm

theorem rot_val (L:ℝ) (n:ℕ) (x:Sample):
    (S.params L).value (S.rotated K u n) x=
    logProj S.pos S.m S.σ S.g S.a L S.q n (rotate (turnBack K) x):=
  restore S.pos L S.q S.m S.σ S.g S.a n (rotate (turnBack K) x)

def rotateProbe (y:Spatial):Input→ₗᵢ[ℝ]Input:=turnInputs (phase S.R y) (phase_unit y S.R)

theorem translated (y:Spatial) (L:ℝ):
    S.raw L (S.rotateProbe y u)=S.raw L u:=by
  have h:=S.rot_left (fun _=>1) (S.rotateProbe y u) (fun _=>norm_one) L
  refine tendsto_nhds_unique h ((S.rot_left (phase S.R y) u (phase_unit y S.R) L).congr ?_)
  intro n
  apply integral_congr_ae
  filter_upwards with x
  have l (v:Sample):rotate (fun _=>1) v=v:=by
    ext i
    rcases i with ⟨i,⟨b,j⟩,k⟩
    cases b <;> simp [rotate,component]
  rw [Params.weight,Params.weight,rot_val,rot_val,translate_log]
  rw [show turnBack (fun _=>1)=(fun _=>1) from funext fun _=>map_one _,l]
  apply congrArg (_*·)
  apply congrArg character
  change SlabPhoton.cylinder _ (rotate (phase S.R y) u) _=
    SlabPhoton.cylinder _ (rotate (fun _=>1) (S.rotateProbe y u)) _
  rw [l]
  rfl

end Cell
end UV.PhotonLimit
