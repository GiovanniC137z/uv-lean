import UV.HeatBulkRunPoint
import UV.PhotonLimitTemperedVector

/-! Integrating matched position observables over the full sector plane preserves simultaneous convergence for every Schwartz source. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology RealInnerProductSpace ComplexConjugate ENNReal
namespace UV.HeatBulk

set_option maxHeartbeats 1300000

open SlabPhoton
open UV.SectorPlane UV.HeatLinkMarks UV.HeatLinkMaxwell UV.ResumeCurvatureSmooth
open UV.NextCurvatureLaw UV.ExtendCurvaturePotential UV.ContinueCurvatureModes
open UV.RevisionCurvatureDeterminant (latticeFrequency)
open UV.FurtherCurvatureShell
open Periodic Harmonics Source
open scoped ContDiff
namespace Volume
open Detector PhotonLimit
open scoped Classical
namespace Model.Run
variable {M:Model} {t:ℕ→Box} (G:M.Run t)
open scoped BoundedContinuousFunction
open BoundedContinuousFunction

set_option synthInstance.maxHeartbeats 145000
variable (f:SchwartzMap V ℝ) (v:V)
def ray (x:V):Joint G.P:=f x • G.traj v x
theorem ray_ct:Continuous (G.ray f v):=f.continuous.smul (G.traj_ct v)
theorem ray_i:Integrable (G.ray f v):=by
  have i:Integrable f (volume:Measure V):=f.integrable
  refine (i.norm.mul_const (max (size*‖v‖) (M.price*‖v‖))).mono' (G.ray_ct f v).aestronglyMeasurable ?_
  filter_upwards with x
  rw [ray,norm_smul]
  exact mul_le_mul_of_nonneg_left (G.traj_norm v x) (norm_nonneg _)

def beam:Joint G.P:=∫ x,G.ray f v x
theorem beam_mem:G.beam f v∈G.bond:=
  PhotonLimit.Cell.closed_read _ G.complete (G.ray_ct f v) (G.ray_i f v)
    fun x=>G.bond.smul_mem _ (G.stamped v x)

def read (D:Law) (n:ℕ):Joint D→L[ℝ] Input:=
  (evalCLM ℝ n).comp (ContinuousLinearMap.fst ℝ _ _)

def sensor (B:Box) (f:SchwartzMap V ℝ) (v:V):Input:=∫ x,f x • point B.pos x v

theorem beam_at (n:ℕ):(G.beam f v).1 n=sensor (t n) f v:=
  ((read G.P n).integral_comp_comm (G.ray_i f v)).symm
theorem beam_final:
    (G.beam f v).2=∫ x,f x • G.X x v:=
  ((ContinuousLinearMap.snd ℝ (ℕ→ᵇInput) G.P.H).integral_comp_comm (G.ray_i f v)).symm

theorem matched:G.chart.Match (fun n=>M.A (t n) (sensor (t n) f v)) (∫ x,f x • G.X x v):=by
  simp_rw [←G.beam_at,←G.beam_final]
  exact G.beam_mem f v

end Model.Run
end Volume
end UV.HeatBulk
