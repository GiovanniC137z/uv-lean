import UV.PhotonLimitTrajectory
import UV.PhotonLimitSide

/-! Spatial and temporal testing on the single joint probability chart. The same integral determines all boxes and the limiting random variable. -/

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


set_option synthInstance.maxHeartbeats 160000
instance eventHaar:Measure.IsAddHaarMeasure (volume : Measure Event):=
  inferInstanceAs (Measure.IsAddHaarMeasure ((volume : Measure ℝ).prod (volume : Measure Spatial)))

abbrev Profile:=SchwartzMap Event ℝ
abbrev View:=C(Event,Event)
def plain:View:=ContinuousMap.id Event
def turn:View:=⟨fun x=>(-x.1,x.2),continuous_fst.neg.prodMk continuous_snd⟩
def move (h:Event):View:=⟨fun x=>h+x,continuous_const.add continuous_id⟩
def point (v:Spatial) (x:Event):Probe:=(x.1,x.2,v)
theorem point_ct (v:Spatial):Continuous (point v):=
  continuous_fst.prodMk (continuous_snd.prodMk continuous_const)

variable (f:Profile) (v:Spatial) (τ:View)
def ray (x:Event):Joint G.law:=f x • G.trajectory (point v (τ x))
theorem ray_ct:Continuous (G.ray f v τ):=
  f.continuous.smul (G.trajectory_ct.comp ((point_ct v).comp τ.continuous))

theorem ray_int:Integrable (G.ray f v τ):=by
  have i:Integrable f (volume : Measure Event):=f.integrable
  refine (i.norm.mul_const (cap (C:=C) (q:=q) v)).mono' (G.ray_ct f v τ).aestronglyMeasurable ?_
  filter_upwards with x
  rw [ray,norm_smul]
  exact mul_le_mul_of_nonneg_left (G.estimate _) (norm_nonneg _)

def beam:Joint G.law:=∫ x,G.ray f v τ x
theorem beam_mem:G.beam f v τ∈G.bond:=
  closed_read _ G.complete (G.ray_ct f v τ) (G.ray_int f v τ)
    (fun x=>G.bond.smul_mem (f x) (G.stamped _))

open BoundedContinuousFunction
def read (D:Law) (n:ℕ):Joint D→L[ℝ] Input:=
  (evalCLM ℝ n).comp (ContinuousLinearMap.fst ℝ _ _)
def limit (D:Law):Joint D→L[ℝ] D.H:=ContinuousLinearMap.snd ℝ _ _

theorem beam_at (n:ℕ):
    (G.beam f v τ).1 n=∫ x,f x • (G.S n).sample (point v (τ x)):=
  ((read G.law n).integral_comp_comm (G.ray_int f v τ)).symm

theorem beam_target:
    (G.beam f v τ).2=∫ x,f x • G.X (point v (τ x)):=
  ((limit G.law).integral_comp_comm (G.ray_int f v τ)).symm

end Family
end Cell
end UV.PhotonLimit
