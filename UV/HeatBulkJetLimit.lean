import UV.HeatBulkJets

/-! On compact sets, convergence of each weighted jet is uniform. One higher weight handles the complementary region for the same derivative order. -/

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
open Fourier Testing
open scoped BoundedContinuousFunction
namespace Agreement
variable {D P:Law} {Y:State D Tests} {Z:State P Tests}
set_option synthInstance.maxHeartbeats 150000

variable {u:ℕ→Scalar} {f:Scalar}
theorem recover (h:Tendsto (fun i=>note (u i)) atTop (𝓝 (note f))):
    Tendsto u atTop (𝓝 f):=by
  apply ((schwartz_withSeminorms ℝ V ℝ).tendsto_nhds u f).mpr
  rintro ⟨k,n⟩ ε he
  let s:=SchwartzMap.seminorm ℝ (k+1) n (E:=V) (F:=ℝ)
  let R:=(s f+1+s f)/(ε/2)
  have a:=tendsto_pi_nhds.mp (tendsto_pi_nhds.mp h k) n
  have b:Tendsto (fun i=>s (u i)) atTop (𝓝 (s f)):=(continuous_snd.tendsto _).comp a
  have d:Tendsto (fun i=>jet k n (u i)) atTop (𝓝 (jet k n f)):=(continuous_fst.tendsto _).comp a
  have j:=ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp d _
    (isCompact_closedBall (0:V) R)
  have e:0<ε/2:=by linarith
  filter_upwards [b.eventually (gt_mem_nhds (lt_add_one (s f))),
    Metric.tendstoUniformlyOn_iff.mp j (ε/2) e] with i h₁ h₂
  refine lt_of_le_of_lt (SchwartzMap.seminorm_le_bound ℝ k n (u i-f) e.le ?_) (by linarith)
  intro x
  by_cases r:‖x‖≤R
  · rw [←jet_distance]
    exact (h₂ x (by simpa [Metric.mem_closedBall] using r)).le
  have t:= (SchwartzMap.le_seminorm ℝ (k+1) n (u i-f) x).trans (map_sub_le_add s (u i) f)
  have l:0<‖x‖:=lt_trans (div_pos (by have:=show 0≤s f from apply_nonneg s f;linarith) e) (lt_of_not_ge r)
  apply le_of_mul_le_mul_left _ l
  rw [pow_succ] at t
  rw [mul_left_comm,←mul_assoc]
  have w:=(div_lt_iff₀ e).mp (lt_of_not_ge r)
  linarith only [w,t,h₁]

end Agreement
end Volume
end UV.HeatBulk
