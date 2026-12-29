import UV.HeatBulkPriceLimit
import UV.HeatBulkIntegrated

/-! Weak limits of the tested laws and strong almost-everywhere limits of the averaged matrix entries yield the same covariance on every pair of Schwartz tests. -/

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
open Fourier Testing
set_option synthInstance.maxHeartbeats 150000
open ConvexLimit
namespace Density
variable {G} (W:G.Density) {p:V} (v w:V)
variable (F H:Tests)

def step (n:ℕ) (p:V):=(W.mix n).avg (fun i=>M.profile (t i) F H p)

theorem step_int (n:ℕ):Integrable (W.step F H n):=by
  unfold step
  simp only [Blend.scalar]
  exact integrable_finset_sum _ fun _ _=>(M.profile_int _ F H).const_mul _

theorem step_value (n:ℕ):
    (∫ p,W.step F H n p)=(W.mix n).avg (fun i=>⟪M.realField (t i) F,M.realField (t i) H⟫):=by
  simp only [step,Blend.scalar,integral_finset_sum _ fun _ _=>
    (M.profile_int _ F H).const_mul _,integral_const_mul,M.box_pair]

theorem step_limit (h:W.Good p):
    Tendsto (fun n=>W.step F H n p) atTop (𝓝 (combine F H p (W.D p))):=by
  simp only [step,profile_at]
  exact W.combine_limit F H h

theorem step_le (n:ℕ) (z:p≠0):‖W.step F H n p‖≤M.bill F H p:=
  (W.mix n).within fun _ _=>M.profile_le _ F H z

theorem exact_covariance:
    ⟪G.field F,G.field H⟫=∫ p,combine F H p (W.D p):=by
  have t₁:Tendsto (fun n=>∫ p,W.step F H n p) atTop (𝓝 (∫ p,combine F H p (W.D p))):=
    tendsto_integral_of_dominated_convergence (M.bill F H)
      (fun n=>(W.step_int F H n).aestronglyMeasurable) (M.bill_int F H)
      (fun n=>Lattice.no_zero.mono fun _=>W.step_le F H n)
      (W.good.mono fun _=>W.step_limit F H)
  simp only [step_value] at t₁
  exact tendsto_nhds_unique (avg_limit W.late W.mix (G.covariance F H)) t₁

end Density

end Model.Run
end Volume
end UV.HeatBulk
