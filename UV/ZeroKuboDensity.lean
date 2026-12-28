import UV.ZeroKuboPeriod
import UV.HeatLinkMaxwellCovariance
import UV.ZeroKuboFiniteProof
import UV.ZeroKuboClosure

/-! At fixed R the full weight is measurable, positive and uniformly dominated. The denominator of the exact variance is at least one. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Harmonics

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.HeatLinkMarks UV.HeatLinkMaxwell UV.ResumeCurvatureSmooth
open UV.NextCurvatureLaw UV.ExtendCurvaturePotential UV.ContinueCurvatureModes
open UV.RevisionCurvatureDeterminant (latticeFrequency)
open UV.FurtherCurvatureShell
open Real UV.SlabPhoton.Periodic
open scoped RealInnerProductSpace ContDiff


variable {R a : ℝ} (hr : 0<R) (hR : 1≤R) (ha : 0<a) (e m : ℝ)

theorem projected_dom (s : Finset MeanZeroMode) :
    ∀ᵐ X ∂commonGaussian 4,‖projectedWeight hr ha e m s X‖ ≤ maxWeight ha m (frame hr) :=
  ae_of_all _ (fun X => (Real.norm_of_nonneg
    (weight_pos ha e m (truncated hr a s X)).le).le.trans
      (weight_interval ha e m (truncated hr a s X)).2)

theorem exact_dom : ∀ᵐ X ∂commonGaussian 4, ‖exactWeight hr ha e m X‖≤maxWeight ha m (frame hr) :=
  ae_of_all _ (fun X => (Real.norm_of_nonneg
    (weight_pos ha e m (realField hr ha X)).le).le.trans
      (weight_interval ha e m (realField hr ha X)).2)

include hR
theorem projected_meas (s : Finset MeanZeroMode) :
    AEStronglyMeasurable (projectedWeight hr ha e m s) (commonGaussian 4) := by
  have he : projectedWeight hr ha e m s =
      fun X => Real.exp (logProjected hr ha e m (fun k : s => k.val) (cut s X)) := by
    funext X
    simp only [logProjected,logAt,Real.exp_log (weight_pos ..),projectedWeight,truncated]
  rw [he]
  exact ((projected_cont hr hR ha e (fun k : s => k.val) m).rexp.measurable.comp
    (cut_law s).measurable).aestronglyMeasurable

theorem actual_meas : AEStronglyMeasurable (exactWeight hr ha e m) (commonGaussian 4) :=
  aestronglyMeasurable_of_tendsto_ae atTop (projected_meas hr hR ha e m)
    (projected_limit hr ha hR e m)

theorem normalization :
    1≤∫ X,exactWeight hr ha e m X ∂commonGaussian 4 := by
  have hi : Integrable (exactWeight hr ha e m) (commonGaussian 4) :=
    (integrable_const _).mono' (actual_meas hr hR ha e m) (exact_dom hr ha e m)
  have h := integral_mono (integrable_const (1:ℝ)) hi
    (fun X => (weight_interval ha e m (realField hr ha X)).1)
  simpa using h

end UV.SlabPhoton.Harmonics
