import UV.ZeroKuboPeriod
import UV.HeatLinkMaxwellCovariance
import UV.ZeroKuboCylinder
import UV.ZeroKuboPrepare
import UV.ContinueCurvatureGaussian

/-! The source preparation has variance 1/2 in each coordinate. The √2 rescaling restores the ordinary Maxwell normalization exactly on the same infinite product. -/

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


open ProbabilityTheory UV.FurtherCurvatureLine UV.ContinueCurvatureGaussian
open scoped NNReal

def standardized (X : Sample) (i : ModeSlot 4) := sqrt 2 * X i

theorem source_scale :
    sourceGaussianBase.map (fun x : ℝ => sqrt 2*x) = gaussianReal 0 1 := by
  rw [sourceGaussianBase_eq_gaussianReal,gaussianReal_map_const_mul,mul_zero]
  congr 1
  ext
  norm_num

theorem normalized_law :
    MeasurePreserving standardized (commonGaussian 4) (white (ModeSlot 4)) := by
  refine ⟨measurable_pi_lambda _ (fun i => measurable_const.mul (measurable_pi_apply i)),?_⟩
  haveI : IsProbabilityMeasure sourceGaussianBase := by
    rw [sourceGaussianBase_eq_gaussianReal]
    infer_instance
  apply Eq.trans (Measure.infinitePi_map_pi
    (μ:=fun _ : ModeSlot 4 => sourceGaussianBase)
    (f:=fun _ x => sqrt 2*x) (fun _ => by fun_prop))
  unfold white
  congr 1
  exact funext (fun _ => source_scale)

def embed (s : Finset MeanZeroMode) (i : Slots s) : ModeSlot 4 := (i.1.1,i.2)
theorem embed_inj (s : Finset MeanZeroMode) : Function.Injective (embed s) := by
  intro i j h
  exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (congrArg (fun z : ModeSlot 4 => z.2) h)

def cut (s : Finset MeanZeroMode) (X : Sample) := fun i => standardized X (embed s i)
theorem cut_law (s : Finset MeanZeroMode) :
    MeasurePreserving (cut s) (commonGaussian 4) (iid (Slots s)) :=
  (coordinates (embed s) (embed_inj s)).comp normalized_law

end UV.SlabPhoton.Harmonics
