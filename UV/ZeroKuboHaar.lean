import UV.ZeroKuboPeriod
import UV.HeatLinkMaxwellCovariance
import UV.ZeroKuboChart

/-! Averaging continuous observables on the physical cell equals Haar integration times the full physical volume. Character orthogonality therefore has exactly the needed normalization. -/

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


local instance : Fact (0<(2:ℝ)*π) := ⟨by positivity⟩
variable {R : ℝ} (hr : 0<R)

theorem cell_haar (f : ContinuousField) :
    (∫ x, f (chart R x) ∂cellVolume (frame hr)) =
      vol hr * ∫ X,f X ∂normalizedTorusVolume := by
  let μ := cellVolume (frame hr)
  let ν := normalizedTorusVolume
  haveI : ν.IsAddLeftInvariant := by unfold ν normalizedTorusVolume;infer_instance
  have hp (X : Torus) : (∫ x,f (chart R x+X) ∂μ)=∫ x,f (chart R x) ∂μ := by
    obtain ⟨y,rfl⟩ := chart_onto hr X
    simp_rw [←chart_add]
    exact invariant (b:=frame hr) (fun x => f (chart R x)) (f.continuous.comp (chart_cont _))
      (fun w x => by simp only [chart_period hr]) y
  have hi : Integrable (Function.uncurry (fun x X => f (chart R x+X))) (μ.prod ν) := by
    have hc : Continuous (fun p : V × Torus => f (chart R p.1+p.2)) :=
      f.continuous.comp (((chart_cont _).comp continuous_fst).add continuous_snd)
    exact bounded_int _ hc.aestronglyMeasurable (B:=‖f‖) fun _ =>
      (Real.norm_eq_abs _).symm.le.trans (f.norm_coe_le_norm _)
  have h := integral_integral_swap hi
  simp_rw [hp] at h
  have ha (x : V) : (∫ X,f (chart R x+X) ∂ν) = ∫ X,f X ∂ν :=
    integral_add_left_eq_self (μ:=ν) f _
  simp_rw [ha] at h
  rw [integral_const,integral_const,show ν.real univ=1 by simp [measureReal_def],one_smul,smul_eq_mul] at h
  exact h.symm

def shape (R : ℝ) (k : MeanZeroMode) (x : V) := realTorusMode k (chart R x)
theorem shape_cont (R : ℝ) (k : MeanZeroMode) : Continuous (shape R k) :=
  (realTorusMode k).continuous.comp (chart_cont R)
theorem shape_bound (R : ℝ) (k : MeanZeroMode) (x : V) : |shape R k x|≤‖realTorusMode k‖ :=
  (Real.norm_eq_abs _).symm.le.trans ((realTorusMode k).norm_coe_le_norm _)
theorem shape_period (k : MeanZeroMode) (w : Net (frame hr)) (x : V) :
    shape R k ((w:V)+x)=shape R k x := by rw [shape,chart_period hr];rfl

theorem shape_sq (k l : MeanZeroMode) :
    (∫ x,shape R k x * shape R l x ∂cellVolume (frame hr)) =
      vol hr*(if k=l then 1 else 0) := by
  rw [←real_mode_integral_orthonormal]
  exact cell_haar hr (realTorusMode k * realTorusMode l)

end UV.SlabPhoton.Harmonics
