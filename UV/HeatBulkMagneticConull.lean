import UV.HeatBulkMagneticSquare
import UV.HeatBulkMagneticLocalization

/-! A full-measure statement at positive squared frequency transfers to signed frequencies. Take images only on the open positive axis where both square-root branches are differentiable. -/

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
namespace Magnetic
open scoped FourierTransform
set_option synthInstance.maxHeartbeats 160000
variable (q:ℝ) (k:S) (p:V)
variable {M:Model} {K:V→V→V→ℝ} (H:M.Spectrum K)
variable (u:Window ℝ) (g:Window S)

theorem conull_squares {P:ℝ→Prop} (h:∀ᵐ x:ℝ ∂volume,0<x→P x):
    ∀ᵐ q:ℝ ∂volume,P (q^2):=by
  let E: Set ℝ:={x|0<x ∧ ¬P x}
  have v:volume E=0:=by
    refine measure_mono_null (fun x (a:x∈E)=>?_) (ae_iff.mp h)
    exact fun t=>a.2 (t a.1)
  have d:DifferentiableOn ℝ Real.sqrt E:=by
    intro x l
    exact ((differentiableAt_fun_id (𝕜:=ℝ) (x:=x)).sqrt l.1.ne').differentiableWithinAt
  have t:=addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume d v
  have s:=addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume d.neg v
  filter_upwards [(Set.countable_singleton (0:ℝ)).ae_notMem volume,
    measure_eq_zero_iff_ae_notMem.mp t,measure_eq_zero_iff_ae_notMem.mp s] with q p a b
  change q≠0 at p
  by_contra z
  have y:q^2∈E:=⟨sq_pos_of_ne_zero p,z⟩
  rcases le_total 0 q with e|e
  · exact a ⟨q^2,y,by rw [sqrt_sq e]⟩
  exact b ⟨q^2,y,by simp [sqrt_sq_eq_abs,abs_of_nonpos e]⟩

end Magnetic
end Volume
end UV.HeatBulk
