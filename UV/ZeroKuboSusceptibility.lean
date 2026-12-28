import UV.ZeroKuboPeriod
import UV.HeatLinkMaxwellCovariance
import UV.ZeroKuboMonochromatic
import UV.ZeroKuboLaplacian
import UV.ZeroKuboSpinMass

/-! Both real-charge theorems in quadratic form. The one coefficient is fixed before R, e, the background or the probe. The ordinary determinant remains unexpanded. -/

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


open scoped Matrix.Norms.L2Operator
def Assertion (a m : ℝ) (ha : 0<a) (C : ℝ) :=
  ∀ R : ℝ, ∀ hr : 0<R, 1≤R → ∀ e : ℝ,
    (∀ f : Probe, Transverse f → Summable (fun k => ‖f k‖^2) →
      Between (C*e^2) (inverseMaxwell R f) (susceptibility hr ha m e f) ∧
      Tendsto (fun s => variance (commonGaussian 4) (exactWeight hr ha e m)
        (fun X => ∑ k∈s,⟪f k,boundary R k X⟫)) atTop (𝓝 (susceptibility hr ha m e f))) ∧
    (∀ (k : MeanZeroMode) (u : UnitVector V), ⟪phaseVector k,u.val⟫=0 →
      Between (C*e^2) (1/‖momentum R k‖^2)
        (variance (commonGaussian 4) (exactWeight hr ha e m)
          (fun X => ⟪u.val,boundary R k X⟫))) ∧
    Between (C*e^2) (R^2)
      (variance (commonGaussian 4) (exactWeight hr ha e m)
        (fun X => ⟪(osAxis 1).val,boundary R fundamental X⟫))

theorem all_positive_mass {a m : ℝ} (ha : 0<a) (hm : 0<m) :
    ∃ C : ℝ,0<C ∧ Assertion a m ha C := by
  refine ⟨coefficient a hm,coeff_pos hm,?_⟩
  intro R hr hR e
  exact ⟨fun _ ht hf =>
    ⟨uniform_form hr hR ha hm e (finite_free hr hf),
      full_readout hr hR ha e ht (finite_free hr hf)⟩,
    mode_bound hr hR ha hm e,
    first_mode hr hR ha hm e fundamental (osAxis 1) fundamental_frequency
      fundamental_transverse⟩

theorem fixed_real_charge {a m : ℝ} (ha : 0<a)
    (hm : (∫ z, ‖spinKernel a z‖) < m) :
    Integrable (fun z => ‖spinKernel a z‖) ∧
    (∫ z,‖spinKernel a z‖)=3*sqrt π/(4*a) ∧
    ∃ C : ℝ,0<C ∧ Assertion a m ha C :=
  ⟨(mass_identity ha).1,(mass_identity ha).2,
    all_positive_mass ha ((integral_nonneg fun z => norm_nonneg (spinKernel a z)).trans_lt hm)⟩

end UV.SlabPhoton.Harmonics
