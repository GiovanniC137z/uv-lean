import UV.CriticalWilsonMixedNormTail
import UV.ResumeStableRemainder

/-! The sharp integrated gradient also implies a translation bound usable in the determinant deficit argument. No pointwise supremum over positions is taken. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace RealInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.CriticalWilson.MixedNorm

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.HeatLinkMarks UV.RelativeSoft UV.BoundedHop
open UV.WilsonCharge ProbabilityTheory
open UV.HeatLinkMaxwell UV.ContinueCurvatureGaussian UV.ResumeCurvatureRawBounds
open UV.NextCurvatureLaw UV.HeatLinkGround UV.ContinueCurvatureModes UV.ResumeCurvatureRawIdentity
open UV.RelativeSoft.FlatPhoton
open scoped NNReal
local notation "V" => OSFourSpace
local notation "μ₄" => commonGaussian 4
open UV.CellSpectrum
local notation "Idx" => HalfIndex ⊕ HalfIndex
variable {D : ChordFrame} (p : Point D) (e m : ℝ) (i : Fin 4) (S : Finset Idx)

theorem step_phase (v : V) (i : Fin 4) (t : ℝ) :
    ‖phase v (-step i t)-1‖ ≤ |t| * ‖v‖ := by
  rw [phase_step]
  apply (exp_sub_one_norm_le_of_re_nonpos (by simp)).trans
  rw [norm_mul,norm_mul,norm_neg,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs t,
    Complex.norm_real]
  exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le _ _) (abs_nonneg _)

theorem translations {Y : ℝ} (h : gradientSquare D p.σ e p.F.A ≤ ENNReal.ofReal Y^2)
    (hm : 0 < m) (hy : 0 ≤ Y) : ShiftCost p e m (m⁻¹ * Y) := by
  intro i t _
  apply le_of_sq_le_sq _ (by positivity)
  apply le_of_tendsto (mass_total _)
  filter_upwards with S
  calc
    _ ≤ ∑ j∈S, (|t| * ‖momentum D j‖)^2*flow p e m j := by
      apply Finset.sum_le_sum
      intro j _
      rw [delta_mass]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (step_phase _ _ _) _)
        (mass_nn _ _)
    _ = |t|^2*(∑ j∈S, ‖momentum D j‖^2*flow p e m j) := by
      simp only [mul_pow,mul_assoc,Finset.mul_sum]
    _ ≤ _ := by
      rw [mul_pow,mul_pow]
      exact mul_le_mul_of_nonneg_left (weighted_real p e m S h) (sq_nonneg _)


end UV.CriticalWilson.MixedNorm
