import UV.CriticalWilsonMixedNormIntegrate
import UV.CriticalWilsonMixedNormGradient

/-! Pass from the actual derivative of the periodic kernel to finite weighted sums of its physical Fourier columns. The four coordinate costs are summed, retaining constant one. -/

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

theorem quotient_square (t : ℝ) :
    ENNReal.ofReal (|t|⁻¹^2 * ‖deltaTable p e (step i t) m‖^2) =
      ENNReal.ofReal (‖(m:ℂ)⁻¹‖^2) *
      ∫⁻ a, ‖quotient p e i t a‖ₑ^2 ∂(spinVolume D.basis).prod (spinVolume D.basis) := by
  rw [deltaTable,norm_smul,mul_pow,mul_left_comm,ENNReal.ofReal_mul (sq_nonneg _),
    ENNReal.ofReal_mul (sq_nonneg _),table_sq,columns_cost,
    ←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  congr 1
  apply lintegral_congr
  intro x
  simp only [quotient,←ofReal_norm_eq_enorm,norm_smul,norm_inv,Real.norm_eq_abs,mul_pow,
    ENNReal.ofReal_mul (inv_nonneg.mpr (abs_nonneg _)),ENNReal.ofReal_pow (inv_nonneg.mpr (abs_nonneg _))]

theorem one_axis :
    ENNReal.ofReal (∑ j∈S, ‖momentum D j i‖^2*flow p e m j) ≤
      ENNReal.ofReal (‖(m:ℂ)⁻¹‖^2) * axisSquare D p.σ e p.F.A i := by
  have lim := tendsto_finset_sum S (fun j _ =>
    ((step_limit i (momentum D j)).comp (tick_limit p.hs)).mul_const (flow p e m j))
  apply le_of_tendsto_of_tendsto' (ENNReal.tendsto_ofReal lim)
    (ENNReal.Tendsto.const_mul (axis_limit p e i) (Or.inr ENNReal.ofReal_ne_top))
  intro n
  rw [←quotient_square]
  apply ENNReal.ofReal_le_ofReal
  have g := mul_le_mul_of_nonneg_left (low_cap (deltaTable p e (step i (tick p.σ n)) m) S)
    (sq_nonneg |tick p.σ n|⁻¹)
  rw [low,Finset.mul_sum] at g
  simp_rw [delta_mass,←mul_assoc,←mul_pow] at g
  rw [← mul_pow]
  exact g

theorem weighted_columns :
    ENNReal.ofReal (∑ j∈S, ‖momentum D j‖^2*flow p e m j) ≤
      ENNReal.ofReal (‖(m:ℂ)⁻¹‖^2) * gradientSquare D p.σ e p.F.A := by
  have g := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => one_axis p e m i S)
  have z (i : Fin 4) : 0 ≤ ∑ j∈S, ‖momentum D j i‖^2*flow p e m j :=
    Finset.sum_nonneg fun j _ => mul_nonneg (sq_nonneg _) (mass_nn _ _)
  rw [←ENNReal.ofReal_sum_of_nonneg (fun i _ => z i),Finset.sum_comm,←Finset.mul_sum] at g
  simp only [EuclideanSpace.norm_sq_eq,Finset.sum_mul]
  exact g


end UV.CriticalWilson.MixedNorm
