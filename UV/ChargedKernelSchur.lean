import UV.ChargedComplexKernel

/-! Weighted Schur estimate on the whole complex radial Hilbert space.
No control on the input's radial profile is needed. -/

noncomputable section
open Real Filter MeasureTheory Set
open UV.CollarEigenmode UV.ChargedBridge UV.ExpandedRadialOperator UV.ExpandedPositiveHeatGreen
open UV.ContinueCollarHSIdentity (radialMeasure)
open scoped RealInnerProductSpace Topology ENNReal
namespace UV.ChargedSurvival

open UV.SectorPlane.SlabKernel
open private UV.SectorPlane.SlabKernel.row_cauchy from UV.ContinueTwoBandFourierSchurTest

private instance : IsFiniteMeasure radialMeasure := ⟨by simp [radialMeasure,volume_Ioc]⟩

theorem mass_schur (K : Bounded ℝ) (W : ℝ → ℂ)
    (A : ComplexRadialL2 →L[ℂ] ComplexRadialL2)
    (rep : ∀ f, ∀ᵐ x ∂radialMeasure, A f x = W x * ∫ y, K.val x y * f y ∂radialMeasure)
    {B : ℝ} (hB : 0≤B)
    (hrow : ∀ x∈Ioc (0:ℝ) 1, ‖W x‖^2*(∫ y, ‖K.val x y‖ ∂radialMeasure) ≤ B^2)
    (hcol : ∀ y∈Ioc (0:ℝ) 1, (∫ x, ‖K.val x y‖ ∂radialMeasure) ≤ 1) :
    ‖A‖ ≤ B := by
  apply A.opNorm_le_bound hB
  intro f
  let J := fun x y => ‖K.val x y‖*‖f y‖^2
  have hj : Integrable (Function.uncurry J) (radialMeasure.prod radialMeasure) := by
    apply (((Lp.memLp f).integrable_norm_pow (p:=2) (by norm_num)).comp_snd radialMeasure).bdd_mul'
      K.measurable.norm.aestronglyMeasurable
    exact ae_of_all _ fun p => by simpa using K.bounded p.1 p.2
  have hj' : Integrable (fun x => ∫ y, J x y ∂radialMeasure) radialMeasure := hj.integral_prod_left
  have point : ∀ᵐ x ∂radialMeasure, ‖A f x‖^2 ≤ B^2*(∫ y, J x y ∂radialMeasure) := by
    filter_upwards [rep f,ae_restrict_mem (s:=Ioc (0:ℝ) 1) measurableSet_Ioc] with x hx hr
    rw [hx,norm_mul,mul_pow]
    refine (mul_le_mul_of_nonneg_left (UV.SectorPlane.SlabKernel.row_cauchy
      radialMeasure K x f) (sq_nonneg _)).trans ?_
    rw [←mul_assoc]
    exact mul_le_mul_of_nonneg_right (hrow x hr)
      (integral_nonneg fun y => mul_nonneg (norm_nonneg _) (sq_nonneg _))
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hB (norm_nonneg _))).mp
  rw [mul_pow,UV.ContinueCollarHSIdentity.radial_l2_norm_sq_integral,
    UV.ContinueCollarHSIdentity.radial_l2_norm_sq_integral]
  apply (integral_mono_ae ((Lp.memLp _).integrable_norm_pow (p:=2) (by norm_num))
    (hj'.const_mul _) point).trans
  rw [integral_const_mul,integral_integral_swap (f:=J) hj]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  apply integral_mono_ae hj.swap.integral_prod_left
    ((Lp.memLp f).integrable_norm_pow (p:=2) (by norm_num))
  filter_upwards [ae_restrict_mem (s:=Ioc (0:ℝ) 1) measurableSet_Ioc] with y hy
  dsimp [J]
  rw [integral_mul_const]
  exact mul_le_of_le_one_left (sq_nonneg _) (hcol y hy)

end UV.ChargedSurvival
