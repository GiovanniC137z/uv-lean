import UV.HeatLinkChiralKernel
import UV.ContinueWilsonGaugeLink
import UV.CompletionDiracArrowCurvature
import UV.ExpandedFredholmAnalyticDiracCompletion

/-! The selected real four-arrow contraction, and the local and straight
segment coefficients after the constant chirality row substitution.
All coordinates belong to the same locked Euclidean sector. -/
noncomputable section
open MeasureTheory Real UV.SectorPlane UV.ExpandedFredholm Matrix
open scoped RealInnerProductSpace Matrix.Norms.L2Operator

namespace UV.DiracArrow
theorem real_arrow_product {O ι : Type*} [Fintype ι] (U V : Matrix ι ι ℂ)
    (ζ ξ : ι → OwnerVector O) :
    ownerRealPart O (curvatureDensity U V ζ ξ) =
      ownerRealPart O (∑ i, ∑ j, (V * U) i j •
        (ExteriorAlgebra.ι ℂ (ζ i) * ExteriorAlgebra.ι ℂ (ξ j))) :=
  congrArg (ownerRealPart O) (curvature_density_eq_bilinear U V ζ ξ)
end UV.DiracArrow

namespace UV.HeatLinkMarks

def chargeForm (e : ℝ) (A : OSFourSpace → OSFourSpace) : WilsonConnection :=
  fun x => e • innerSL ℝ (A x)

theorem link_straight (e : ℝ) (A : OSFourSpace → OSFourSpace) (x z : OSFourSpace) :
    wilsonLinkPhase (chargeForm e A) x z = chordPhase e A x z := by
  unfold wilsonLinkPhase wilsonLineIntegral chargeForm chordPhase
  simp only [ContinuousLinearMap.smul_apply,innerSL_apply,smul_eq_mul,
    real_inner_comm (A _),intervalIntegral.integral_const_mul,mul_comm Complex.I]

theorem heat_link_formula {a : ℝ} (ha : 0<a) (e : ℝ) (A : OSFourSpace → OSFourSpace)
    (x z : OSFourSpace) :
    wilsonLinkPhase (chargeForm e A) x z =
      Complex.exp (Complex.I * (e:ℂ) * ((∫ t in (0:ℝ)..1, ⟪z,A (x+t • z)⟫ : ℝ):ℂ)) ∧
    spinKernel a z = ∑ j : Fin 4, ((-fderiv ℝ (density a) z (osAxis j).val:ℝ):ℂ) • euclideanGamma j ∧
    spinKernel a z = (density a z/(2*a^2):ℝ) • diracSlash z := by
  refine ⟨?_,spinKernel_gradient ha z,rfl⟩
  rw [link_straight,chordPhase,Complex.ofReal_mul,mul_comm _ Complex.I,mul_assoc]

def segmentV (a : ℝ) (z : OSFourSpace) : DiracMatrix :=
  diracGamma5 * ((2*a^2:ℝ)⁻¹ • diracSlash z)

def segmentU (e : ℝ) (A : OSFourSpace → OSFourSpace) (x z : OSFourSpace) : DiracMatrix :=
  wilsonLinkPhase (chargeForm e A) x z • (1 : DiracMatrix)

theorem segment_row (a e : ℝ) (A : OSFourSpace → OSFourSpace) (x z : OSFourSpace) :
    density a z • (diracGamma5 * (segmentV a z * segmentU e A x z)) =
      chordPhase e A x z • spinKernel a z := by
  rw [segmentV,segmentU,link_straight,←mul_assoc,←mul_assoc,dirac_gamma5_square,one_mul,
    Matrix.mul_smul,Matrix.mul_one,smul_comm (density a z),smul_smul,←div_eq_mul_inv]
  rfl

theorem segment_chiral (a e : ℝ) (A : OSFourSpace → OSFourSpace) (x z : OSFourSpace) :
    diracGamma5 * (chordPhase e A x z • spinKernel a z) * diracGamma5 =
      -(chordPhase e A x z • spinKernel a z) := by
  rw [spinKernel,Matrix.mul_smul,Matrix.mul_smul,Matrix.smul_mul,Matrix.smul_mul,
    dirac_gamma5_slash_conjugacy,smul_neg,smul_neg]

def action (m a : ℝ) (B : WilsonConnection) (ψ : OSFourSpace → WilsonSpinor)
    (x : OSFourSpace) (i : Fin 4) :=
  (m:ℂ)*ψ x i + ∫ z, wilsonLinkPhase B x z * (spinKernel a z *ᵥ ψ (x+z)) i

theorem induced_action (m a e : ℝ) (A : OSFourSpace → OSFourSpace) (ψ : OSFourSpace → WilsonSpinor)
    (x : OSFourSpace) (i : Fin 4) :
    ((diracGamma5 * (((m:ℂ) • diracGamma5) * 1)) *ᵥ ψ x) i +
      (∫ z, ((density a z • (diracGamma5 * (segmentV a z * segmentU e A x z))) *ᵥ ψ (x+z)) i) =
      action m a (chargeForm e A) ψ x i := by
  simp only [segment_row,Matrix.mul_one,Matrix.mul_smul,dirac_gamma5_square,Matrix.smul_mulVec,
    Matrix.one_mulVec,Pi.smul_apply,smul_eq_mul,action,link_straight]

theorem action_covariant (m a : ℝ) {B : WilsonConnection} (hB : Continuous B)
    {α : OSFourSpace → ℝ} (hα : ContDiff ℝ 1 α)
    (ψ : OSFourSpace → WilsonSpinor) (x : OSFourSpace) (i : Fin 4) :
    action m a (fun y => B y + fderiv ℝ α y) ψ x i =
      (wilsonGaugePhase α x)⁻¹ * action m a B (fun y => wilsonGaugePhase α y • ψ y) x i := by
  have hn : wilsonGaugePhase α x ≠ 0 := Complex.exp_ne_zero _
  unfold action
  rw [mul_add,←integral_const_mul]
  congr 1
  · simp only [Pi.smul_apply,smul_eq_mul]
    field_simp
  · congr 1
    funext z
    simp only [wilson_link_gauge_covariant hB hα,Matrix.mulVec_smul,Pi.smul_apply,smul_eq_mul]
    ring

private theorem continuous_entry (a : ℝ) (i j : Fin 4) :
    Continuous (fun z => spinKernel a z i j) := by
  simp only [spinKernel,Matrix.smul_apply,density,wilsonHeatWindow,diracSlash,Matrix.sum_apply]
  apply Continuous.smul (by fun_prop)
  exact continuous_finset_sum _ fun k _ =>
    (Complex.continuous_ofReal.comp (EuclideanSpace.proj k).continuous).smul continuous_const

private theorem single_integrable {a : ℝ} (ha : 0<a) (e : ℝ) {A : OSFourSpace → OSFourSpace}
    (hA : Continuous A) {ψ : OSFourSpace → WilsonSpinor} (hψ : Continuous ψ)
    {M : ℝ} (hM : ∀ y j, ‖ψ y j‖ ≤ M) (x : OSFourSpace) (i j : Fin 4) :
    Integrable (fun z => chordPhase e A x z * (spinKernel a z i j * ψ (x+z) j)) := by
  have hk : Integrable (liftSize a) := by
    simpa only [pow_one,liftSize] using (density_moment ha 1).div_const (a^2)
  have hc : Continuous (fun z : OSFourSpace => chordPhase e A x z) := by
    have H := (chord_continuous e hA).comp (show Continuous (fun z : OSFourSpace => (x,z)) by fun_prop)
    simpa only [Function.comp_def] using H
  apply (hk.mul_const M).mono'
  · have hu := continuous_entry a i j
    have hp : Continuous (fun z : OSFourSpace => ψ (x+z) j) := by fun_prop
    exact (hc.mul (hu.mul hp)).aestronglyMeasurable
  · filter_upwards with z
    rw [←mul_assoc,norm_mul]
    exact mul_le_mul (lift_entry_le ha e A x z i j) (hM (x+z) j) (norm_nonneg _) ((norm_nonneg _).trans (lift_entry_le ha e A x z i j))

theorem hop_integrable {a : ℝ} (ha : 0<a) (e : ℝ) {A : OSFourSpace → OSFourSpace}
    (hA : Continuous A) {ψ : OSFourSpace → WilsonSpinor} (hψ : Continuous ψ)
    {M : ℝ} (hM : ∀ y j, ‖ψ y j‖ ≤ M) (x : OSFourSpace) (i : Fin 4) :
    Integrable (fun z => wilsonLinkPhase (chargeForm e A) x z * (spinKernel a z *ᵥ ψ (x+z)) i) := by
  simp only [link_straight,Matrix.mulVec,dotProduct,Finset.mul_sum]
  exact integrable_finset_sum _ fun j _ => single_integrable ha e hA hψ hM x i j
end UV.HeatLinkMarks
