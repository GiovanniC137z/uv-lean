import UV.ChargedMassNorm
import UV.ChargedDepthPowers

/-! A complex weighted heat operator exists for every p and positive time.
The mass, rather than the diagonal trace, gives the sharp norm bound. -/

noncomputable section
open Real Filter MeasureTheory Set
open UV.CollarEigenmode UV.ChargedBridge UV.ExpandedRadialOperator UV.ExpandedPositiveHeatGreen
open UV.ContinueCollarHSIdentity (radialMeasure)
open scoped RealInnerProductSpace Topology ENNReal
namespace UV.ChargedSurvival

private instance : IsFiniteMeasure radialMeasure := ⟨by simp [radialMeasure,volume_Ioc]⟩

def weight (p r : ℝ) : ℂ := (r^(-p) : ℝ)

theorem weight_measurable (p : ℝ) : Measurable (weight p) :=
  Complex.continuous_ofReal.measurable.comp (measurable_id.pow_const (-p))

theorem weight_norm (p : ℝ) {r : ℝ} (hr : 0<r) : ‖weight p r‖ = r^(-p) :=
  (Complex.norm_real _).trans (Real.norm_of_nonneg (rpow_nonneg hr.le _))

variable {J : AngularCharge} (b : ChargedBasis J) {p t : ℝ}

theorem short_integrable (hp : 0<p) (ht : 0<t) :
    Integrable (fun x => ‖weight p x‖^2 * spectralHeatDiagonal (angularScale J)
      b.basis (fun i => (b.energy i)⁻¹) (2*t) x) radialMeasure := by
  have h2 : 0<2*t := by positivity
  have hc := actual_heat_diagonal_continuous (angularScale_pos J) b.basis
    (fun i => (b.energy i)⁻¹) b.eigen h2
  apply Integrable.of_bound (((weight_measurable p).norm.pow_const 2).mul
    hc.measurable).aestronglyMeasurable (4/√t * (cost p*scales p J t)^2)
  filter_upwards [ae_restrict_mem (s:=Ioc (0:ℝ) 1) measurableSet_Ioc] with x hx
  rw [weight_norm p hx.1,←charged_heatKernel_diagonal (angularScale_pos J) b.basis
    _ b.eigen h2]
  change ‖(x^(-p))^2 * (data b).heatKernel (2*t) x x‖ ≤ _
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _)
    ((data b).heatKernel_nonnegative h2 x hx x hx)),two_mul]
  apply (mul_le_mul_of_nonneg_left (diagonal_survival b ht hx) (sq_nonneg _)).trans
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (scales_bound hp ht hx b) (by positivity)

def Acts (p t : ℝ) (A : ComplexRadialL2 →L[ℂ] ComplexRadialL2) : Prop :=
  ∀ h, ∀ᵐ x ∂radialMeasure, A h x = weight p x * flow b t h x

theorem short_exists (hp : 0<p) (ht : 0<t) :
    ∃ A, Acts b p t A ∧ Summable (fun i => ‖A (complexRadialBasis b.basis i)‖^2) := by
  obtain ⟨A,ha,hs,_⟩ := exists_weighted_complexRadialHeat (angularScale_pos J) b.basis
    (fun i => (b.energy i)⁻¹) b.eigen ht (weight p) (weight_measurable p).aestronglyMeasurable
    (short_integrable b hp ht)
  exact ⟨A,ha,hs⟩

theorem short_bound (hp : 0<p) (ht : 0<t) {A : ComplexRadialL2 →L[ℂ] ComplexRadialL2}
    (h : Acts b p t A) : ‖A‖ ≤ cost p * scales p J t := by
  apply flow_bound b ht (mul_pos (cost_pos hp) (scales_pos p J ht)).le (weight p) A h
  intro x hx
  rw [weight_norm _ hx.1]
  exact scales_bound hp ht hx b

end UV.ChargedSurvival
