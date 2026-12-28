import UV.ZeroKuboComparison
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.ProductMeasure

/-! The free law in the whitened coordinates, including its exact normalizing constant in every dimension. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton

set_option maxHeartbeats 1500000

open ProbabilityTheory Real
open scoped ENNReal

variable {n : ℕ}
def normal (n : ℕ) : Measure (Cube n) := Measure.pi (fun _ : Fin n => gaussianReal 0 1)
instance (n : ℕ) : IsProbabilityMeasure (normal n) := by unfold normal; infer_instance

def amplitude (n : ℕ) := (Real.sqrt (2*Real.pi))⁻¹ ^ n

theorem amplitude_pos (n : ℕ) : 0 < amplitude n := by unfold amplitude; positivity

theorem free_density (n : ℕ) :
    normal n = volume.withDensity
      (fun x => ENNReal.ofReal (amplitude n * Real.exp (-(quad x)/2))) := by
  let f := gaussianPDFReal 0 1
  have h0 : ∀ x, 0 ≤ f x := gaussianPDFReal_nonneg _ _
  have he (x : Cube n) : amplitude n * Real.exp (-(quad x)/2)=∏ i,f (x i) := by
    simp only [f,gaussianPDFReal,NNReal.coe_one,sub_zero,mul_one,Finset.prod_mul_distrib,
      Finset.prod_const,Finset.card_univ,Fintype.card_fin,←Real.exp_sum,quad,
      ←Finset.sum_div,Finset.sum_neg_distrib,amplitude]
  apply Measure.pi_eq
  intro s hs
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs)]
  simp_rw [he]
  change (∫⁻ x, ENNReal.ofReal (∏ i,f (x i)) ∂
    (Measure.pi (fun _ : Fin n => (volume : Measure ℝ))).restrict (univ.pi s)) = _
  rw [Measure.restrict_pi_pi]
  have hi : ∀ i, Integrable f (volume.restrict (s i)) := fun i =>
    (integrable_gaussianPDFReal _ _).restrict
  rw [←ofReal_integral_eq_lintegral_ofReal (Integrable.fintype_prod (f:=fun _ => f) hi)
    (ae_of_all _ (fun _ => Finset.prod_nonneg fun i _ => h0 _)),
    integral_fintype_prod_eq_prod (fun _ => f),
    ENNReal.ofReal_prod_of_nonneg (fun i _ => integral_nonneg (fun x => h0 x))]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  rw [gaussianReal_of_var_ne_zero _ one_ne_zero,withDensity_apply _ (hs i)]
  exact ofReal_integral_eq_lintegral_ofReal (hi i) (ae_of_all _ h0)

theorem normal_integral (g : Cube n → ℝ) :
    (∫ x,g x ∂normal n)=amplitude n * ∫ x,g x*Real.exp (-(quad x)/2) := by
  have hc : Continuous (fun x : Cube n => amplitude n * Real.exp (-(quad x)/2)) :=
    continuous_const.mul (((quad_cont n).neg.div_const _).rexp)
  rw [free_density,integral_withDensity_eq_integral_toReal_smul hc.measurable.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),←integral_const_mul]
  apply integral_congr_ae
  refine ae_of_all _ (fun x => ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (mul_nonneg (amplitude_pos n).le (Real.exp_pos _).le),smul_eq_mul]
  ring

end UV.SlabPhoton
