import UV.ContinueOrderedCurrentGaussian
import UV.ContinueOrderedCurrentCoulombEnergy

/-! Normalization and charge expansion of the Gaussian path Wilson factor.
The combined characteristic function displays the relative sign, self terms,
factor 1/2 per pair and the 1/k! Taylor coefficient. -/

noncomputable section

open MeasureTheory Matrix Finset

namespace UV.SectorPlane.OrderedTwoBandPath

def maxwellVariance {ι : Type} [Fintype ι] (P : ι → OrderedTwoBandPath) (c : ι → ℝ) (a : ℝ) : ℝ :=
  ∑ i, ∑ j, c i*c j*(transverseCovariance a (P i) (P j)+coulombCovariance a (P i) (P j))

theorem charged_gaussian_characteristic {ι : Type} [Fintype ι] [DecidableEq ι]
    {a : ℝ} (ha : 0 < a) (μ : Measure (OrderedTwoBandPath → ℝ))
    (hμ : IsProjectiveLimit (α := fun _ => ℝ) μ (maxwellKernel ha).family)
    (P : ι → OrderedTwoBandPath) (c : ι → ℝ) (q : ℝ) :
    (∫ X, Complex.exp (-Complex.I*(q:ℂ)*(∑ i, (c i:ℂ)*(X (P i):ℂ))) ∂μ) =
      Complex.exp (-((q^2*maxwellVariance P c a:ℝ):ℂ)/2) := by
  let t : ι → ℝ := fun i => -q*c i
  let D : Matrix ι ι ℝ := fun i j => (maxwellKernel ha).entry (P i) (P j)
  have hform : t ⬝ᵥ (D *ᵥ t) = q^2*maxwellVariance P c a := by
    simp only [dotProduct,mulVec,t,D,maxwellKernel,maxwellVariance,Finset.mul_sum]
    apply sum_congr rfl
    intro i _
    exact sum_congr rfl fun j _ => by ring
  have hc : MarkedPhoton.photonCharacteristic ((maxwellKernel ha).law P) t =
      Complex.exp (-((q^2*maxwellVariance P c a:ℝ):ℂ)/2) :=
    (MarkedPhoton.projectionLaw_characteristic D ((maxwellKernel ha).pos P) t).trans (by rw [hform])
  rw [←osPositiveGaussian_projection (maxwellKernel ha) μ hμ P,MarkedPhoton.photonCharacteristic,integral_map] at hc
  · have he (X : OrderedTwoBandPath → ℝ) : Complex.exp (-Complex.I*(q:ℂ)*(∑ i, (c i:ℂ)*(X (P i):ℂ))) =
        Complex.exp (((∑ i, t i*X (P i):ℝ):ℂ)*Complex.I) := by
      apply congrArg Complex.exp
      simp only [t,Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_neg,Finset.mul_sum,Finset.sum_mul]
      exact sum_congr rfl fun i _ => by ring
    exact (integral_congr_ae (ae_of_all _ he)).trans hc
  · exact (measurable_pi_lambda _ fun i => measurable_pi_apply (P i)).aemeasurable
  · fun_prop

/-- The nth summand has charge order 2n. The factor 2ⁿn! is the ordinary
Gaussian symmetry factor; the signed covariance includes the self-energies. -/
theorem charged_gaussian_series {ι : Type} [Fintype ι] [DecidableEq ι]
    {a : ℝ} (ha : 0 < a) (μ : Measure (OrderedTwoBandPath → ℝ))
    (hμ : IsProjectiveLimit (α := fun _ => ℝ) μ (maxwellKernel ha).family)
    (P : ι → OrderedTwoBandPath) (c : ι → ℝ) (q : ℝ) :
    HasSum (fun n : ℕ => (-1:ℂ)^n * (q:ℂ)^(2*n) * (maxwellVariance P c a:ℂ)^n /
      (2^n*(n.factorial:ℂ)))
      (∫ X, Complex.exp (-Complex.I*(q:ℂ)*(∑ i, (c i:ℂ)*(X (P i):ℂ))) ∂μ) := by
  rw [charged_gaussian_characteristic ha μ hμ P c q,Complex.exp_eq_exp_ℂ]
  apply (NormedSpace.expSeries_div_hasSum_exp ℂ _).congr
  intro s
  apply Finset.sum_congr rfl
  intro n _
  push_cast
  rw [div_pow,neg_eq_neg_one_mul,mul_pow,mul_pow,pow_mul]
  ring

end UV.SectorPlane.OrderedTwoBandPath
