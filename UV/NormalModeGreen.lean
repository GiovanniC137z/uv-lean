import UV.NormalPrecisionAction
import UV.ContinueSpectrumFourier
import UV.ContinueWilsonVisitInterval
import Mathlib.MeasureTheory.Integral.Pi

/-! Inversion of the full product precision by absolutely integrable complex waves in physical Fourier normalization. -/

noncomputable section
open Real Set Filter MeasureTheory
open scoped ENNReal Topology RealInnerProductSpace
namespace UV.NormalCovariance
open UV.SectorPlane UV.NormalPrecision UV.RootMagneticPhysicalFourier UV.RevisionSpectrum
variable {d : ℕ} {z L : ℝ}


def precision (z : ℝ) (k : Normal d) := ∏ i, (z^2+k i^2)
def wave (z : ℝ) (r k : Normal d) :=
  Complex.exp (↑⟪r,k⟫*Complex.I)*((precision z k : ℂ)⁻¹)
def shape (z : ℝ) (r : Normal d) := exp (-z*∑ i,|r i|)

theorem precision_pos (hz : 0<z) (k : Normal d) : 0<precision z k :=
  Finset.prod_pos (fun _ _ => by positivity)

theorem product (z : ℝ) (r k : Normal d) :
    wave z r k = ∏ i,continueCauchyWave z (r i) (k i) := by
  have he : ⟪r,k⟫=∑ i,k i *r i := by simp [PiLp.inner_apply,RCLike.inner_apply]
  unfold wave precision continueCauchyWave
  rw [he,Complex.ofReal_sum,Finset.sum_mul,Complex.exp_sum,
    Complex.ofReal_prod,←Finset.prod_inv_distrib,←Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [add_comm (z^2),Complex.ofReal_inv]

theorem wave_int (hz : 0<z) (r : Normal d) :
    Integrable (wave z r) (physicalMomentumMeasure (Normal d)) := by
  have h : Integrable (fun k : Fin d → ℝ => ∏ i, continueCauchyWave z (r i) (k i)) volume :=
    Integrable.fintype_prod (μ:=fun _ => volume) (f:=fun i => continueCauchyWave z (r i))
      (fun i => continueCauchyWave_integrable hz _)
  have he : wave z r = fun k => ∏ i,continueCauchyWave z (r i) (k i) := funext (product z r)
  rw [he]
  exact ((PiLp.volume_preserving_ofLp (Fin d)).integrable_comp_of_integrable h).smul_measure
    ENNReal.ofReal_ne_top

theorem inverses (hz : 0<z) (r : Normal d) :
    (∫ k,wave z r k ∂physicalMomentumMeasure (Normal d)) =
      ((shape z r/(2*z)^d : ℝ):ℂ) := by
  let F := fun k : Fin d → ℝ => ∏ i,continueCauchyWave z (r i) (k i)
  have he : (∫ k,wave z r k) = ∫ k, F k := by
    simp_rw [product]
    exact (EuclideanSpace.volume_preserving_measurableEquiv (Fin d)).integral_comp
      (EuclideanSpace.measurableEquiv (Fin d)).measurableEmbedding F
  have hi : (∫ k,F k)=∏ i, ∫ x, continueCauchyWave z (r i) x :=
    integral_fintype_prod_volume_eq_prod (E:=fun _ => ℝ) (fun i => continueCauchyWave z (r i))
  unfold physicalMomentumMeasure scaledMomentumMeasure NormalPrecision.Normal
  rw [integral_smul_measure,he,hi,ENNReal.toReal_ofReal (by positivity)]
  simp_rw [continueCauchyWave_integral hz]
  rw [← Complex.ofReal_prod,Complex.real_smul,← Complex.ofReal_mul,Finset.prod_mul_distrib,
    Finset.prod_const,Finset.card_univ,Fintype.card_fin,←exp_sum,← Finset.mul_sum]
  simp only [shape,finrank_euclideanSpace,Fintype.card_fin]
  congr 1
  simp only [mul_pow,div_pow]
  field_simp

end UV.NormalCovariance
