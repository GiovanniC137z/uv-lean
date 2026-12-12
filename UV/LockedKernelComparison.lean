import UV.SectorPlaneDoublet
import UV.KernelSupportOperations
import UV.PowerKernelMeasure
import UV.StableEndpointPointMass
import UV.GeometricKernelTable
import UV.Subordination

/-! The dimensionless heat variable is computed on the fixed copy.
The depth law is a measure on the positive real axis, never a
probability distribution over the carrier or the support label. -/
noncomputable section
open MeasureTheory Set Real
open scoped ENNReal NNReal
namespace UV.SectorPlane
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (diamond : Plane E) (a : ℝ) (q : ℝ × Spatial)

def Plane.heatArgument := a^2 * diamond.doubletEuclideanX q

theorem Plane.heat_argument :
    diamond.heatArgument a q = a^2*(q.1^2 + ‖q.2‖^2) ∧ 0 ≤ diamond.heatArgument a q := by
  unfold Plane.heatArgument Plane.doubletEuclideanX
  rw [norm_smul,diamond.Ghat.property,mul_one,Real.norm_eq_abs,sq_abs]
  exact ⟨rfl,by positivity⟩

theorem Plane.heat_atom {τ : ℝ} (hτ : 0<τ) :
    laplace (Measure.dirac τ) (diamond.heatArgument a q) = exp (-τ*(a^2*(q.1^2+‖q.2‖^2))) ∧
    (∀ β : ℝ, inverseMoment (Measure.dirac τ) β = ENNReal.ofReal (τ^(-β))) ∧
    (∀ δ : ℝ, Measure.dirac τ (Iio δ) = 0 ↔ δ ≤ τ) := by
  rw [heatDirac_laplace,(diamond.heat_argument a q).1]
  refine ⟨rfl,heatDirac_inverseMoment hτ,fun δ => ?_⟩
  by_cases ht : τ < δ
  · simp [ht,not_le.mpr ht]
  · simp [ht,le_of_not_gt ht]

theorem Plane.finite_mixture {ι : Type*} [Fintype ι] [Nonempty ι] (w : ι → ℝ≥0)
    (τ : ι → ℝ) (hw : ∀ j, 0<w j) (hn : ∑ j,w j = 1) (ht : ∀ j, 0<τ j) :
    IsProbabilityMeasure (finiteHeatMeasure w τ) ∧
    laplace (finiteHeatMeasure w τ) (diamond.heatArgument a q) =
      ∑ j, (w j:ℝ)*exp (-τ j*(a^2*(q.1^2+‖q.2‖^2))) ∧
    (∀ β, inverseMoment (finiteHeatMeasure w τ) β < ∞) ∧
    ∃ j, 0<τ j ∧ (∀ i, τ j ≤ τ i) ∧
      ∀ δ, finiteHeatMeasure w τ (Iio δ) = 0 ↔ δ ≤ τ j := by
  rw [(diamond.heat_argument a q).1]
  obtain ⟨j,_,hj⟩ := Finset.exists_min_image Finset.univ τ Finset.univ_nonempty
  refine ⟨finiteHeatMeasure_probability w τ hn,finiteHeatMeasure_laplace _ _ _,
    finiteHeatMeasure_inverseMoment_finite w τ ht,j,ht j,fun i => hj i (Finset.mem_univ _),fun δ =>
    ⟨fun h => ?_, fun hd => finiteHeatMeasure_gap w τ (fun i => hd.trans (hj i (Finset.mem_univ _)))⟩⟩
  by_contra! hc
  rw [finiteHeatMeasure_apply w τ measurableSet_Iio] at h
  have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => zero_le _)).mp h j (Finset.mem_univ _)
  simp [hc,(hw j).ne'] at hz

theorem Plane.power_threshold {b ν : ℝ} (hb : 0<b) (hν : 0<ν) :
    IsProbabilityMeasure (powerKernelMeasure b ν) ∧
    laplace (powerKernelMeasure b ν) (diamond.heatArgument a q) =
      (1 + a^2*(q.1^2+‖q.2‖^2)/b)^(-ν) ∧
    (∀ δ : ℝ, 0<δ → 0 < powerKernelMeasure b ν (Ioo 0 δ)) ∧
    ∀ D : ℝ, 0≤D →
      (inverseMoment (powerKernelMeasure b ν) (1+D/2) < ∞ ↔ D < 2*(ν-1)) ∧
      (2*(ν-1) ≤ D → inverseMoment (powerKernelMeasure b ν) (1+D/2) = ∞) := by
  rw [powerKernel_laplace hb hν (diamond.heat_argument a q).2,(diamond.heat_argument a q).1]
  refine ⟨powerKernelMeasure_probability hb hν,rfl,fun _ h => powerKernelMeasure_no_positive_gap hb hν h,
    fun D _ => ?_⟩
  rw [powerKernel_inverseMoment_finite_iff hb hν]
  exact ⟨by constructor <;> intro h <;> linarith,fun h => powerKernel_inverseMoment_infinite hb hν (by linarith)⟩

theorem Plane.stable_half {β : ℝ} (hβ : 0<β) :
    laplace (oqedMeasure 0) (diamond.heatArgument a q) =
      exp (-|a| * sqrt (q.1^2+‖q.2‖^2)) ∧
    inverseMoment (oqedMeasure 0) β =
      ENNReal.ofReal (Gamma (β/(1/2)) / ((1/2)*Gamma β)) ∧
    Gamma (β/(1/2)) / ((1/2)*Gamma β) = 4^β * Gamma (β+1/2) / sqrt π := by
  letI := oqedMeasure_zero_probability
  have hn : oqedMeasure 0 (Iio 0) = 0 :=
    measure_mono_null Iio_subset_Iic_self (oqedMeasure_nonnegative_support _)
  have h := stretched_laplace_source_inverseMoments (oqedMeasure 0)
    (by norm_num : (0:ℝ)<1/2) hn (fun z hz => by
      rw [oqedLaplace_nonnegative 0 z hz.le,←sqrt_eq_rpow]
      simp)
  have he := (h.2 β hβ).1
  refine ⟨?_,he,?_⟩
  · rw [oqedLaplace_nonnegative _ _ (diamond.heat_argument a q).2,(diamond.heat_argument a q).1]
    simp [sqrt_mul (sq_nonneg a),sqrt_sq_eq_abs]
  · have hh := he.symm.trans (oqedInverseMoment_zero (by linarith : -(1/2:ℝ)<β))
    have h1 := Gamma_pos_of_pos hβ
    have h2 := Gamma_pos_of_pos (by positivity : 0 < β/(1/2))
    have h3 := Gamma_pos_of_pos (by positivity : 0 < β+1/2)
    exact (ENNReal.ofReal_eq_ofReal_iff (by positivity) (by positivity)).mp hh
end UV.SectorPlane
