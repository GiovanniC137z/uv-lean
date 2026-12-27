import UV.ZeroMarkedContractions
import UV.ZeroRayResponse

/-! The fourth-order soft variance limit for the torus Wick coefficients.
The same preparation is used in the vacuum subtraction and the two
connected contractions. The transverse probe is locked to e₂, with
momentum j e₁ / R in the same sector plane. -/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Real UV.RelativeSoft
open scoped Topology
namespace UV.MarkedRay

set_option maxHeartbeats 1200000

variable (μ : Measure Depth)

/-- Divide the common vacuum series, then invert the averaged photon
propagator at fourth order. The normalization term uses the product of
two expectations, independently of the depth covariance term. -/
def wickFourth (u v k : Depth → ℝ) (t : ℝ) : ℝ :=
  let c := (t ^ 2)⁻¹
  let g₂ := ∫ r, c ^ 2 * k r ∂μ
  let g₄ := (∫ r, c ^ 2 * u r + c ^ 3 * k r ^ 2 + v r * (c ^ 2 * k r) ∂μ) -
    (∫ r, v r ∂μ) * g₂
  g₄ / c ^ 2 - g₂ ^ 2 / c ^ 3

def proper (κ α m z : ℝ) (E : ℝ → Frame) (R : ℝ) (j : Fin 4) :=
  wickFourth μ (responseTerm κ α m z (E R) R j) (vacuumTerm κ α m z (E R) R)
    (sampledRay κ α m z R j) (softRayIndex j / R)

variable [IsProbabilityMeasure μ] {κ α m z : ℝ}

theorem wick_integrable (hκ : 0 < κ) (hα : 0 < α) (hm : 0 < m)
    (hμ : ∀ N : ℕ, Integrable (fun r : Depth => ((r : ℝ)⁻¹) ^ N) μ)
    (z : ℝ) (E : Frame) {R : ℝ} (hR : 1 ≤ R) (j : Fin 4) :
    MemLp (responseTerm κ α m z E R j) 2 μ ∧
    MemLp (vacuumTerm κ α m z E R) 2 μ ∧
    MemLp (sampledRay κ α m z R j) 2 μ := by
  obtain ⟨N,hN⟩ := exists_nat_gt (4 * α)
  obtain ⟨A,_,hu⟩ := volume_response hκ hα hm hN.le z
  obtain ⟨B,_,hv⟩ := volume_vacuum hκ hα hm hN.le z
  obtain ⟨_,_,hk,_,_⟩ := sampledRay_L2 hκ hα hm hμ z
  obtain ⟨hum,hub⟩ := hu E R hR j
  obtain ⟨hvm,hvb⟩ := hv E R hR
  refine ⟨?_,?_,hk R hR j⟩
  · exact ((inverse_L2 hμ (N * 4 + 26)).const_mul A).mono' hum.aestronglyMeasurable
      (ae_of_all _ fun r => by simpa only [Real.norm_eq_abs] using hub r)
  · exact (((inverse_L2 hμ (N + 8)).const_mul B).const_mul ((2 * π * R) ^ 4)).mono'
      hvm.aestronglyMeasurable (ae_of_all _ fun r => by simpa only [Real.norm_eq_abs] using hvb r)

theorem proper_identity (hκ : 0 < κ) (hα : 0 < α) (hm : 0 < m)
    (hμ : ∀ N : ℕ, Integrable (fun r : Depth => ((r : ℝ)⁻¹) ^ N) μ)
    (z : ℝ) (E : ℝ → Frame) {R : ℝ} (hR : 1 ≤ R) (j : Fin 4) :
    proper μ κ α m z E R j = softFourthCoefficient μ
      (responseTerm κ α m z (E R) R j) (vacuumTerm κ α m z (E R) R)
      (sampledRay κ α m z R j) (softRayIndex j / R) := by
  obtain ⟨hu,hv,hk⟩ := wick_integrable μ hκ hα hm hμ z (E R) hR j
  exact softFourth_from_common_vacuum (hu.integrable one_le_two) hv hk
    (div_pos (softRayIndex_pos j) (zero_lt_one.trans_le hR)).ne'

/-- No regularity of the polarization frame in R is needed. All three
terms, including the extensive common vacuum term, are evaluated on
the reciprocal lattice. -/
theorem proper_limit (hκ : 0 < κ) (hα : 0 < α) (hm : 0 < m)
    (hμ : ∀ N : ℕ, Integrable (fun r : Depth => ((r : ℝ)⁻¹) ^ N) μ)
    (htip : ChargesDepthTip μ) (hz : z ≠ 0) (E : ℝ → Frame) :
    Tendsto (fun R : ℝ => R⁻¹ ^ 2 * ∑ j, softRayWeight j * proper μ κ α m z E R j)
      atTop (𝓝 ((25 : ℝ) / 48 * variance (commonDepthContinuumCoeff κ α m z) μ)) ∧
    0 < (25 : ℝ) / 48 * variance (commonDepthContinuumCoeff κ α m z) μ ∧
    ∀ R₀ C : ℝ, ∃ R ≥ R₀, 1 ≤ R ∧ ∃ j, C < |proper μ κ α m z E R j| := by
  obtain ⟨N,hN⟩ := exists_nat_gt (4 * α)
  obtain ⟨A,_,hu⟩ := volume_response hκ hα hm hN.le z
  obtain ⟨B,hB,hv⟩ := volume_vacuum hκ hα hm hN.le z
  obtain ⟨hl,hp,hb⟩ := response_of_loops hκ hα hm hμ htip hz
    (u := fun R => responseTerm κ α m z (E R) R)
    (v := fun R => vacuumTerm κ α m z (E R) R)
    (A := A) hB (N * 4 + 26) (N + 8)
    (fun R hR j => (hu (E R) R hR j).2)
    (fun R hR => (hv (E R) R hR).1.aestronglyMeasurable)
    (fun R hR => (hv (E R) R hR).2)
  refine ⟨hl.congr' ?_,hp,?_⟩
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
    simp only [proper_identity μ hκ hα hm hμ z E hR]
  · intro R₀ C
    obtain ⟨R,h₀,hR,j,hj⟩ := hb R₀ C
    exact ⟨R,h₀,hR,j,by rwa [proper_identity μ hκ hα hm hμ z E hR]⟩

end UV.MarkedRay
