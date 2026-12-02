import UV.PhysicalOpticalIdentity
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.L1Space.Integrable

/-! The physical optical identity for an actual continuum state
resolution, with arbitrary normalized channel measures. The complete
resolution and physical unitarity are the manuscript's explicit inputs. -/
noncomputable section
open MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal

namespace UV

theorem continuum_L2_norm_square {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (f : Lp ℂ 2 μ) : ‖f‖^2 = ∫ x, ‖f x‖^2 ∂μ := by
  have hi := L2.integrable_inner (𝕜 := ℂ) f f
  have hr : (∫ x, ⟪f x,f x⟫_ℂ ∂μ).re = ∫ x, (⟪f x,f x⟫_ℂ).re ∂μ :=
    (integral_re hi).symm
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def]
  change (∫ x, ⟪f x,f x⟫_ℂ ∂μ).re = ∫ x, ‖f x‖^2 ∂μ
  rw [hr]
  apply integral_congr_ae
  filter_upwards with x
  exact inner_self_eq_norm_sq (𝕜 := ℂ) (f x)

theorem physical_optical_continuum {H X : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [MeasurableSpace X]
    (μ : Measure X) (U : H →ₗᵢ[ℂ] Lp ℂ 2 μ) (T : H →L[ℂ] H)
    (hunit : star (1+Complex.I • T)*(1+Complex.I • T)=1) (v : H) :
    2*(⟪v,T v⟫_ℂ).im = ∫ x, ‖U (T v) x‖^2 ∂μ := by
  rw [physical_optical_wavepacket T hunit v, ← continuum_L2_norm_square,
    U.norm_map]

/-- The channel sum is an actual convergent sum of nonnegative continuum
integrals. State normalization, conservation constraints and counting
factors may all be carried by the supplied channel measures. -/
theorem physical_optical_continuum_channels {H X ι : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [MeasurableSpace X]
    (μ : ι → Measure X) (U : H →ₗᵢ[ℂ] Lp ℂ 2 (Measure.sum μ)) (T : H →L[ℂ] H)
    (hunit : star (1+Complex.I • T)*(1+Complex.I • T)=1) (v : H) :
    HasSum (fun n => ∫ x, ‖U (T v) x‖^2 ∂μ n) (2*(⟪v,T v⟫_ℂ).im) := by
  have hi : Integrable (fun x => ‖U (T v) x‖^2) (Measure.sum μ) :=
    (Lp.memLp (U (T v))).integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)
  rw [physical_optical_continuum (Measure.sum μ) U T hunit v]
  exact hasSum_integral_measure hi

/-- Factoring a common nonzero momentum-conservation distribution is
cancellation of its action on a test function, not cancellation of a
pointwise infinite delta value. -/
theorem common_distribution_coefficient_cancel {Tests : Type*} (D : Tests → ℂ)
    (hD : ∃ φ, D φ ≠ 0) (a b : ℂ)
    (he : ∀ φ, a*D φ=b*D φ) : a=b := by
  obtain ⟨φ,hφ⟩ := hD
  exact (mul_right_cancel₀ hφ (he φ))

theorem optical_common_distribution_factor {Tests : Type*} (D : Tests → ℂ)
    (hD : ∃ φ, D φ ≠ 0) (left right : Tests → ℂ) (A : ℂ) (I : ℝ)
    (hoptical : ∀ φ, left φ=right φ)
    (hleft : ∀ φ, left φ=(2*A.im : ℝ)*D φ)
    (hright : ∀ φ, right φ=(I : ℂ)*D φ) : 2*A.im=I := by
  have h := common_distribution_coefficient_cancel D hD ((2*A.im : ℝ) : ℂ) (I : ℂ)
    (fun φ => (hleft φ).symm.trans ((hoptical φ).trans (hright φ)))
  exact_mod_cast h

end UV
