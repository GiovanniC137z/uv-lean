import UV.PairDiracTransverse

/-! The two end readouts multiply to the physical shell square.
For closed legs the radial gains cancel the full Maxwell
denominator. Open graphs also admit the prescribed bounded
infrared replacement without changing any hard momentum. -/

noncomputable section
open MeasureTheory Filter Set Complex
open scoped Topology ComplexConjugate
namespace UV.PairPlane.Diagonal

set_option maxHeartbeats 1500000

variable {δ : Type} [Fintype δ]
    (T : OSFourSpace →ₗᵢ[ℝ] WilsonBallSpace δ) (L : ℝ)
def shell (q : OSFourSpace) := normalShellCharacteristic (L • T q)

theorem shell_cont : Continuous (shell T L) :=
  normal_shell_characteristic_continuous.comp (continuous_const.smul T.continuous)

theorem shell_bound (q : OSFourSpace) : ‖shell T L q‖≤1 := normal_shell_characteristic_le_one _

theorem shell_even (q : OSFourSpace) : shell T L (-q)=shell T L q := by
  rw [shell,map_neg,smul_neg,normal_shell_characteristic_radial (norm_neg _)]
  rfl

theorem shell_pair (q : OSFourSpace) : shell T L q*shell T L (-q)=edge T L q := by
  rw [shell_even]
  change shell T L q*shell T L q=↑(‖shell T L q‖^2)
  have h : ((shell T L q).re:ℂ)=shell T L q := normal_shell_characteristic_real _
  rw [←h,Complex.norm_real,Real.norm_eq_abs,sq_abs,Complex.ofReal_pow,sq]

def link (a b : Direction) (q : OSFourSpace) := shell T L q*shell T L (-q)*projectionT a b q

theorem link_bound (a b : Direction) (q : OSFourSpace) :
    ‖link T L a b q‖≤2*edge T L q := by
  rw [link,shell_pair,norm_mul,Complex.norm_real,Real.norm_of_nonneg (edge_bound _ _ _).1,
    Complex.norm_real,Real.norm_eq_abs,mul_comm]
  exact mul_le_mul_of_nonneg_right (projection_bound a b q) (edge_bound _ _ _).1

theorem link_meas (a b : Direction) : Measurable (link T L a b) :=
  ((shell_cont T L).measurable.mul ((shell_cont T L).measurable.comp measurable_neg)).mul
    (Complex.measurable_ofReal.comp (projection_meas a b))

theorem link_cont (a b : Direction) {q : OSFourSpace} (hq : q≠0) :
    ContinuousAt (link T L a b) q :=
  ((shell_cont T L).continuousAt.mul ((shell_cont T L).comp continuous_neg).continuousAt).mul
    (Complex.continuous_ofReal.continuousAt.comp (projection_cont a b hq))

theorem closed_link (a b : Direction) (q : OSFourSpace) :
    (‖q‖:ℂ)*↑‖-q‖*(link T L a b q/↑(‖q‖^2:ℝ))=link T L a b q := by
  by_cases h : q=0
  · simp [h,link,projectionT]
  rw [norm_neg,Complex.ofReal_pow,←sq,mul_div_cancel₀ _ (pow_ne_zero _ (by
    exact_mod_cast (norm_ne_zero_iff.mpr h)))]

def IRBound (P : OSFourSpace → ℝ) (C : ℝ) :=
  Measurable P ∧ 0≤C ∧ ∀ q,|P q| *(1+‖q‖)^2≤C

def cap (r : ℝ) (q : OSFourSpace) := (max r ‖q‖ ^2)⁻¹

theorem cap_bound {r : ℝ} (hr : 0<r) : IRBound (cap r) ((r⁻¹+1)^2) := by
  refine ⟨by unfold cap;fun_prop,sq_nonneg _,fun q => ?_⟩
  have hh := hr.trans_le (le_max_left r ‖q‖)
  rw [cap,abs_of_nonneg (by positivity),inv_mul_le_iff₀ (by positivity),←mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  rw [mul_add,mul_one]
  exact add_le_add ((le_mul_inv_iff₀ hr).mpr (by rw [one_mul];exact le_max_left _ _))
    (le_max_right _ _)

end UV.PairPlane.Diagonal
