import UV.WardDerivativeIntegration
import UV.CubicOddTaylor
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! The actual first derivative of the weighted Ward shift, its
integrability and its rotationally averaged, Fourier-normalized coefficient. -/
noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology BigOperators RealInnerProductSpace

namespace UV

def wardWeightedRealShift (F : ℝ → ℝ) (m : ℝ) (ν : Fin 4)
    (k Q : DiracMomentum) : ℝ :=
  (4 * F (‖k‖ ^ 2) * k ν / (‖k‖ ^ 2 + m ^ 2)) * F (‖k + Q‖ ^ 2)

def wardLinearRealTerm (F : ℝ → ℝ) (m : ℝ) (ν : Fin 4)
    (Q k : DiracMomentum) : ℝ :=
  16 * ⟪k, Q⟫ * k ν * F (‖k‖ ^ 2) * deriv F (‖k‖ ^ 2) / (‖k‖ ^ 2 + m ^ 2)

theorem wardWeightedRealShift_measurable {F : ℝ → ℝ} (hF : Measurable F)
    (m : ℝ) (ν : Fin 4) (Q : DiracMomentum) :
    Measurable (fun k => wardWeightedRealShift F m ν k Q) := by
  unfold wardWeightedRealShift
  fun_prop

theorem wardLinearRealTerm_measurable {F : ℝ → ℝ} (hF : Measurable F)
    (m : ℝ) (ν : Fin 4) (Q : DiracMomentum) :
    Measurable (wardLinearRealTerm F m ν Q) := by
  unfold wardLinearRealTerm
  fun_prop

theorem wardWeightedRealShift_contDiff {F : ℝ → ℝ}
    (hF : ContDiff ℝ 3 (fun k : DiracMomentum => F (‖k‖ ^ 2)))
    (m : ℝ) (ν : Fin 4) (k : DiracMomentum) :
    ContDiff ℝ 3 (wardWeightedRealShift F m ν k) := by
  unfold wardWeightedRealShift
  exact contDiff_const.mul (hF.comp (contDiff_const.add contDiff_id))

theorem wardWeightedRealShift_odd_eq_remainder (F : ℝ → ℝ) (m : ℝ)
    (ν : Fin 4) (k Q : DiracMomentum) :
    ((wardWeightedRealShift F m ν k Q - wardWeightedRealShift F m ν k (-Q) : ℝ) : ℂ) =
      bareWardRemainder F m Q ν k := by
  simp only [wardWeightedRealShift, bareWardRemainder, bareWardLine_trace,
    sub_eq_add_neg, Complex.ofReal_add, Complex.ofReal_neg, Complex.ofReal_mul,
    Complex.ofReal_div, Complex.ofReal_ofNat]
  ring

theorem wardWeightedRealShift_linear_derivative {F : ℝ → ℝ} {k : DiracMomentum}
    (hd : HasDerivAt F (deriv F (‖k‖ ^ 2)) (‖k‖ ^ 2))
    (m : ℝ) (ν : Fin 4) (Q : DiracMomentum) :
    2 * fderiv ℝ (wardWeightedRealShift F m ν k) 0 Q = wardLinearRealTerm F m ν Q k := by
  have hn := ((hasFDerivAt_id (0 : DiracMomentum)).const_add k).norm_sq
  simp only [id_eq, add_zero] at hn
  have h := (hd.comp_hasFDerivAt_of_eq 0 hn (by simp)).const_mul
    (4 * F (‖k‖ ^ 2) * k ν / (‖k‖ ^ 2 + m ^ 2))
  change HasFDerivAt (wardWeightedRealShift F m ν k) _ 0 at h
  rw [h.fderiv]
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply, smul_eq_mul, innerSL_apply, wardLinearRealTerm]
  ring

theorem radial_second_weight_integrable_of_scalar {g : ℝ → ℝ}
    (hi : IntegrableOn (fun u => u ^ 2 * g u) (Ioi 0)) :
    Integrable (fun k : DiracMomentum => ‖k‖ ^ 2 * g (‖k‖ ^ 2)) := by
  have hs := ((integrableOn_square_substitution (fun u => u ^ 2 * g u)).mp hi).const_mul (1 / 2 : ℝ)
  apply (integrable_fun_norm_addHaar (E := DiracMomentum) volume
    (f := fun r : ℝ => r ^ 2 * g (r ^ 2))).mpr
  apply hs.congr
  filter_upwards with r
  simp only [finrank_euclideanSpace, Fintype.card_fin, Nat.reduceSub, smul_eq_mul]
  ring

theorem radial_second_weight_fourier (g : ℝ → ℝ) :
    (2 * π) ^ (-4 : ℤ) * (∫ k : DiracMomentum, ‖k‖ ^ 2 * g (‖k‖ ^ 2)) =
      (16 * π ^ 2)⁻¹ * ∫ u in Ioi 0, u ^ 2 * g u := by
  rw [fourier_radial_integral (fun r => r ^ 2 * g (r ^ 2))]
  have hs := integral_square_substitution (fun u => u ^ 2 * g u)
  have he : (∫ u in Ioi 0, u ^ 2 * g u) =
      2 * ∫ r in Ioi 0, r ^ 3 * (r ^ 2 * g (r ^ 2)) := by
    rw [← hs, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with r
    ring
  rw [he]
  ring

theorem radial_inner_coordinate_average {g : ℝ → ℝ} (hg : Measurable g)
    (hw : Integrable (fun k : DiracMomentum => ‖k‖ ^ 2 * g (‖k‖ ^ 2)))
    (Q : DiracMomentum) (ν : Fin 4) :
    Integrable (fun k : DiracMomentum => ⟪k, Q⟫ * k ν * g (‖k‖ ^ 2)) ∧
    (∫ k : DiracMomentum, ⟪k, Q⟫ * k ν * g (‖k‖ ^ 2)) =
      (Q ν / 4) * ∫ k : DiracMomentum, ‖k‖ ^ 2 * g (‖k‖ ^ 2) := by
  have he : (fun k : DiracMomentum => ⟪k, Q⟫ * k ν * g (‖k‖ ^ 2)) =
      fun k => ∑ μ : Fin 4, Q μ * (k μ * k ν * g (‖k‖ ^ 2)) := by
    funext k
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro μ _
    ring
  have hc (μ : Fin 4) := radial_coordinate_product_integrable hg hw μ ν
  rw [he]
  refine ⟨integrable_finset_sum _ (fun μ _ => (hc μ).const_mul (Q μ)), ?_⟩
  rw [integral_finset_sum _ (fun μ _ => (hc μ).const_mul (Q μ))]
  simp only [integral_const_mul]
  have hav (μ : Fin 4) := (radial_coordinate_average hg hw μ ν).2
  simp_rw [hav]
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  ring

theorem wardLinearRealTerm_laplace_integral
    (ρ : Measure ℝ) [IsFiniteMeasure ρ] (hp : ∀ᵐ τ ∂ρ, 0 ≤ τ)
    {a : ℝ} (ha : 0 < a) (m : ℝ)
    (hi : IntegrableOn (fun u => wardLaplaceKernel ρ a u ^ 2) (Ioi 0))
    (ν : Fin 4) (Q : DiracMomentum) :
    Integrable (wardLinearRealTerm (wardLaplaceKernel ρ a) m ν Q) ∧
    (∫ k, wardLinearRealTerm (wardLaplaceKernel ρ a) m ν Q k) =
      4 * Q ν * ∫ k : DiracMomentum,
        ‖k‖ ^ 2 * wardLaplaceKernel ρ a (‖k‖ ^ 2) * deriv (wardLaplaceKernel ρ a) (‖k‖ ^ 2) /
          (‖k‖ ^ 2 + m ^ 2) := by
  let F := wardLaplaceKernel ρ a
  let g : ℝ → ℝ := fun u => F u * deriv F u / (u + m ^ 2)
  have hF : Measurable F := (wardLaplaceKernel_continuous ρ hp a).measurable
  have hg : Measurable g := by dsimp only [g]; fun_prop
  have hscalar : IntegrableOn (fun u => u ^ 2 * g u) (Ioi 0) := by
    apply (ward_derivative_density_integrable ρ hp ha m hi).neg.congr
    filter_upwards with u
    dsimp only [qedBoundaryWeight, g, F, Pi.neg_apply]
    ring
  have hw := radial_second_weight_integrable_of_scalar hscalar
  have hav := radial_inner_coordinate_average hg hw Q ν
  have he : wardLinearRealTerm F m ν Q =
      fun k => 16 * (⟪k, Q⟫ * k ν * g (‖k‖ ^ 2)) := by
    funext k
    unfold wardLinearRealTerm g
    ring
  rw [he]
  refine ⟨hav.1.const_mul 16, ?_⟩
  rw [integral_const_mul, hav.2]
  have heq : (fun k : DiracMomentum => ‖k‖ ^ 2 * g (‖k‖ ^ 2)) =
      fun k => ‖k‖ ^ 2 * wardLaplaceKernel ρ a (‖k‖ ^ 2) *
        deriv (wardLaplaceKernel ρ a) (‖k‖ ^ 2) / (‖k‖ ^ 2 + m ^ 2) := by
    funext k
    dsimp only [g, F]
    ring
  rw [heq]
  ring

theorem wardLinearRealTerm_laplace_normalized
    (ρ : Measure ℝ) [IsFiniteMeasure ρ] (hp : ∀ᵐ τ ∂ρ, 0 ≤ τ)
    {a : ℝ} (ha : 0 < a) (m e : ℝ)
    (hi : IntegrableOn (fun u => wardLaplaceKernel ρ a u ^ 2) (Ioi 0))
    (ν : Fin 4) (Q : DiracMomentum) :
    (-(e ^ 2) * (2 * π) ^ (-4 : ℤ)) *
      (∫ k, wardLinearRealTerm (wardLaplaceKernel ρ a) m ν Q k) =
        qedKappa (wardLaplaceKernel ρ a) m e * Q ν := by
  let F := wardLaplaceKernel ρ a
  let g : ℝ → ℝ := fun u => F u * deriv F u / (u + m ^ 2)
  rw [(wardLinearRealTerm_laplace_integral ρ hp ha m hi ν Q).2,
    qedKappa_laplace_derivative_formula ρ hp ha m e hi]
  have he : (fun k : DiracMomentum => ‖k‖ ^ 2 * F (‖k‖ ^ 2) * deriv F (‖k‖ ^ 2) /
      (‖k‖ ^ 2 + m ^ 2)) = fun k => ‖k‖ ^ 2 * g (‖k‖ ^ 2) := by
    funext k
    dsimp only [g]
    ring
  change (-(e ^ 2) * (2 * π) ^ (-4 : ℤ)) *
    (4 * Q ν * ∫ k : DiracMomentum, ‖k‖ ^ 2 * F (‖k‖ ^ 2) * deriv F (‖k‖ ^ 2) /
      (‖k‖ ^ 2 + m ^ 2)) = _
  rw [he]
  calc
    _ = (-4 * e ^ 2 * Q ν) * ((2 * π) ^ (-4 : ℤ) *
      ∫ k : DiracMomentum, ‖k‖ ^ 2 * g (‖k‖ ^ 2)) := by ring
    _ = _ := by
      rw [radial_second_weight_fourier]
      have heq : (fun u : ℝ => u ^ 2 * g u) = fun u =>
          u ^ 2 * wardLaplaceKernel ρ a u * deriv (wardLaplaceKernel ρ a) u / (u + m ^ 2) := by
        funext u
        dsimp only [g, F]
        ring
      rw [heq]
      ring

end UV
