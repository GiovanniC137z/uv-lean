import UV.ZeroMassTrace
import Mathlib.MeasureTheory.Function.L2Space

/-! The trace bound is uniform over all finite orthonormal families of full channel states. Thus positivity and the entire recoil trace budget survive the limit of the finite diagonal sums. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ComplexConjugate InnerProductSpace
namespace UV.MassShell

set_option maxHeartbeats 900000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

open Real
variable {gap g q : ℝ} (D : Massive E gap) (χ : E) (hg : 0≤g) (hχ : ‖χ‖=1) (hq : 0≤q)
  {ι : Type*} {b : ι → E}

include hq

theorem Massive.diagonal {t : ℝ} (ht : 0<t) (x : E) :
    let h := add_nonneg hq ht.le
    ⟪x,D.kernel χ hg q t x⟫_ℂ =
      ((√t * D.discount χ g h * ‖⟪x,D.R h χ⟫_ℂ‖^2:ℝ):ℂ) := by
  intro h
  change ⟪x,√t • (D.res (q+t) x - (D.coupled χ hg).res (q+t) x)⟫_ℂ = _
  rw [D.res_eq h,(D.coupled χ hg).res_eq h,D.rank_change χ hg h,
    ←Complex.coe_smul,inner_smul_right,inner_smul_right,
    ←inner_conj_symm (D.R h χ) x,Complex.sq_norm,Complex.ofReal_mul,Complex.ofReal_mul,←Complex.mul_conj]
  ring

include hχ

theorem Massive.diagonal_cost (hb : Orthonormal ℂ b) (s : Finset ι) {t : ℝ} (ht : 0<t) :
    (∑ i ∈ s, (⟪b i,D.kernel χ hg q t (b i)⟫_ℂ).re) ≤ roof gap g q t := by
  let h := add_nonneg hq ht.le
  have he (i) : (⟪b i,D.kernel χ hg q t (b i)⟫_ℂ).re =
      √t * D.discount χ g h * ‖⟪b i,D.R h χ⟫_ℂ‖^2 := by
    rw [D.diagonal χ hg hq ht,Complex.ofReal_re]
  simp_rw [he]
  rw [←Finset.mul_sum]
  have hr := D.norm_bound h (D.inverse h χ)
  rw [hχ,mul_one] at hr
  have hh := (hb.sum_inner_products_le (s:=s) (D.R h χ)).trans
    (pow_le_pow_left₀ (norm_nonneg _) hr 2)
  obtain ⟨hd,hu⟩ := D.discount_bounds χ hg h
  refine (mul_le_mul (mul_le_mul_of_nonneg_left hu (sqrt_nonneg _)) hh
    (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (by positivity)).trans_eq ?_
  rw [roof,add_assoc gap q t,inv_pow]
  ring

theorem Massive.expectation (x : E) :
    let f := fun t => (⟪x,D.kernel χ hg q t x⟫_ℂ).re
    IntegrableOn f (Ioi 0) ∧
      (⟪x,D.recoil χ hg q x⟫_ℂ).re = π⁻¹ * (∫ t in Ioi (0:ℝ),f t) := by
  have hi := D.kernel_int χ hg hχ hq
  have hj : IntegrableOn (fun t => D.kernel χ hg q t x) (Ioi 0) :=
    (ContinuousLinearMap.apply ℂ E x).integrable_comp hi
  have hk := hj.const_inner (𝕜:=ℂ) x
  refine ⟨hk.re,?_⟩
  rw [recoil,ContinuousLinearMap.smul_apply,←Complex.coe_smul,inner_smul_right,
    Complex.re_ofReal_mul,ContinuousLinearMap.integral_apply hi,←integral_inner hj]
  exact congrArg (π⁻¹ * ·) (integral_re hk).symm

theorem Massive.trace_bound (hb : Orthonormal ℂ b) (s : Finset ι) :
    (∑ i ∈ s, (⟪b i,D.recoil χ hg q (b i)⟫_ℂ).re) ≤ g/(2*√(gap+q)) := by
  have hi := fun i => D.expectation χ hg hχ hq (b i)
  simp_rw [fun i => (hi i).2]
  obtain ⟨hk,he⟩ := roof_int D.pos g hq
  rw [←Finset.mul_sum,←integral_finset_sum _ (fun i _ => (hi i).1),
    inv_mul_le_iff₀ pi_pos,←he]
  exact setIntegral_mono_on (integrable_finset_sum _ (fun i _ => (hi i).1)) hk
    measurableSet_Ioi fun _ ht => D.diagonal_cost χ hg hχ hq hb s ht

theorem Massive.recoil_nonnegative (x : E) :
    0 ≤ (⟪x,D.recoil χ hg q x⟫_ℂ).re := by
  rw [(D.expectation χ hg hχ hq x).2]
  refine mul_nonneg (by positivity) (integral_nonneg_of_ae ?_)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [D.diagonal χ hg hq ht,Complex.ofReal_re]
  exact mul_nonneg (mul_nonneg (sqrt_nonneg _) (D.discount_bounds χ hg _).1) (sq_nonneg _)

end UV.MassShell