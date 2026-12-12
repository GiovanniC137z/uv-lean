import UV.PhotonSewingPorts

noncomputable section
namespace UV.PairPlane
open MeasureTheory MeasureTheory.Measure Set Metric Real Filter
open scoped RealInnerProductSpace ENNReal Topology ComplexConjugate
variable {d : ℕ} {L t x : ℝ}

open ContinuousLinearMap PhotonSewing
variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def sand (D K : H →L[ℂ] H) := CFC.sqrt D * K * CFC.sqrt D

/-- Use the port inequality twice, avoiding the choice of a measurable
family of preimages under a possibly singular covariance square root. -/
theorem port_estimate (basis : HilbertBasis ι ℂ H) (u : H) (D K : H →L[ℂ] H)
    (hD : D.IsPositive) (hK : IsSelfAdjoint K) {a : ℝ} (ha : 0 ≤ a)
    (hp : ∀ v : H, ‖inner ℂ u v‖^2 ≤ a*(inner ℂ v (D v)).re)
    (hs : Summable fun i => ‖sand D K (basis i)‖^2) :
    ‖inner ℂ u (K u)‖^2 ≤ a^2 * hsSquare basis (sand D K) := by
  let R := CFC.sqrt D
  let y := R (K u)
  have hr : R.adjoint = R := ((nonneg_iff_isPositive _).mp (CFC.sqrt_nonneg D)).isSelfAdjoint
  have hk : K.adjoint = K := hK
  have he (v : H) : ‖inner ℂ u v‖^2 ≤ a*‖R v‖^2 := by
    apply (hp v).trans_eq
    have hsq : R*R = D := CFC.sqrt_mul_sqrt_self D ((nonneg_iff_isPositive D).mpr hD)
    have he : inner ℂ v (D v) = inner ℂ (R v) (R v) := by
      rw [←hsq,mul_apply,← adjoint_inner_left,hr]
    rw [he,inner_self_eq_norm_sq_to_K]
    change a*((‖R v‖:ℂ)^2).re = _
    rw [←Complex.ofReal_pow,Complex.ofReal_re]
  have h0 : inner ℂ u (K (R y)) = inner ℂ y y := by
    rw [←adjoint_inner_left,hk,←adjoint_inner_left,hr]
  have hy : ‖y‖^2 ≤ a*hsSquare basis (sand D K) := by
    have hn : 0 ≤ hsSquare basis (sand D K) := tsum_nonneg fun _ => sq_nonneg _
    by_cases hz : y = 0
    · simpa [hz] using mul_nonneg ha hn
    have hh := he (K (R y))
    rw [h0,inner_self_eq_norm_sq_to_K] at hh
    change ‖(‖y‖:ℂ)^2‖^2 ≤ _ at hh
    rw [←Complex.ofReal_pow,Complex.norm_real,
      Real.norm_of_nonneg (sq_nonneg _)] at hh
    have hb := ((sand D K).le_opNorm y).trans (mul_le_mul_of_nonneg_right
      (opNorm_le_hs basis (sand D K) hs) (norm_nonneg _))
    have hh' := hh.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hb 2) ha)
    rw [mul_pow,sq_sqrt hn] at hh'
    apply le_of_mul_le_mul_right _ (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hz))
    nlinarith
  exact (he (K u)).trans ((mul_le_mul_of_nonneg_left hy ha).trans_eq (by ring))

theorem ring_estimate {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (basis : HilbertBasis ι ℂ H) (u : Ω → H) (D K : Ω → H →L[ℂ] H)
    {C X : ℝ} (hC : 0 ≤ C) (hX : 0 < X) (response : ℂ)
    (hD : ∀ᵐ ξ ∂μ, (D ξ).IsPositive) (hK : ∀ᵐ ξ ∂μ, IsSelfAdjoint (K ξ))
    (hp : ∀ᵐ ξ ∂μ, ∀ v : H, ‖inner ℂ (u ξ) v‖^2 ≤ C*X*(inner ℂ v (D ξ v)).re)
    (hs : ∀ᵐ ξ ∂μ, Summable fun i => ‖sand (D ξ) (K ξ) (basis i)‖^2)
    (hr : Integrable (fun ξ => hsSquare basis (sand (D ξ) (K ξ))) μ)
    (hf : Integrable (fun ξ => inner ℂ (u ξ) (K ξ (u ξ))) μ)
    (hm : (∫ ξ, inner ℂ (u ξ) (K ξ (u ξ)) ∂μ) = (X:ℂ)*response) :
    ‖response‖^2 ≤ C^2 * ∫ ξ, hsSquare basis (sand (D ξ) (K ξ)) ∂μ := by
  let f := fun ξ => inner ℂ (u ξ) (K ξ (u ξ))
  let r := ‖∫ ξ, f ξ ∂μ‖
  have hn : 0 ≤ r := norm_nonneg _
  have h := integral_mono_ae (hf.norm.const_mul (2*r))
    ((integrable_const (r^2)).add (hr.const_mul ((C*X)^2))) (by
      filter_upwards [hD,hK,hp,hs] with ξ hd hk hp' hs'
      have h := port_estimate basis (u ξ) (D ξ) (K ξ) hd hk (mul_nonneg hC hX.le) hp' hs'
      change 2*r*‖f ξ‖ ≤ r^2 + (C*X)^2 * hsSquare basis (sand (D ξ) (K ξ))
      unfold f
      nlinarith [sq_nonneg (r-‖inner ℂ (u ξ) (K ξ (u ξ))‖)])
  dsimp only [Pi.add_apply] at h
  rw [integral_const_mul,integral_add (integrable_const _) (hr.const_mul _),integral_const,
    integral_const_mul,measureReal_def,measure_univ,ENNReal.toReal_one,one_smul] at h
  have h' := (mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm f (μ:=μ))
      (mul_nonneg zero_le_two hn)).trans h
  have he : r^2 ≤ (C*X)^2 * (∫ ξ, hsSquare basis (sand (D ξ) (K ξ)) ∂μ) := by
    change 2*r*r ≤ _ at h'
    linarith
  unfold r f at he
  rw [hm,norm_mul,Complex.norm_real,Real.norm_of_nonneg hX.le] at he
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hX)
  linarith

end UV.PairPlane
