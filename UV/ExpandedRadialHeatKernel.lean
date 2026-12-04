import UV.ExpandedRadialOperatorHeatSemigroup
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import UV.ExpandedBoundedRadialKernel
import Mathlib.Analysis.InnerProductSpace.Adjoint
import UV.ExpandedRadialOperatorHeatPreparation
import UV.ExpandedNeutralRadialConstruction
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import UV.ExpandedHilbertSchmidtPreparation
import Lean.Util.CollectAxioms

/-! Spectral heat kernels, positive Bochner integrals, and actual Green
remainders. Consolidated source with isolated component scopes. Every
statement is subject to the ordinary strict source-module compile and
transitive axiom audit; the provenance receipt records the originals. -/

/-! ## ExpandedSpectralGreenTail -/
section

/-! Bounded powers of the spectral heat multiplier and the exact
Green-factor identities used to control long-time kernel tails. The
operators are constructed on the whole Hilbert space. -/

noncomputable section
open Real
open UV.ExpandedRadialOperator
open scoped InnerProductSpace

namespace UV.ExpandedSpectralHeat

theorem power_exp_neg_bound (k : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    x ^ k * exp (-x) ≤ (k.factorial : ℝ) := by
  have hf : 0 < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have h := (div_le_iff₀ hf).mp (Real.pow_div_factorial_le_exp x hx k)
  have h' := mul_le_mul_of_nonneg_right h (Real.exp_nonneg (-x))
  calc
    _ ≤ (exp x * (k.factorial : ℝ)) * exp (-x) := h'
    _ = (exp x * exp (-x)) * (k.factorial : ℝ) := by ring
    _ = _ := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]

theorem power_heat_scalar_bound (k : ℕ) {t x : ℝ} (ht : 0 < t) (hx : 0 ≤ x) :
    x ^ k * exp (-(t * x)) ≤ (k.factorial : ℝ) / t ^ k := by
  have h := mul_le_mul_of_nonneg_right (power_exp_neg_bound k (mul_nonneg ht.le hx))
    (inv_nonneg.mpr (pow_nonneg ht.le k))
  calc
    _ = ((t * x) ^ k * exp (-(t * x))) * (t ^ k)⁻¹ := by
      rw [mul_pow]
      field_simp [ht.ne']
    _ ≤ (k.factorial : ℝ) * (t ^ k)⁻¹ := h
    _ = _ := (div_eq_mul_inv ..).symm

section Operators

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def boundedMultiplier (b : HilbertBasis ι ℝ H) (w : ι → ℝ)
    (M : ℝ) (hM : 0 < M) (hw : ∀ i, ‖w i‖ ≤ M) : H →L[ℝ] H :=
  M • spectralMultiplier b (fun i => w i / M) (fun i => by
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hM]
    exact (div_le_iff₀ hM).mpr (by simpa only [Real.norm_eq_abs, one_mul] using hw i))

theorem boundedMultiplier_repr (b : HilbertBasis ι ℝ H) (w : ι → ℝ)
    (M : ℝ) (hM : 0 < M) (hw : ∀ i, ‖w i‖ ≤ M) (x : H) (i : ι) :
    b.repr (boundedMultiplier b w M hM hw x) i = w i * b.repr x i := by
  change b.repr (M • spectralMultiplier b (fun i => w i / M) _ x) i = _
  rw [map_smul]
  change M * b.repr (spectralMultiplier b (fun i => w i / M) _ x) i = _
  rw [spectralMultiplier_repr]
  field_simp [hM.ne']

theorem boundedMultiplier_bound (b : HilbertBasis ι ℝ H) (w : ι → ℝ)
    (M : ℝ) (hM : 0 < M) (hw : ∀ i, ‖w i‖ ≤ M) (x : H) :
    ‖boundedMultiplier b w M hM hw x‖ ≤ M * ‖x‖ := by
  change ‖M • spectralMultiplier b (fun i => w i / M) _ x‖ ≤ _
  rw [norm_smul, Real.norm_of_nonneg hM.le]
  exact mul_le_mul_of_nonneg_left (spectralMultiplier_norm b _ _ x) hM.le

def powerHeat (b : HilbertBasis ι ℝ H) (rate : ι → ℝ)
    (hrate : ∀ i, 0 ≤ rate i) (k : ℕ) {t : ℝ} (ht : 0 < t) : H →L[ℝ] H :=
  boundedMultiplier b (fun i => (rate i) ^ k * exp (-(t * rate i)))
    ((k.factorial : ℝ) / t ^ k) (by positivity) (fun i => by
      rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (hrate i) k) (Real.exp_nonneg _))]
      exact power_heat_scalar_bound k ht (hrate i))

theorem powerHeat_repr (b : HilbertBasis ι ℝ H) (rate : ι → ℝ)
    (hrate : ∀ i, 0 ≤ rate i) (k : ℕ) {t : ℝ} (ht : 0 < t) (x : H) (i : ι) :
    b.repr (powerHeat b rate hrate k ht x) i =
      ((rate i) ^ k * exp (-(t * rate i))) * b.repr x i :=
  boundedMultiplier_repr b _ _ _ _ x i

theorem powerHeat_bound (b : HilbertBasis ι ℝ H) (rate : ι → ℝ)
    (hrate : ∀ i, 0 ≤ rate i) (k : ℕ) {t : ℝ} (ht : 0 < t) (x : H) :
    ‖powerHeat b rate hrate k ht x‖ ≤ ((k.factorial : ℝ) / t ^ k) * ‖x‖ :=
  boundedMultiplier_bound b _ _ _ _ x

theorem powerHeat_zero (b : HilbertBasis ι ℝ H) (rate : ι → ℝ)
    (hrate : ∀ i, 0 ≤ rate i) {t : ℝ} (ht : 0 < t) :
    powerHeat b rate hrate 0 ht = spectralHeat b rate hrate t := by
  ext x
  apply b.repr.injective
  apply lp.ext
  funext i
  rw [powerHeat_repr, spectralHeat_repr, heatCoefficient_of_nonneg _ ht.le]
  simp only [pow_zero, one_mul, RCLike.ofReal_real_eq_id, id_eq]

theorem green_basis_coeff (b : HilbertBasis ι ℝ H) (e : ι → ℝ) (G : H →L[ℝ] H)
    (hG : G.toLinearMap.IsSymmetric) (he : ∀ i, G (b i) = e i • b i)
    (x : H) (i : ι) : b.repr (G x) i = e i * b.repr x i := by
  simp only [b.repr_apply_apply]
  have h := hG (b i) x
  change ⟪G (b i), x⟫_ℝ = ⟪b i, G x⟫_ℝ at h
  rw [← h, he, real_inner_smul_left]

theorem green_powerHeat_one (b : HilbertBasis ι ℝ H) (e : ι → ℝ)
    (hp : ∀ i, 0 < e i) (G : H →L[ℝ] H) (hG : G.toLinearMap.IsSymmetric)
    (he : ∀ i, G (b i) = e i • b i) {t : ℝ} (ht : 0 < t) (x : H) :
    G (powerHeat b (fun i => (e i)⁻¹) (fun i => (inv_pos.mpr (hp i)).le) 1 ht x) =
      spectralHeat b (fun i => (e i)⁻¹) (fun i => (inv_pos.mpr (hp i)).le) t x := by
  apply b.repr.injective
  apply lp.ext
  funext i
  rw [green_basis_coeff b e G hG he, powerHeat_repr, spectralHeat_repr,
    heatCoefficient_of_nonneg _ ht.le, pow_one]
  simp only [RCLike.ofReal_real_eq_id, id_eq]
  field_simp [(hp i).ne']

theorem first_powerHeat_green_factor (b : HilbertBasis ι ℝ H) (e : ι → ℝ)
    (hp : ∀ i, 0 < e i) (G : H →L[ℝ] H) (hG : G.toLinearMap.IsSymmetric)
    (he : ∀ i, G (b i) = e i • b i) {t : ℝ} (ht : 0 < t) (x : H) :
    G (powerHeat b (fun i => (e i)⁻¹) (fun i => (inv_pos.mpr (hp i)).le) 3 ht (G x)) =
      powerHeat b (fun i => (e i)⁻¹) (fun i => (inv_pos.mpr (hp i)).le) 1 ht x := by
  apply b.repr.injective
  apply lp.ext
  funext i
  rw [green_basis_coeff b e G hG he, powerHeat_repr, powerHeat_repr,
    green_basis_coeff b e G hG he, pow_one]
  field_simp [(hp i).ne']

theorem first_powerHeat_pair_bound (b : HilbertBasis ι ℝ H) (rate : ι → ℝ)
    (hrate : ∀ i, 0 ≤ rate i) {t : ℝ} (ht : 0 < t) (x y : H) :
    |⟪x, powerHeat b rate hrate 1 ht y⟫_ℝ| ≤ t⁻¹ * ‖x‖ * ‖y‖ := by
  have h := (abs_real_inner_le_norm x _).trans (mul_le_mul_of_nonneg_left
    (powerHeat_bound b rate hrate 1 ht y) (norm_nonneg x))
  simpa only [Nat.factorial_one, Nat.cast_one, pow_one, one_div,
    mul_left_comm ‖x‖ t⁻¹ ‖y‖, mul_assoc] using h

theorem first_powerHeat_pair_green_bound (b : HilbertBasis ι ℝ H) (e : ι → ℝ)
    (hp : ∀ i, 0 < e i) (G : H →L[ℝ] H) (hG : G.toLinearMap.IsSymmetric)
    (he : ∀ i, G (b i) = e i • b i) {t : ℝ} (ht : 0 < t) (x y : H) :
    |⟪x, powerHeat b (fun i => (e i)⁻¹) (fun i => (inv_pos.mpr (hp i)).le) 1 ht y⟫_ℝ| ≤
      (6 / t ^ 3) * ‖G x‖ * ‖G y‖ := by
  rw [← first_powerHeat_green_factor b e hp G hG he ht y]
  have hs := hG x
    (powerHeat b (fun i => (e i)⁻¹) (fun i => (inv_pos.mpr (hp i)).le) 3 ht (G y))
  change ⟪G x, powerHeat b (fun i => (e i)⁻¹) (fun i => (inv_pos.mpr (hp i)).le) 3 ht (G y)⟫_ℝ =
    ⟪x, G (powerHeat b (fun i => (e i)⁻¹) (fun i => (inv_pos.mpr (hp i)).le) 3 ht (G y))⟫_ℝ at hs
  rw [← hs]
  have h := (abs_real_inner_le_norm (G x) _).trans (mul_le_mul_of_nonneg_left
    (powerHeat_bound b (fun i => (e i)⁻¹) (fun i => (inv_pos.mpr (hp i)).le) 3 ht (G y))
    (norm_nonneg (G x)))
  norm_num [Nat.factorial] at h
  exact h.trans_eq (by ring)

end Operators
end UV.ExpandedSpectralHeat

end
end

/-! ## ExpandedSpectralGreenIntegral -/
section

/-! The time integral of the constructed spectral heat semigroup is the
actual bounded Green operator. The positive spectral gap is obtained
from the norm of that operator and its genuine orthonormal eigenbasis.
No heat-integral identity is supplied as a hypothesis. -/

noncomputable section
open Real Set Filter MeasureTheory
open UV.ExpandedRadialOperator
open scoped InnerProductSpace

namespace UV.ExpandedSpectralHeat

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem spectralHeat_gap_bound (b : HilbertBasis ι ℝ H) (rate : ι → ℝ)
    (hrate : ∀ i, 0 ≤ rate i) {ρ : ℝ} (hgap : ∀ i, ρ ≤ rate i)
    {t : ℝ} (ht : 0 ≤ t) (x : H) :
    ‖spectralHeat b rate hrate t x‖ ≤ exp (-(t * ρ)) * ‖x‖ := by
  let M := exp (-(t * ρ))
  have hM : 0 < M := Real.exp_pos _
  have hw (i : ι) : ‖exp (-(t * rate i))‖ ≤ M := by
    rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left (hgap i) ht))
  have hEq : spectralHeat b rate hrate t x =
      boundedMultiplier b (fun i => exp (-(t * rate i))) M hM hw x := by
    apply b.repr.injective
    apply lp.ext
    funext i
    rw [spectralHeat_repr, boundedMultiplier_repr, heatCoefficient_of_nonneg _ ht]
    simp only [RCLike.ofReal_real_eq_id, id_eq]
  rw [hEq]
  exact boundedMultiplier_bound b _ M hM hw x

theorem green_spectral_gap (b : HilbertBasis ι ℝ H) (e : ι → ℝ)
    (hp : ∀ i, 0 < e i) (G : H →L[ℝ] H)
    (he : ∀ i, G (b i) = e i • b i) :
    0 < (max ‖G‖ 1)⁻¹ ∧ ∀ i, (max ‖G‖ 1)⁻¹ ≤ (e i)⁻¹ := by
  have hC : 0 < max ‖G‖ 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨inv_pos.mpr hC, ?_⟩
  intro i
  have hb : e i ≤ ‖G‖ := by
    have h := G.le_opNorm (b i)
    simpa only [he i, norm_smul, b.orthonormal.norm_eq_one, mul_one,
      Real.norm_of_nonneg (hp i).le] using h
  simpa only [one_div] using
    one_div_le_one_div_of_le (hp i) (hb.trans (le_max_left _ _))

theorem spectralHeat_integrable (b : HilbertBasis ι ℝ H) (rate : ι → ℝ)
    (hrate : ∀ i, 0 ≤ rate i) {ρ : ℝ} (hρ : 0 < ρ)
    (hgap : ∀ i, ρ ≤ rate i) (x : H) :
    IntegrableOn (fun t : ℝ => spectralHeat b rate hrate t x) (Ioi 0) := by
  have hMajor : IntegrableOn (fun t : ℝ => exp (-(t * ρ)) * ‖x‖) (Ioi 0) := by
    simpa only [neg_mul, mul_comm ρ] using
      (integrableOn_exp_mul_Ioi (neg_neg_of_pos hρ) 0).mul_const ‖x‖
  apply hMajor.mono' (spectralHeat_continuous b rate hrate x).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact spectralHeat_gap_bound b rate hrate hgap ht.le x

section Integral

variable [CompleteSpace H]

theorem spectralHeat_integral_tail (b : HilbertBasis ι ℝ H) (e : ι → ℝ)
    (hp : ∀ i, 0 < e i) (G : H →L[ℝ] H) (hG : G.toLinearMap.IsSymmetric)
    (he : ∀ i, G (b i) = e i • b i) {T : ℝ} (hT : 0 ≤ T) (x : H) :
    (∫ t : ℝ in Ioi T,
      spectralHeat b (fun i => (e i)⁻¹) (fun i => (inv_pos.mpr (hp i)).le) t x) =
      G (spectralHeat b (fun i => (e i)⁻¹) (fun i => (inv_pos.mpr (hp i)).le) T x) := by
  obtain ⟨hρ, hgap⟩ := green_spectral_gap b e hp G he
  have hInt : IntegrableOn (fun t => spectralHeat b (fun i => (e i)⁻¹)
      (fun i => (inv_pos.mpr (hp i)).le) t x) (Ioi T) :=
    (spectralHeat_integrable b (fun i => (e i)⁻¹)
      (fun i => (inv_pos.mpr (hp i)).le) hρ hgap x).mono_set (fun _ ht => hT.trans_lt ht)
  apply b.repr.injective
  apply lp.ext
  funext i
  rw [green_basis_coeff b e G hG he, spectralHeat_repr,
    heatCoefficient_of_nonneg _ hT]
  simp only [RCLike.ofReal_real_eq_id, id_eq]
  have hmap := (innerSL ℝ (b i)).integral_comp_comm hInt
  change (∫ t : ℝ in Ioi T,
    ⟪b i, spectralHeat b (fun j => (e j)⁻¹)
      (fun j => (inv_pos.mpr (hp j)).le) t x⟫_ℝ) =
    ⟪b i, ∫ t : ℝ in Ioi T, spectralHeat b (fun j => (e j)⁻¹)
      (fun j => (inv_pos.mpr (hp j)).le) t x⟫_ℝ at hmap
  rw [b.repr_apply_apply, ← hmap]
  calc
    _ = ∫ t : ℝ in Ioi T, exp (-(t * (e i)⁻¹)) * b.repr x i := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [← b.repr_apply_apply, spectralHeat_repr,
        heatCoefficient_of_nonneg _ (hT.trans ht.le)]
      simp only [RCLike.ofReal_real_eq_id, id_eq]
    _ = (exp (-(T * (e i)⁻¹)) * e i) * b.repr x i := by
      rw [integral_mul_const]
      have hs := integral_exp_mul_Ioi (neg_neg_of_pos (inv_pos.mpr (hp i))) T
      have hs' : (∫ t : ℝ in Ioi T, exp (-(t * (e i)⁻¹))) =
          exp (-(T * (e i)⁻¹)) * e i := by
        simpa only [neg_mul, mul_comm (e i)⁻¹, neg_div_neg_eq,
          div_inv_eq_mul] using hs
      rw [hs']
    _ = _ := by ring

theorem spectralHeat_integral_green (b : HilbertBasis ι ℝ H) (e : ι → ℝ)
    (hp : ∀ i, 0 < e i) (G : H →L[ℝ] H) (hG : G.toLinearMap.IsSymmetric)
    (he : ∀ i, G (b i) = e i • b i) (x : H) :
    (∫ t : ℝ in Ioi 0,
      spectralHeat b (fun i => (e i)⁻¹) (fun i => (inv_pos.mpr (hp i)).le) t x) = G x := by
  simpa only [spectralHeat_zero, ContinuousLinearMap.id_apply] using
    spectralHeat_integral_tail b e hp G hG he (le_refl 0) x

end Integral
end UV.ExpandedSpectralHeat

end
end

/-! ## ExpandedSpectralGreenKernel -/
section

/-! Actual integral kernels of Green-operator sandwiches. In particular,
the squared spectral multiplier reconstructs the heat operator from
literal Green rows. This construction does not assume a heat kernel. -/

noncomputable section
open Set Filter MeasureTheory Real
open UV.CollarEigenmode
open UV.ContinueCollarHSIdentity (radialMeasure)
open scoped InnerProductSpace Topology

namespace UV.ExpandedBoundedRadialKernel

private instance : IsFiniteMeasure radialMeasure :=
  ⟨by simp [radialMeasure, Real.volume_Ioc]⟩

variable (K : ℝ → ℝ → ℝ) (M : ℝ)
  (hK : Measurable (fun p : ℝ × ℝ => K p.1 p.2))
  (hBound : ∀ r s, ‖K r s‖ ≤ M)

theorem kernelRow_continuous (hCont : ∀ s, Continuous (fun r => K r s)) :
    Continuous (kernelRow K M hK hBound) := by
  apply continuous_iff_continuousAt.mpr
  intro a
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hSq (r : ℝ) :
      ‖kernelRow K M hK hBound r - kernelRow K M hK hBound a‖ ^ 2 =
        ∫ s, (K r s - K a s) ^ 2 ∂radialMeasure := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [kernelRow_coe K M hK hBound r,
      kernelRow_coe K M hK hBound a,
      Lp.coeFn_sub (kernelRow K M hK hBound r) (kernelRow K M hK hBound a)]
      with s hr ha hd
    simp only [hd, Pi.sub_apply, hr, ha, real_inner_self_eq_norm_sq,
      Real.norm_eq_abs, sq_abs]
  have hIntegral : Continuous (fun r => ∫ s, (K r s - K a s) ^ 2 ∂radialMeasure) := by
    apply continuous_of_dominated (bound := fun _ => (2 * M) ^ 2)
    · intro r
      exact (((hK.comp (measurable_const.prodMk measurable_id)).sub
        (hK.comp (measurable_const.prodMk measurable_id))).pow_const 2).aestronglyMeasurable
    · intro r
      filter_upwards with s
      have h : ‖K r s - K a s‖ ≤ 2 * M := by
        have hn := norm_sub_le (K r s) (K a s)
        linarith [hBound r s, hBound a s]
      rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) h 2
    · exact integrable_const _
    · exact Eventually.of_forall fun s => ((hCont s).sub continuous_const).pow 2
  have hNormSq : Continuous (fun r =>
      ‖kernelRow K M hK hBound r - kernelRow K M hK hBound a‖ ^ 2) := by
    simpa only [hSq] using hIntegral
  have hNorm : Continuous (fun r =>
      ‖kernelRow K M hK hBound r - kernelRow K M hK hBound a‖) := by
    convert Real.continuous_sqrt.comp hNormSq using 1
    funext r
    exact (Real.sqrt_sq (norm_nonneg _)).symm
  simpa only [sub_self, norm_zero] using hNorm.continuousAt.tendsto (x := a)

def sandwichKernel (T : RealRadialL2 →L[ℝ] RealRadialL2) (r s : ℝ) : ℝ :=
  ⟪kernelRow K M hK hBound r, T (kernelRow K M hK hBound s)⟫_ℝ

theorem sandwichKernel_continuous (hCont : ∀ s, Continuous (fun r => K r s))
    (T : RealRadialL2 →L[ℝ] RealRadialL2) :
    Continuous (fun p : ℝ × ℝ => sandwichKernel K M hK hBound T p.1 p.2) := by
  have hR := kernelRow_continuous K M hK hBound hCont
  exact (hR.comp continuous_fst).inner (T.continuous.comp (hR.comp continuous_snd))

theorem sandwichKernel_uniform (T : RealRadialL2 →L[ℝ] RealRadialL2) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ r s, ‖sandwichKernel K M hK hBound T r s‖ ≤ B := by
  obtain ⟨B, hB, hb⟩ := kernelRow_uniform K M hK hBound
  refine ⟨‖T‖ * B ^ 2, by positivity, ?_⟩
  intro r s
  have h := (norm_inner_le_norm (𝕜 := ℝ) (kernelRow K M hK hBound r) _).trans
    (mul_le_mul (hb r) ((T.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (hb s) (norm_nonneg T))) (norm_nonneg _) hB)
  exact h.trans_eq (by ring)

theorem sandwichKernel_pair (hSym : ∀ r s, K r s = K s r)
    (T : RealRadialL2 →L[ℝ] RealRadialL2) (r : ℝ) (f : RealRadialL2) :
    (∫ s, sandwichKernel K M hK hBound T r s * f s ∂radialMeasure) =
      ⟪kernelRow K M hK hBound r, T (kernelOperator K M hK hBound f)⟫_ℝ := by
  let R := kernelRow K M hK hBound
  let G := kernelOperator K M hK hBound
  calc
    _ = ⟪G (T.adjoint (R r)), f⟫_ℝ := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [kernelOperator_coe K M hK hBound (T.adjoint (R r))] with s hs
      change sandwichKernel K M hK hBound T r s * f s =
        ⟪G (T.adjoint (R r)) s, f s⟫_ℝ
      rw [show G (T.adjoint (R r)) s =
        ⟪R s, T.adjoint (R r)⟫_ℝ from
          hs.trans (kernelRow_pair K M hK hBound s _).symm]
      rw [ContinuousLinearMap.adjoint_inner_right, real_inner_comm (R r) (T (R s))]
      change ⟪R r, T (R s)⟫_ℝ * f s = f s * ⟪R r, T (R s)⟫_ℝ
      ring
    _ = ⟪T.adjoint (R r), G f⟫_ℝ :=
      kernelOperator_symmetric K M hK hBound hSym _ _
    _ = _ := ContinuousLinearMap.adjoint_inner_left T (G f) (R r)

theorem sandwichKernel_realization (hSym : ∀ r s, K r s = K s r)
    (T : RealRadialL2 →L[ℝ] RealRadialL2) (f : RealRadialL2) :
    ∀ᵐ r ∂radialMeasure,
      kernelOperator K M hK hBound (T (kernelOperator K M hK hBound f)) r =
        ∫ s, sandwichKernel K M hK hBound T r s * f s ∂radialMeasure := by
  filter_upwards [kernelOperator_coe K M hK hBound
    (T (kernelOperator K M hK hBound f))] with r hr
  rw [sandwichKernel_pair K M hK hBound hSym T r f, kernelRow_pair]
  exact hr

end UV.ExpandedBoundedRadialKernel

namespace UV.ExpandedSpectralHeat
open UV.ExpandedRadialOperator

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem powerHeat_green_comm (b : HilbertBasis ι ℝ H) (e : ι → ℝ)
    (hp : ∀ i, 0 < e i) (G : H →L[ℝ] H) (hG : G.toLinearMap.IsSymmetric)
    (he : ∀ i, G (b i) = e i • b i) (k : ℕ) {t : ℝ} (ht : 0 < t) (x : H) :
    powerHeat b (fun i => (e i)⁻¹) (fun i => (inv_pos.mpr (hp i)).le) k ht (G x) =
      G (powerHeat b (fun i => (e i)⁻¹) (fun i => (inv_pos.mpr (hp i)).le) k ht x) := by
  apply b.repr.injective
  apply lp.ext
  funext i
  rw [powerHeat_repr, green_basis_coeff b e G hG he,
    green_basis_coeff b e G hG he, powerHeat_repr]
  ring

theorem second_powerHeat_green_factor (b : HilbertBasis ι ℝ H) (e : ι → ℝ)
    (hp : ∀ i, 0 < e i) (G : H →L[ℝ] H) (hG : G.toLinearMap.IsSymmetric)
    (he : ∀ i, G (b i) = e i • b i) {t : ℝ} (ht : 0 < t) (x : H) :
    G (powerHeat b (fun i => (e i)⁻¹) (fun i => (inv_pos.mpr (hp i)).le) 2 ht (G x)) =
      spectralHeat b (fun i => (e i)⁻¹) (fun i => (inv_pos.mpr (hp i)).le) t x := by
  apply b.repr.injective
  apply lp.ext
  funext i
  rw [green_basis_coeff b e G hG he, powerHeat_repr,
    green_basis_coeff b e G hG he, spectralHeat_repr, heatCoefficient_of_nonneg _ ht.le]
  simp only [RCLike.ofReal_real_eq_id, id_eq]
  field_simp [(hp i).ne']

theorem first_powerHeat_green_tail (b : HilbertBasis ι ℝ H) (e : ι → ℝ)
    (hp : ∀ i, 0 < e i) (G : H →L[ℝ] H) (hG : G.toLinearMap.IsSymmetric)
    (he : ∀ i, G (b i) = e i • b i) {t : ℝ} (ht : 0 < t) (x : H) :
    G (powerHeat b (fun i => (e i)⁻¹) (fun i => (inv_pos.mpr (hp i)).le) 1 ht (G x)) =
      G (spectralHeat b (fun i => (e i)⁻¹) (fun i => (inv_pos.mpr (hp i)).le) t x) := by
  rw [powerHeat_green_comm b e hp G hG he, green_powerHeat_one b e hp G hG he]

end UV.ExpandedSpectralHeat

end
end

/-! ## ExpandedSpectralHeatContinuity -/
section

/-! Joint strong continuity of the positive-time spectral multipliers.
Locally in time, every unbounded spectral power is absorbed into one
fixed bounded multiplier. Literal Green rows then give a jointly
continuous heat kernel, including the time parameter. -/

noncomputable section
open Set Filter MeasureTheory Real
open UV.ExpandedRadialOperator
open scoped InnerProductSpace Topology

namespace UV.ExpandedSpectralHeat

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem powerHeat_split (b : HilbertBasis ι ℝ H) (rate : ι → ℝ)
    (hrate : ∀ i, 0 ≤ rate i) (k : ℕ) {s t : ℝ}
    (hs : 0 < s) (ht : 0 < t) (hst : s ≤ t) (x : H) :
    powerHeat b rate hrate k ht x =
      powerHeat b rate hrate k hs (spectralHeat b rate hrate (t - s) x) := by
  apply b.repr.injective
  apply lp.ext
  funext i
  rw [powerHeat_repr, powerHeat_repr, spectralHeat_repr,
    heatCoefficient_of_nonneg _ (sub_nonneg.mpr hst)]
  simp only [RCLike.ofReal_real_eq_id, id_eq]
  rw [show -(t * rate i) = -(s * rate i) + -((t - s) * rate i) by ring,
    Real.exp_add]
  ring

theorem powerHeat_continuous_apply {X : Type*} [TopologicalSpace X]
    (b : HilbertBasis ι ℝ H) (rate : ι → ℝ) (hrate : ∀ i, 0 ≤ rate i) (k : ℕ)
    (time : X → Ioi (0 : ℝ)) (htime : Continuous time) (v : X → H) (hv : Continuous v) :
    Continuous (fun x => powerHeat b rate hrate k (time x).property (v x)) := by
  apply continuous_iff_continuousAt.mpr
  intro a
  let s : ℝ := (time a : ℝ) / 2
  have hs : 0 < s := div_pos (time a).property (by norm_num)
  have htimea : (0 : ℝ) < (time a : ℝ) := (time a).property
  have hsa : s < (time a : ℝ) := by dsimp only [s]; linarith
  have hnear : ∀ᶠ x in 𝓝 a, s < (time x : ℝ) :=
    ((continuous_subtype_val.comp htime).continuousAt (x := a)).tendsto.eventually
      (Ioi_mem_nhds hsa)
  have hbase : Continuous (fun x =>
      powerHeat b rate hrate k hs
        (spectralHeat b rate hrate ((time x : ℝ) - s) (v x))) :=
    (powerHeat b rate hrate k hs).continuous.comp
      (spectralHeat_continuous_apply b rate hrate (fun x => (time x : ℝ) - s)
        ((continuous_subtype_val.comp htime).sub continuous_const) v hv)
  apply hbase.continuousAt.congr
  filter_upwards [hnear] with x hx
  exact (powerHeat_split b rate hrate k hs (time x).property hx.le (v x)).symm

theorem powerHeat_continuous (b : HilbertBasis ι ℝ H) (rate : ι → ℝ)
    (hrate : ∀ i, 0 ≤ rate i) (k : ℕ) (x : H) :
    Continuous (fun t : Ioi (0 : ℝ) => powerHeat b rate hrate k t.property x) :=
  powerHeat_continuous_apply b rate hrate k id continuous_id (fun _ => x) continuous_const

end UV.ExpandedSpectralHeat

namespace UV.ExpandedBoundedRadialKernel
open UV.CollarEigenmode UV.ExpandedSpectralHeat

theorem sandwichPowerKernel_continuous {ι : Type*}
    (K : ℝ → ℝ → ℝ) (M : ℝ)
    (hK : Measurable (fun p : ℝ × ℝ => K p.1 p.2))
    (hBound : ∀ r s, ‖K r s‖ ≤ M)
    (hCont : ∀ s, Continuous (fun r => K r s))
    (b : HilbertBasis ι ℝ RealRadialL2) (rate : ι → ℝ)
    (hrate : ∀ i, 0 ≤ rate i) (k : ℕ) :
    Continuous (fun p : Ioi (0 : ℝ) × (ℝ × ℝ) =>
      sandwichKernel K M hK hBound (powerHeat b rate hrate k p.1.property) p.2.1 p.2.2) := by
  have hR := kernelRow_continuous K M hK hBound hCont
  have hinput : Continuous (fun p : Ioi (0 : ℝ) × (ℝ × ℝ) =>
      kernelRow K M hK hBound p.2.2) := hR.comp (continuous_snd.comp continuous_snd)
  have hpower := powerHeat_continuous_apply b rate hrate k
    (fun p : Ioi (0 : ℝ) × (ℝ × ℝ) => p.1) continuous_fst _ hinput
  exact (hR.comp (continuous_fst.comp continuous_snd)).inner hpower

end UV.ExpandedBoundedRadialKernel

end
end

/-! ## ExpandedRadialPositiveIntegral -/
section

/-! Self-duality of the actual nonnegative radial L² cone and its
preservation under Bochner integration. This supplies positivity of
finite-duration heat integrals without assuming a pointwise heat kernel
or exchanging an L² representative with an integral. -/

noncomputable section

open Set Filter MeasureTheory
open UV.CollarEigenmode
open UV.ContinueCollarHSIdentity (radialMeasure)
open scoped InnerProductSpace

namespace UV.ExpandedRadialOperator

theorem nonnegativeRadial_iff_inner (f : RealRadialL2) :
    nonnegativeRadial f ↔
      ∀ g : RealRadialL2, nonnegativeRadial g → 0 ≤ ⟪g, f⟫_ℝ := by
  constructor
  · intro hf g hg
    rw [L2.inner_def]
    apply integral_nonneg_of_ae
    filter_upwards [hf, hg] with r hfr hgr
    exact mul_nonneg hfr hgr
  · intro h
    let g := Lp.negPart f
    have hg : nonnegativeRadial g := by
      filter_upwards [Lp.coeFn_negPart_eq_max f] with r hr
      change 0 ≤ Lp.negPart f r
      rw [hr]
      exact le_max_right _ _
    have hpair : ⟪g, f⟫_ℝ = -‖g‖ ^ 2 := by
      calc
        _ = -⟪g, g⟫_ℝ := by
          rw [L2.inner_def, L2.inner_def, ← integral_neg]
          apply integral_congr_ae
          filter_upwards [Lp.coeFn_negPart_eq_max f] with r hr
          change f r * g r = -(g r * g r)
          change Lp.negPart f r = max (-f r) 0 at hr
          change f r * Lp.negPart f r = -(Lp.negPart f r * Lp.negPart f r)
          rw [hr]
          by_cases hf : f r ≤ 0
          · rw [max_eq_left (neg_nonneg.mpr hf)]
            ring
          · rw [max_eq_right (neg_nonpos.mpr (le_of_not_ge hf))]
            ring
        _ = _ := by rw [real_inner_self_eq_norm_sq]
    have hnorm : ‖g‖ = 0 := by
      have hn := h g hg
      rw [hpair] at hn
      nlinarith [norm_nonneg g]
    have hz : g = 0 := norm_eq_zero.mp hnorm
    have hmax : ∀ᵐ r ∂radialMeasure, max (-f r) 0 = 0 := by
      filter_upwards [Lp.coeFn_negPart_eq_max f,
        (Lp.coeFn_zero ℝ 2 radialMeasure)]
        with r hr hzero
      change g r = max (-f r) 0 at hr
      rw [hz, hzero] at hr
      exact hr.symm
    filter_upwards [hmax] with r hr
    have hn : -f r ≤ 0 := (le_max_left (-f r) 0).trans_eq hr
    linarith

theorem nonnegativeRadial_integral {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (f : X → RealRadialL2) (hf : Integrable f μ)
    (hn : ∀ᵐ x ∂μ, nonnegativeRadial (f x)) :
    nonnegativeRadial (∫ x, f x ∂μ) := by
  rw [nonnegativeRadial_iff_inner]
  intro g hg
  have hmap := (innerSL ℝ g).integral_comp_comm hf
  change (∫ x, ⟪g, f x⟫_ℝ ∂μ) = ⟪g, ∫ x, f x ∂μ⟫_ℝ at hmap
  rw [← hmap]
  apply integral_nonneg_of_ae
  filter_upwards [hn] with x hx
  exact (nonnegativeRadial_iff_inner (f x)).mp hx g hg

end UV.ExpandedRadialOperator

namespace UV.ExpandedPositiveRadialKernel
open UV.ExpandedRadialOperator

theorem continuous_kernel_response_separate (K : ℝ → ℝ → ℝ)
    (hR : ∀ s, Continuous (fun r => K r s)) (hS : ∀ r, Continuous (K r))
    (M : ℝ) (hM : ∀ r s, ‖K r s‖ ≤ M)
    (f : ℝ → ℝ) (hf : Continuous f) :
    Continuous (fun r => ∫ s, K r s * f s ∂radialMeasure) := by
  apply continuous_of_dominated (bound := fun s => M * ‖f s‖)
  · intro r
    exact ((hS r).mul hf).aestronglyMeasurable
  · intro r
    filter_upwards with s
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hM r s) (norm_nonneg _)
  · exact (hf.norm.integrableOn_Icc.mono_set Ioc_subset_Icc_self).const_mul M
  · exact Eventually.of_forall fun s => (hR s).mul continuous_const

/-- Separate continuity is sufficient for the two upgrades from
almost-everywhere positivity. This applies to a literal Green kernel
minus a continuous spectral tail without a Mercer expansion. -/
theorem continuous_kernel_nonnegative_separate
    (T : RealRadialL2 →L[ℝ] RealRadialL2)
    (hT : ∀ f : RealRadialL2, nonnegativeRadial f → nonnegativeRadial (T f))
    (K : ℝ → ℝ → ℝ)
    (hR : ∀ s, Continuous (fun r => K r s)) (hS : ∀ r, Continuous (K r))
    (M : ℝ) (hM : ∀ r s, ‖K r s‖ ≤ M)
    (hrep : ∀ f : RealRadialL2, ∀ᵐ r ∂radialMeasure,
      T f r = ∫ s, K r s * f s ∂radialMeasure) :
    ∀ r ∈ Ioc (0 : ℝ) 1, ∀ s ∈ Ioc (0 : ℝ) 1, 0 ≤ K r s := by
  intro r hr
  let f : ℝ → ℝ := fun s => max (-K r s) 0
  have hf : Continuous f := (hS r).neg.max continuous_const
  have hf0 : ∀ s, 0 ≤ f s := fun s => le_max_right _ _
  have hnon : nonnegativeRadial (regularRadial f hf) := by
    filter_upwards [regularRadial_coe f hf] with s hs
    rw [hs]
    exact hf0 s
  have hresponse : ∀ x ∈ Ioc (0 : ℝ) 1,
      0 ≤ ∫ s, K x s * f s ∂radialMeasure := by
    apply continuous_nonnegative_of_ae _
      (continuous_kernel_response_separate K hR hS M hM f hf)
    filter_upwards [hT _ hnon, hrep (regularRadial f hf)] with x hn hx
    have heq : (∫ s, K x s * regularRadial f hf s ∂radialMeasure) =
        ∫ s, K x s * f s ∂radialMeasure := by
      apply integral_congr_ae
      filter_upwards [regularRadial_coe f hf] with s hs
      rw [hs]
    rwa [hx, heq] at hn
  have hprod (s : ℝ) : K r s * f s = -(f s) ^ 2 := by
    dsimp only [f]
    by_cases hk : K r s ≤ 0
    · rw [max_eq_left (neg_nonneg.mpr hk)]
      ring
    · rw [max_eq_right (neg_nonpos.mpr (le_of_not_ge hk))]
      ring
  have hpair : (∫ s, K r s * f s ∂radialMeasure) =
      -∫ s, (f s) ^ 2 ∂radialMeasure := by
    simp_rw [hprod]
    rw [integral_neg]
  have hzero : (∫ s, (f s) ^ 2 ∂radialMeasure) = 0 := by
    have hn := hresponse r hr
    rw [hpair] at hn
    exact le_antisymm (by linarith) (integral_nonneg fun s => sq_nonneg _)
  have hfi : Integrable (fun s => (f s) ^ 2) radialMeasure :=
    (hf.pow 2).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hsquare := (integral_eq_zero_iff_of_nonneg_ae
    (Eventually.of_forall fun s => sq_nonneg (f s)) hfi).mp hzero
  have hfeq : f =ᵐ[radialMeasure] 0 := by
    filter_upwards [hsquare] with s hs
    exact pow_eq_zero (show (f s) ^ 2 = 0 from hs)
  have hpoint := Measure.eqOn_of_ae_eq hfeq hf.continuousOn continuousOn_const
    (Ioc_subset_closure_interior (0 : ℝ) 1)
  intro s hs
  have hle : -K r s ≤ 0 := (le_max_left (-K r s) 0).trans_eq (hpoint hs)
  linarith

end UV.ExpandedPositiveRadialKernel

end
end

/-! ## ExpandedSpectralHeatTimeIntegral -/
section

/-! Positive-time integrals of actual bounded spectral multipliers.
The second power has the integrable norm majorant 2/t² away from zero.
Its integral is the first power, as proved coefficient by coefficient
in the genuine Hilbert basis. Pairing actual Green rows therefore gives
a pointwise long-time integral identity for the heat kernel. -/

noncomputable section
open Set Filter MeasureTheory Real
open UV.ExpandedRadialOperator
open scoped InnerProductSpace Topology

namespace UV.ExpandedSpectralHeat

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def powerHeatFunction (b : HilbertBasis ι ℝ H) (rate : ι → ℝ)
    (hrate : ∀ i, 0 ≤ rate i) (k : ℕ) (t : ℝ) (x : H) : H :=
  if ht : 0 < t then powerHeat b rate hrate k ht x else 0

theorem powerHeatFunction_continuousOn (b : HilbertBasis ι ℝ H) (rate : ι → ℝ)
    (hrate : ∀ i, 0 ≤ rate i) (k : ℕ) (x : H) :
    ContinuousOn (fun t => powerHeatFunction b rate hrate k t x) (Ioi 0) := by
  rw [continuousOn_iff_continuous_restrict]
  change Continuous (fun t : Ioi (0 : ℝ) => powerHeatFunction b rate hrate k t x)
  convert powerHeat_continuous b rate hrate k x using 1
  ext t
  exact dif_pos t.property

theorem second_powerHeat_integrable_tail (b : HilbertBasis ι ℝ H) (rate : ι → ℝ)
    (hrate : ∀ i, 0 ≤ rate i) {T : ℝ} (hT : 0 < T) (x : H) :
    IntegrableOn (fun t => powerHeatFunction b rate hrate 2 t x) (Ioi T) := by
  have hMajor : IntegrableOn (fun t : ℝ => (2 * ‖x‖) * t ^ (-2 : ℝ)) (Ioi T) :=
    (integrableOn_Ioi_rpow_of_lt (a := (-2 : ℝ)) (by norm_num) hT).const_mul _
  apply hMajor.mono' (((powerHeatFunction_continuousOn b rate hrate 2 x).mono
    (fun _ ht => hT.trans ht)).aestronglyMeasurable measurableSet_Ioi)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht0 : 0 < t := hT.trans ht
  rw [powerHeatFunction, dif_pos ht0]
  have hb := powerHeat_bound b rate hrate 2 ht0 x
  norm_num [Nat.factorial] at hb
  apply hb.trans_eq
  rw [Real.rpow_neg ht0.le, Real.rpow_two]
  ring

section Complete
variable [CompleteSpace H]

theorem second_powerHeat_integral_tail (b : HilbertBasis ι ℝ H) (rate : ι → ℝ)
    (hrate : ∀ i, 0 < rate i) {T : ℝ} (hT : 0 < T) (x : H) :
    (∫ t : ℝ in Ioi T,
      powerHeatFunction b rate (fun i => (hrate i).le) 2 t x) =
        powerHeat b rate (fun i => (hrate i).le) 1 hT x := by
  have hInt := second_powerHeat_integrable_tail b rate (fun i => (hrate i).le) hT x
  apply b.repr.injective
  apply lp.ext
  funext i
  rw [powerHeat_repr, pow_one]
  have hmap := (innerSL ℝ (b i)).integral_comp_comm hInt
  change (∫ t : ℝ in Ioi T,
    ⟪b i, powerHeatFunction b rate (fun j => (hrate j).le) 2 t x⟫_ℝ) =
    ⟪b i, ∫ t : ℝ in Ioi T,
      powerHeatFunction b rate (fun j => (hrate j).le) 2 t x⟫_ℝ at hmap
  rw [b.repr_apply_apply, ← hmap]
  calc
    _ = ∫ t : ℝ in Ioi T,
        (rate i) ^ 2 * (exp (-(t * rate i)) * b.repr x i) := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [powerHeatFunction, dif_pos (hT.trans ht), ← b.repr_apply_apply, powerHeat_repr]
      ring
    _ = (rate i) ^ 2 * ((exp (-(T * rate i)) / rate i) * b.repr x i) := by
      rw [integral_const_mul, integral_mul_const]
      have hs := integral_exp_mul_Ioi (neg_neg_of_pos (hrate i)) T
      have hs' : (∫ t : ℝ in Ioi T, exp (-(t * rate i))) =
          exp (-(T * rate i)) / rate i := by
        simpa only [neg_mul, mul_comm (rate i), neg_div_neg_eq] using hs
      rw [hs']
    _ = _ := by
      field_simp [(hrate i).ne']

theorem second_powerHeat_pair_integral_tail (b : HilbertBasis ι ℝ H) (rate : ι → ℝ)
    (hrate : ∀ i, 0 < rate i) {T : ℝ} (hT : 0 < T) (x y : H) :
    (∫ t : ℝ in Ioi T,
      ⟪x, powerHeatFunction b rate (fun i => (hrate i).le) 2 t y⟫_ℝ) =
        ⟪x, powerHeat b rate (fun i => (hrate i).le) 1 hT y⟫_ℝ := by
  have hInt := second_powerHeat_integrable_tail b rate (fun i => (hrate i).le) hT y
  have hmap := (innerSL ℝ x).integral_comp_comm hInt
  change (∫ t : ℝ in Ioi T,
    ⟪x, powerHeatFunction b rate (fun i => (hrate i).le) 2 t y⟫_ℝ) =
    ⟪x, ∫ t : ℝ in Ioi T,
      powerHeatFunction b rate (fun i => (hrate i).le) 2 t y⟫_ℝ at hmap
  rw [second_powerHeat_integral_tail b rate hrate hT y] at hmap
  exact hmap

theorem spectralHeat_integral_initial (b : HilbertBasis ι ℝ H) (e : ι → ℝ)
    (hp : ∀ i, 0 < e i) (G : H →L[ℝ] H) (hG : G.toLinearMap.IsSymmetric)
    (he : ∀ i, G (b i) = e i • b i) {T : ℝ} (hT : 0 ≤ T) (x : H) :
    (∫ t : ℝ in Ioc 0 T,
      spectralHeat b (fun i => (e i)⁻¹) (fun i => (inv_pos.mpr (hp i)).le) t x) =
      G x - G (spectralHeat b (fun i => (e i)⁻¹)
        (fun i => (inv_pos.mpr (hp i)).le) T x) := by
  obtain ⟨hρ, hgap⟩ := green_spectral_gap b e hp G he
  have hInt := spectralHeat_integrable b (fun i => (e i)⁻¹)
    (fun i => (inv_pos.mpr (hp i)).le) hρ hgap x
  have hs : Ioi (0 : ℝ) \ Ioi T = Ioc 0 T := by
    ext t
    simp only [Set.mem_diff, mem_Ioi, mem_Ioc, not_lt]
  rw [← hs, integral_diff measurableSet_Ioi hInt (fun _ ht => hT.trans_lt ht),
    spectralHeat_integral_green b e hp G hG he,
    spectralHeat_integral_tail b e hp G hG he hT]

end Complete
end UV.ExpandedSpectralHeat

end
end

/-! ## ExpandedPositiveHeatGreen -/
section

/-! Actual positive spectral heat kernels and their finite-duration
Green remainders. The input consists of a bounded continuous literal
Green kernel, its genuine positive orthonormal eigenbasis, and the
independently proved heat cone preservation. No time-integral kernel
identity, diagonal expansion, or finite-duration comparison is an input.
-/

noncomputable section
open Set Filter MeasureTheory Real
open UV.CollarEigenmode UV.ExpandedRadialOperator
open UV.ExpandedSpectralHeat UV.ExpandedBoundedRadialKernel
open UV.ExpandedPositiveRadialKernel
open UV.ContinueCollarHSIdentity (radialMeasure)
open scoped InnerProductSpace Topology

namespace UV.ExpandedPositiveHeatGreen

structure RadialHeatData (ι : Type*) where
  kernel : ℝ → ℝ → ℝ
  bound : ℝ
  measurable : Measurable (fun p : ℝ × ℝ => kernel p.1 p.2)
  bounded : ∀ r s, ‖kernel r s‖ ≤ bound
  continuous_left : ∀ s, Continuous (fun r => kernel r s)
  symmetric : ∀ r s, kernel r s = kernel s r
  basis : HilbertBasis ι ℝ RealRadialL2
  eigenvalue : ι → ℝ
  eigenvalue_pos : ∀ i, 0 < eigenvalue i
  eigenvector : ∀ i, kernelOperator kernel bound measurable bounded (basis i) =
    eigenvalue i • basis i
  heat_positive : ∀ (t : ℝ), 0 ≤ t → ∀ f : RealRadialL2, nonnegativeRadial f →
    nonnegativeRadial (spectralHeat basis (fun i => (eigenvalue i)⁻¹)
      (fun i => (inv_pos.mpr (eigenvalue_pos i)).le) t f)

namespace RadialHeatData
variable {ι : Type*} (d : RadialHeatData ι)

def green : RealRadialL2 →L[ℝ] RealRadialL2 :=
  kernelOperator d.kernel d.bound d.measurable d.bounded

def row (r : ℝ) : RealRadialL2 :=
  kernelRow d.kernel d.bound d.measurable d.bounded r

def heat (t : ℝ) : RealRadialL2 →L[ℝ] RealRadialL2 :=
  spectralHeat d.basis (fun i => (d.eigenvalue i)⁻¹)
    (fun i => (inv_pos.mpr (d.eigenvalue_pos i)).le) t

def heatKernel (t r s : ℝ) : ℝ :=
  ⟪d.row r, powerHeatFunction d.basis (fun i => (d.eigenvalue i)⁻¹)
    (fun i => (inv_pos.mpr (d.eigenvalue_pos i)).le) 2 t (d.row s)⟫_ℝ

def tailKernel {T : ℝ} (hT : 0 < T) (r s : ℝ) : ℝ :=
  sandwichKernel d.kernel d.bound d.measurable d.bounded
    (powerHeat d.basis (fun i => (d.eigenvalue i)⁻¹)
      (fun i => (inv_pos.mpr (d.eigenvalue_pos i)).le) 1 hT) r s

def initialKernel {T : ℝ} (hT : 0 < T) (r s : ℝ) : ℝ :=
  d.kernel r s - d.tailKernel hT r s

theorem green_symmetric : d.green.toLinearMap.IsSymmetric :=
  kernelOperator_symmetric d.kernel d.bound d.measurable d.bounded d.symmetric

theorem kernel_continuous_right (r : ℝ) : Continuous (d.kernel r) :=
  (d.continuous_left r).congr (fun s => d.symmetric s r)

theorem heat_integrable (f : RealRadialL2) :
    IntegrableOn (fun t => d.heat t f) (Ioi 0) := by
  obtain ⟨hρ, hgap⟩ := green_spectral_gap d.basis d.eigenvalue d.eigenvalue_pos
    d.green d.eigenvector
  exact spectralHeat_integrable d.basis _ _ hρ hgap f

theorem heatKernel_continuous {t : ℝ} (ht : 0 < t) :
    Continuous (fun p : ℝ × ℝ => d.heatKernel t p.1 p.2) := by
  simpa only [heatKernel, powerHeatFunction, dif_pos ht, row, sandwichKernel] using
    sandwichKernel_continuous d.kernel d.bound d.measurable d.bounded
      d.continuous_left (powerHeat d.basis (fun i => (d.eigenvalue i)⁻¹)
        (fun i => (inv_pos.mpr (d.eigenvalue_pos i)).le) 2 ht)

theorem heatKernel_uniform {t : ℝ} (ht : 0 < t) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ r s, ‖d.heatKernel t r s‖ ≤ B := by
  simpa only [heatKernel, powerHeatFunction, dif_pos ht, row, sandwichKernel] using
    sandwichKernel_uniform d.kernel d.bound d.measurable d.bounded
      (powerHeat d.basis (fun i => (d.eigenvalue i)⁻¹)
        (fun i => (inv_pos.mpr (d.eigenvalue_pos i)).le) 2 ht)

theorem heatKernel_realization {t : ℝ} (ht : 0 < t) (f : RealRadialL2) :
    ∀ᵐ r ∂radialMeasure, d.heat t f r =
      ∫ s, d.heatKernel t r s * f s ∂radialMeasure := by
  let P := powerHeat d.basis (fun i => (d.eigenvalue i)⁻¹)
    (fun i => (inv_pos.mpr (d.eigenvalue_pos i)).le) 2 ht
  have h := sandwichKernel_realization d.kernel d.bound d.measurable d.bounded
    d.symmetric P f
  change (∀ᵐ r ∂radialMeasure, d.green (P (d.green f)) r = _) at h
  have hfactor := second_powerHeat_green_factor d.basis d.eigenvalue d.eigenvalue_pos
    d.green d.green_symmetric d.eigenvector ht f
  change d.green (P (d.green f)) = d.heat t f at hfactor
  rw [hfactor] at h
  simpa only [heatKernel, powerHeatFunction, dif_pos ht, row, sandwichKernel, P] using h

theorem heatKernel_nonnegative {t : ℝ} (ht : 0 < t) :
    ∀ r ∈ Ioc (0 : ℝ) 1, ∀ s ∈ Ioc (0 : ℝ) 1, 0 ≤ d.heatKernel t r s := by
  obtain ⟨B, _, hB⟩ := d.heatKernel_uniform ht
  exact continuous_kernel_nonnegative (d.heat t) (d.heat_positive t ht.le)
    (d.heatKernel t) (d.heatKernel_continuous ht) B hB (d.heatKernel_realization ht)

theorem tailKernel_continuous {T : ℝ} (hT : 0 < T) :
    Continuous (fun p : ℝ × ℝ => d.tailKernel hT p.1 p.2) :=
  sandwichKernel_continuous d.kernel d.bound d.measurable d.bounded
    d.continuous_left (powerHeat d.basis (fun i => (d.eigenvalue i)⁻¹)
      (fun i => (inv_pos.mpr (d.eigenvalue_pos i)).le) 1 hT)

theorem tailKernel_uniform {T : ℝ} (hT : 0 < T) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ r s, ‖d.tailKernel hT r s‖ ≤ B :=
  sandwichKernel_uniform d.kernel d.bound d.measurable d.bounded
    (powerHeat d.basis (fun i => (d.eigenvalue i)⁻¹)
      (fun i => (inv_pos.mpr (d.eigenvalue_pos i)).le) 1 hT)

theorem tailKernel_realization {T : ℝ} (hT : 0 < T) (f : RealRadialL2) :
    ∀ᵐ r ∂radialMeasure, d.green (d.heat T f) r =
      ∫ s, d.tailKernel hT r s * f s ∂radialMeasure := by
  let P := powerHeat d.basis (fun i => (d.eigenvalue i)⁻¹)
    (fun i => (inv_pos.mpr (d.eigenvalue_pos i)).le) 1 hT
  have h := sandwichKernel_realization d.kernel d.bound d.measurable d.bounded
    d.symmetric P f
  change (∀ᵐ r ∂radialMeasure, d.green (P (d.green f)) r = _) at h
  have hfactor := first_powerHeat_green_tail d.basis d.eigenvalue d.eigenvalue_pos
    d.green d.green_symmetric d.eigenvector hT f
  change d.green (P (d.green f)) = d.green (d.heat T f) at hfactor
  rw [hfactor] at h
  exact h

theorem heatKernel_integral_tail {T : ℝ} (hT : 0 < T) (r s : ℝ) :
    (∫ t : ℝ in Ioi T, d.heatKernel t r s) = d.tailKernel hT r s :=
  second_powerHeat_pair_integral_tail d.basis (fun i => (d.eigenvalue i)⁻¹)
    (fun i => inv_pos.mpr (d.eigenvalue_pos i)) hT (d.row r) (d.row s)

theorem tail_operator_nonnegative {T : ℝ} (hT : 0 < T)
    (f : RealRadialL2) (hf : nonnegativeRadial f) :
    nonnegativeRadial (d.green (d.heat T f)) := by
  have hi : IntegrableOn (fun t => d.heat t f) (Ioi T) :=
    (d.heat_integrable f).mono_set (fun _ ht => hT.trans ht)
  have hpos : nonnegativeRadial (∫ t : ℝ in Ioi T, d.heat t f) := by
    apply nonnegativeRadial_integral _ _ hi
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact d.heat_positive t (hT.trans ht).le f hf
  have heq := spectralHeat_integral_tail d.basis d.eigenvalue d.eigenvalue_pos
    d.green d.green_symmetric d.eigenvector hT.le f
  change (∫ t : ℝ in Ioi T, d.heat t f) = d.green (d.heat T f) at heq
  rwa [heq] at hpos

theorem initial_operator_nonnegative {T : ℝ} (hT : 0 < T)
    (f : RealRadialL2) (hf : nonnegativeRadial f) :
    nonnegativeRadial (d.green f - d.green (d.heat T f)) := by
  have hi : IntegrableOn (fun t => d.heat t f) (Ioc 0 T) :=
    (d.heat_integrable f).mono_set (fun _ ht => ht.1)
  have hpos : nonnegativeRadial (∫ t : ℝ in Ioc 0 T, d.heat t f) := by
    apply nonnegativeRadial_integral _ _ hi
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact d.heat_positive t ht.1.le f hf
  have heq := spectralHeat_integral_initial d.basis d.eigenvalue d.eigenvalue_pos
    d.green d.green_symmetric d.eigenvector hT.le f
  change (∫ t : ℝ in Ioc 0 T, d.heat t f) = d.green f - d.green (d.heat T f) at heq
  rwa [heq] at hpos

theorem tailKernel_nonnegative {T : ℝ} (hT : 0 < T) :
    ∀ r ∈ Ioc (0 : ℝ) 1, ∀ s ∈ Ioc (0 : ℝ) 1, 0 ≤ d.tailKernel hT r s := by
  obtain ⟨B, _, hB⟩ := d.tailKernel_uniform hT
  exact continuous_kernel_nonnegative (d.green.comp (d.heat T))
    (d.tail_operator_nonnegative hT) (d.tailKernel hT) (d.tailKernel_continuous hT)
    B hB (d.tailKernel_realization hT)

theorem initialKernel_realization {T : ℝ} (hT : 0 < T) (f : RealRadialL2) :
    ∀ᵐ r ∂radialMeasure, (d.green f - d.green (d.heat T f)) r =
      ∫ s, d.initialKernel hT r s * f s ∂radialMeasure := by
  obtain ⟨B, _, hB⟩ := d.tailKernel_uniform hT
  have hf : Integrable (fun s => f s) radialMeasure := (Lp.memLp f).integrable (by norm_num)
  filter_upwards [kernelOperator_coe d.kernel d.bound d.measurable d.bounded f,
    d.tailKernel_realization hT f, Lp.coeFn_sub (d.green f) (d.green (d.heat T f))]
    with r hg ht hs
  change d.green f r = _ at hg
  rw [hs, Pi.sub_apply, hg, ht]
  simp only [initialKernel, sub_mul]
  exact (integral_sub
    (hf.bdd_mul (d.kernel_continuous_right r).aestronglyMeasurable ⟨d.bound, d.bounded r⟩)
    (hf.bdd_mul ((d.tailKernel_continuous hT).comp
      (continuous_const.prodMk continuous_id)).aestronglyMeasurable ⟨B, hB r⟩)).symm

private theorem initialKernel_continuous_left_aux {T : ℝ} (hT : 0 < T) (s : ℝ) :
    Continuous (fun r => d.initialKernel hT r s) := by
  have hpair : Continuous (fun r : ℝ => (r, s)) := continuous_id.prodMk continuous_const
  have htail := (d.tailKernel_continuous hT).comp hpair
  have hsub := (d.continuous_left s).sub htail
  simpa only [initialKernel, Function.comp_def] using hsub

private theorem initialKernel_continuous_right_aux {T : ℝ} (hT : 0 < T) (r : ℝ) :
    Continuous (d.initialKernel hT r) := by
  have hpair : Continuous (fun s : ℝ => (r, s)) := continuous_const.prodMk continuous_id
  have htail := (d.tailKernel_continuous hT).comp hpair
  have hsub := (d.kernel_continuous_right r).sub htail
  simpa only [initialKernel, Function.comp_def] using hsub

theorem initialKernel_nonnegative {T : ℝ} (hT : 0 < T) :
    ∀ r ∈ Ioc (0 : ℝ) 1, ∀ s ∈ Ioc (0 : ℝ) 1, 0 ≤ d.initialKernel hT r s := by
  obtain ⟨B, _, hB⟩ := d.tailKernel_uniform hT
  let A : RealRadialL2 →L[ℝ] RealRadialL2 := d.green - d.green.comp (d.heat T)
  have hA : ∀ f : RealRadialL2, nonnegativeRadial f → nonnegativeRadial (A f) := by
    intro f hf
    change nonnegativeRadial ((d.green - d.green.comp (d.heat T)) f)
    rw [ContinuousLinearMap.sub_apply, ContinuousLinearMap.comp_apply]
    exact d.initial_operator_nonnegative hT f hf
  have hrep : ∀ f : RealRadialL2, ∀ᵐ r ∂radialMeasure,
      A f r = ∫ s, d.initialKernel hT r s * f s ∂radialMeasure := by
    intro f
    change ∀ᵐ r ∂radialMeasure,
      ((d.green - d.green.comp (d.heat T)) f) r = _
    rw [ContinuousLinearMap.sub_apply, ContinuousLinearMap.comp_apply]
    exact d.initialKernel_realization hT f
  have hM (r s : ℝ) : ‖d.initialKernel hT r s‖ ≤ d.bound + B := by
    exact (norm_sub_le _ _).trans (add_le_add (d.bounded r s) (hB r s))
  exact continuous_kernel_nonnegative_separate A hA (d.initialKernel hT)
    (d.initialKernel_continuous_left_aux hT) (d.initialKernel_continuous_right_aux hT)
    (d.bound + B) hM hrep

theorem initialKernel_bounds {T : ℝ} (hT : 0 < T)
    {r s : ℝ} (hr : r ∈ Ioc (0 : ℝ) 1) (hs : s ∈ Ioc (0 : ℝ) 1) :
    0 ≤ d.initialKernel hT r s ∧ d.initialKernel hT r s ≤ d.kernel r s :=
  ⟨d.initialKernel_nonnegative hT r hr s hs,
    sub_le_self _ (d.tailKernel_nonnegative hT r hr s hs)⟩

theorem tailKernel_bounds {T : ℝ} (hT : 0 < T)
    {r s : ℝ} (hr : r ∈ Ioc (0 : ℝ) 1) (hs : s ∈ Ioc (0 : ℝ) 1) :
    0 ≤ d.tailKernel hT r s ∧ d.tailKernel hT r s ≤ d.kernel r s := by
  refine ⟨d.tailKernel_nonnegative hT r hr s hs, ?_⟩
  exact sub_nonneg.mp (d.initialKernel_nonnegative hT r hr s hs)

end RadialHeatData
end UV.ExpandedPositiveHeatGreen

end
end

/-! ## ExpandedNeutralHeatConstruction -/
section

/-! The actual neutral heat semigroup preserves the nonnegative L² cone.
Its kernel is constructed from literal Green rows, and its long-time
Green tail has quadratic decay at each radial endpoint. -/

noncomputable section
open Set Filter MeasureTheory Real
open UV.CollarEigenmode UV.ExpandedNormalWord UV.ExpandedRadialOperator
open UV.ExpandedSpectralHeat UV.ExpandedBoundedRadialKernel
open UV.ContinueCollarHSIdentity (radialMeasure)
open scoped InnerProductSpace Topology

namespace UV.ExpandedNeutralRadial

def neutralRealResolvent {ι : Type*}
    (b : HilbertBasis ι ℝ RealRadialL2) (e : ι → ℝ)
    (he : ∀ i, neutralGreenOperator (b i) = e i • b i) (t : ℝ) :
    RealRadialL2 →L[ℝ] RealRadialL2 :=
  spectralResolvent b (fun i => (e i)⁻¹)
    (fun i => (inv_pos.mpr (neutralGreen_eigenvalue_pos (b.orthonormal.ne_zero i) (he i))).le) t

theorem neutralRealResolvent_green_identity {ι : Type*}
    (b : HilbertBasis ι ℝ RealRadialL2) (e : ι → ℝ)
    (he : ∀ i, neutralGreenOperator (b i) = e i • b i) {t : ℝ} (ht : 0 < t)
    (f : RealRadialL2) :
    neutralGreenOperator (t⁻¹ • (f - neutralRealResolvent b e he t f)) =
      neutralRealResolvent b e he t f :=
  spectralResolvent_green_identity neutralGreenOperator neutralGreenOperator_symmetric b e
    (fun i => neutralGreen_eigenvalue_pos (b.orthonormal.ne_zero i) (he i)) he ht f

theorem neutralRealResolvent_continuous_nonnegative {ι : Type*}
    (b : HilbertBasis ι ℝ RealRadialL2) (e : ι → ℝ)
    (he : ∀ i, neutralGreenOperator (b i) = e i • b i) {t : ℝ} (ht : 0 < t)
    (f : ℝ → ℝ) (hf : Continuous f) (hf0 : ∀ r, 0 ≤ f r) :
    nonnegativeRadial (neutralRealResolvent b e he t (regularRadial f hf)) := by
  let v := neutralRealResolvent b e he t (regularRadial f hf)
  let g : RealRadialL2 := t⁻¹ • (regularRadial f hf - v)
  let u := neutralResponse g
  have hG : neutralGreenOperator g = v :=
    neutralRealResolvent_green_identity b e he ht (regularRadial f hf)
  have hu : Continuous u := neutralResponse_continuous g
  have hrep : ∀ᵐ r ∂radialMeasure, v r = u r := by
    simpa only [hG] using neutralGreenOperator_coe g
  let F := fun r => t⁻¹ * (f r - u r)
  have hF : Continuous F := continuous_const.mul (hf.sub hu)
  have hgreg : ∀ᵐ r ∂radialMeasure, g r = F r := by
    filter_upwards [Lp.coeFn_smul t⁻¹ (regularRadial f hf - v),
      Lp.coeFn_sub (regularRadial f hf) v, regularRadial_coe f hf, hrep]
      with r hgs hsub hff hv
    change (t⁻¹ • (regularRadial f hf - v)) r = _
    rw [hgs, Pi.smul_apply, smul_eq_mul, hsub, Pi.sub_apply, hff, hv]
  have hU (r : ℝ) (hr : r ∈ Ioo 0 1) : u r = neutralGreenApplied F r :=
    neutralResponse_at_continuous g F hF hgreg hr
  have hdu (r : ℝ) (hr : r ∈ Ioo 0 1) :
      HasDerivAt u (neutralGreenGradient F r) r := by
    apply (neutralGreen_solves F hF hr).1.congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds hr.1 hr.2] with x hx
    exact hU x hx
  have hdg (r : ℝ) (hr : r ∈ Ioo 0 1) :
      HasDerivAt (neutralGreenGradient F)
        ((2 / r ^ 2 + t⁻¹) * u r - t⁻¹ * f r) r := by
    have h := (neutralGreen_solves F hF hr).2
    rw [← hU r hr] at h
    convert h using 1
    dsimp only [F]
    ring
  obtain ⟨h0, h1⟩ := neutralResponse_dirichlet g
  have hn := shifted_dirichlet_ode_nonnegative u (neutralGreenGradient F)
    (fun r => 2 / r ^ 2) f ht hu.continuousOn
    (by change 0 ≤ neutralResponse g 0; rw [h0])
    (by change 0 ≤ neutralResponse g 1; rw [h1])
    (fun _ _ => div_nonneg (by norm_num) (sq_nonneg _))
    (fun r _ => hf0 r) hdu hdg
  filter_upwards [hrep, ae_restrict_mem (s := Ioc (0 : ℝ) 1) measurableSet_Ioc]
    with r hr hs
  rw [hr]
  exact hn r ⟨hs.1.le, hs.2⟩

theorem neutralRealResolvent_nonnegative {ι : Type*}
    (b : HilbertBasis ι ℝ RealRadialL2) (e : ι → ℝ)
    (he : ∀ i, neutralGreenOperator (b i) = e i • b i) {t : ℝ} (ht : 0 < t) :
    ∀ f : RealRadialL2, nonnegativeRadial f →
      nonnegativeRadial (neutralRealResolvent b e he t f) :=
  bounded_operator_nonnegative_of_continuous_forcing _
    (neutralRealResolvent_continuous_nonnegative b e he ht)

def neutralRealHeat {ι : Type*}
    (b : HilbertBasis ι ℝ RealRadialL2) (e : ι → ℝ)
    (he : ∀ i, neutralGreenOperator (b i) = e i • b i) (t : ℝ) :
    RealRadialL2 →L[ℝ] RealRadialL2 :=
  spectralHeat b (fun i => (e i)⁻¹)
    (fun i => (inv_pos.mpr (neutralGreen_eigenvalue_pos (b.orthonormal.ne_zero i) (he i))).le) t

theorem neutralRealHeat_nonnegative {ι : Type*}
    (b : HilbertBasis ι ℝ RealRadialL2) (e : ι → ℝ)
    (he : ∀ i, neutralGreenOperator (b i) = e i • b i) {t : ℝ} (ht : 0 ≤ t)
    (f : RealRadialL2) (hf : nonnegativeRadial f) :
    nonnegativeRadial (neutralRealHeat b e he t f) := by
  rcases ht.eq_or_lt with hz | hp
  · have ht0 : t = 0 := hz.symm
    subst t
    simpa only [neutralRealHeat, spectralHeat_zero, ContinuousLinearMap.id_apply] using hf
  · exact spectralHeat_mem_of_resolvent b (fun i => (e i)⁻¹) _
      nonnegativeRadial_isClosed (fun s hs => neutralRealResolvent_nonnegative b e he hs) hp f hf

theorem neutralRealHeat_integral_green {ι : Type*}
    (b : HilbertBasis ι ℝ RealRadialL2) (e : ι → ℝ)
    (he : ∀ i, neutralGreenOperator (b i) = e i • b i) (f : RealRadialL2) :
    (∫ t : ℝ in Ioi 0, neutralRealHeat b e he t f) = neutralGreenOperator f :=
  spectralHeat_integral_green b e
    (fun i => neutralGreen_eigenvalue_pos (b.orthonormal.ne_zero i) (he i))
    neutralGreenOperator neutralGreenOperator_symmetric he f

def neutralHeatKernel {ι : Type*}
    (b : HilbertBasis ι ℝ RealRadialL2) (e : ι → ℝ)
    (he : ∀ i, neutralGreenOperator (b i) = e i • b i) (t r s : ℝ) : ℝ :=
  if ht : 0 < t then
    sandwichKernel neutralKernel 1 neutralKernel_measurable neutralKernel_bound
      (powerHeat b (fun i => (e i)⁻¹)
        (fun i => (inv_pos.mpr (neutralGreen_eigenvalue_pos (b.orthonormal.ne_zero i) (he i))).le)
        2 ht) r s
  else 0

theorem neutralHeatKernel_continuous {ι : Type*}
    (b : HilbertBasis ι ℝ RealRadialL2) (e : ι → ℝ)
    (he : ∀ i, neutralGreenOperator (b i) = e i • b i) {t : ℝ} (ht : 0 < t) :
    Continuous (fun p : ℝ × ℝ => neutralHeatKernel b e he t p.1 p.2) := by
  simpa only [neutralHeatKernel, dif_pos ht] using
    sandwichKernel_continuous neutralKernel 1 neutralKernel_measurable neutralKernel_bound
      neutralKernel_continuous
      (powerHeat b (fun i => (e i)⁻¹)
        (fun i => (inv_pos.mpr (neutralGreen_eigenvalue_pos (b.orthonormal.ne_zero i) (he i))).le)
        2 ht)

theorem neutralHeatKernel_realization {ι : Type*}
    (b : HilbertBasis ι ℝ RealRadialL2) (e : ι → ℝ)
    (he : ∀ i, neutralGreenOperator (b i) = e i • b i) {t : ℝ} (ht : 0 < t)
    (f : RealRadialL2) :
    ∀ᵐ r ∂radialMeasure, neutralRealHeat b e he t f r =
      ∫ s, neutralHeatKernel b e he t r s * f s ∂radialMeasure := by
  let hp := fun i => neutralGreen_eigenvalue_pos (b.orthonormal.ne_zero i) (he i)
  let P := powerHeat b (fun i => (e i)⁻¹) (fun i => (inv_pos.mpr (hp i)).le) 2 ht
  have h := sandwichKernel_realization neutralKernel 1 neutralKernel_measurable
    neutralKernel_bound neutralKernel_symm P f
  change (∀ᵐ r ∂radialMeasure, neutralGreenOperator (P (neutralGreenOperator f)) r = _) at h
  have hfactor := second_powerHeat_green_factor b e hp neutralGreenOperator
    neutralGreenOperator_symmetric he ht f
  change neutralGreenOperator (P (neutralGreenOperator f)) = neutralRealHeat b e he t f at hfactor
  rw [hfactor] at h
  simpa only [neutralHeatKernel, dif_pos ht, P] using h

theorem neutralHeatKernel_nonnegative {ι : Type*}
    (b : HilbertBasis ι ℝ RealRadialL2) (e : ι → ℝ)
    (he : ∀ i, neutralGreenOperator (b i) = e i • b i) {t : ℝ} (ht : 0 < t) :
    ∀ r ∈ Ioc (0 : ℝ) 1, ∀ s ∈ Ioc (0 : ℝ) 1,
      0 ≤ neutralHeatKernel b e he t r s := by
  let hp := fun i => neutralGreen_eigenvalue_pos (b.orthonormal.ne_zero i) (he i)
  obtain ⟨B, _, hB⟩ := sandwichKernel_uniform neutralKernel 1 neutralKernel_measurable
    neutralKernel_bound (powerHeat b (fun i => (e i)⁻¹)
      (fun i => (inv_pos.mpr (hp i)).le) 2 ht)
  apply UV.ExpandedPositiveRadialKernel.continuous_kernel_nonnegative
    (neutralRealHeat b e he t) (fun f hf => neutralRealHeat_nonnegative b e he ht.le f hf)
    (neutralHeatKernel b e he t) (neutralHeatKernel_continuous b e he ht) B
    (by simpa only [neutralHeatKernel, dif_pos ht] using hB)
    (neutralHeatKernel_realization b e he ht)

def neutralHeatTailKernel {ι : Type*}
    (b : HilbertBasis ι ℝ RealRadialL2) (e : ι → ℝ)
    (he : ∀ i, neutralGreenOperator (b i) = e i • b i) (t r s : ℝ) : ℝ :=
  if ht : 0 < t then
    sandwichKernel neutralKernel 1 neutralKernel_measurable neutralKernel_bound
      (powerHeat b (fun i => (e i)⁻¹)
        (fun i => (inv_pos.mpr (neutralGreen_eigenvalue_pos (b.orthonormal.ne_zero i) (he i))).le)
        1 ht) r s
  else 0

theorem neutralHeatTailKernel_realization {ι : Type*}
    (b : HilbertBasis ι ℝ RealRadialL2) (e : ι → ℝ)
    (he : ∀ i, neutralGreenOperator (b i) = e i • b i) {t : ℝ} (ht : 0 < t)
    (f : RealRadialL2) :
    ∀ᵐ r ∂radialMeasure, neutralGreenOperator (neutralRealHeat b e he t f) r =
      ∫ s, neutralHeatTailKernel b e he t r s * f s ∂radialMeasure := by
  let hp := fun i => neutralGreen_eigenvalue_pos (b.orthonormal.ne_zero i) (he i)
  let P := powerHeat b (fun i => (e i)⁻¹) (fun i => (inv_pos.mpr (hp i)).le) 1 ht
  have h := sandwichKernel_realization neutralKernel 1 neutralKernel_measurable
    neutralKernel_bound neutralKernel_symm P f
  change (∀ᵐ r ∂radialMeasure, neutralGreenOperator (P (neutralGreenOperator f)) r = _) at h
  have hfactor := first_powerHeat_green_tail b e hp neutralGreenOperator
    neutralGreenOperator_symmetric he ht f
  change neutralGreenOperator (P (neutralGreenOperator f)) =
    neutralGreenOperator (neutralRealHeat b e he t f) at hfactor
  rw [hfactor] at h
  simpa only [neutralHeatTailKernel, dif_pos ht, P] using h

theorem neutralRealHeat_integral_tail_kernel {ι : Type*}
    (b : HilbertBasis ι ℝ RealRadialL2) (e : ι → ℝ)
    (he : ∀ i, neutralGreenOperator (b i) = e i • b i) {T : ℝ} (hT : 0 < T)
    (f : RealRadialL2) :
    ∀ᵐ r ∂radialMeasure, (∫ t : ℝ in Ioi T, neutralRealHeat b e he t f) r =
      ∫ s, neutralHeatTailKernel b e he T r s * f s ∂radialMeasure := by
  rw [show (∫ t : ℝ in Ioi T, neutralRealHeat b e he t f) =
      neutralGreenOperator (neutralRealHeat b e he T f) from
    spectralHeat_integral_tail b e
      (fun i => neutralGreen_eigenvalue_pos (b.orthonormal.ne_zero i) (he i))
      neutralGreenOperator neutralGreenOperator_symmetric he hT.le f]
  exact neutralHeatTailKernel_realization b e he hT f

theorem neutralHeatTailKernel_quadratic_bound {ι : Type*}
    (b : HilbertBasis ι ℝ RealRadialL2) (e : ι → ℝ)
    (he : ∀ i, neutralGreenOperator (b i) = e i • b i) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (t r s : ℝ), 0 < t → r ∈ Ioo 0 1 → s ∈ Ioo 0 1 →
      |neutralHeatTailKernel b e he t r s| ≤ (6 / t ^ 3) * B ^ 2 * r ^ 2 * s ^ 2 := by
  obtain ⟨B, hB, hrow⟩ := neutralGreen_squared_row_bound
  refine ⟨B, hB, ?_⟩
  intro t r s ht hr hs
  let hp := fun i => neutralGreen_eigenvalue_pos (b.orthonormal.ne_zero i) (he i)
  have h := first_powerHeat_pair_green_bound b e hp neutralGreenOperator
    neutralGreenOperator_symmetric he ht (neutralGreenRow r) (neutralGreenRow s)
  change |neutralHeatTailKernel b e he t r s| ≤ _
  simp only [neutralHeatTailKernel, dif_pos ht, sandwichKernel]
  apply h.trans
  have hC : 0 ≤ 6 / t ^ 3 := by positivity
  have hmul := mul_le_mul
    (mul_le_mul_of_nonneg_left (hrow r hr) hC) (hrow s hs)
    (norm_nonneg _) (mul_nonneg hC (mul_nonneg hB (sq_nonneg r)))
  exact hmul.trans_eq (by ring)

end UV.ExpandedNeutralRadial

end
end

/-! ## ExpandedRadialHeatGreenIntegral -/
section

/-! Extended heat-to-Green integral identities. Positivity first gives
pointwise domination of the full time integral by the literal Green
kernel. Tonelli and the actual constant-vector matrix element give
equality of the total masses, hence equality almost everywhere in the
two endpoint variables. No product-a.e. identity is restricted to a
diagonal. Finite-duration kernels are then obtained by subtraction of
the already proved pointwise long-time tail. -/

noncomputable section
open Set Filter MeasureTheory Real
open UV.CollarEigenmode UV.ExpandedRadialOperator
open UV.ExpandedSpectralHeat UV.ExpandedBoundedRadialKernel
open UV.ContinueCollarHSIdentity (radialMeasure)
open scoped InnerProductSpace Topology ENNReal

namespace UV.ExpandedPositiveHeatGreen

private instance : IsFiniteMeasure radialMeasure :=
  ⟨by simp [radialMeasure, Real.volume_Ioc]⟩

private theorem radialProduct_ae_mem :
    ∀ᵐ p ∂radialMeasure.prod radialMeasure,
      p.1 ∈ Ioc (0 : ℝ) 1 ∧ p.2 ∈ Ioc (0 : ℝ) 1 := by
  apply (Measure.ae_prod_iff_ae_ae (measurableSet_Ioc.prod measurableSet_Ioc)).mpr
  filter_upwards [ae_restrict_mem (s := Ioc (0 : ℝ) 1) measurableSet_Ioc] with r hr
  filter_upwards [ae_restrict_mem (s := Ioc (0 : ℝ) 1) measurableSet_Ioc] with s hs
  exact ⟨hr, hs⟩

def radialConstantOne : RealRadialL2 := regularRadial (fun _ => 1) continuous_const

theorem radialConstantOne_coe : ∀ᵐ r ∂radialMeasure, radialConstantOne r = 1 :=
  regularRadial_coe (fun _ => 1) continuous_const

theorem radialConstantOne_nonnegative : nonnegativeRadial radialConstantOne := by
  filter_upwards [radialConstantOne_coe] with r hr
  rw [hr]
  norm_num

theorem bounded_kernel_integrable (K : ℝ → ℝ → ℝ) (M : ℝ)
    (hK : Measurable (fun p : ℝ × ℝ => K p.1 p.2))
    (hB : ∀ r s, ‖K r s‖ ≤ M) :
    Integrable (fun p : ℝ × ℝ => K p.1 p.2) (radialMeasure.prod radialMeasure) := by
  apply (integrable_const M).mono' hK.aestronglyMeasurable
  exact Eventually.of_forall fun p => hB p.1 p.2

theorem bounded_kernel_mass (K : ℝ → ℝ → ℝ) (M : ℝ)
    (hK : Measurable (fun p : ℝ × ℝ => K p.1 p.2))
    (hB : ∀ r s, ‖K r s‖ ≤ M) (T : RealRadialL2 →L[ℝ] RealRadialL2)
    (hrep : ∀ f : RealRadialL2, ∀ᵐ r ∂radialMeasure,
      T f r = ∫ s, K r s * f s ∂radialMeasure) :
    (∫ p : ℝ × ℝ, K p.1 p.2 ∂radialMeasure.prod radialMeasure) =
      ⟪radialConstantOne, T radialConstantOne⟫_ℝ := by
  rw [integral_prod _ (bounded_kernel_integrable K M hK hB), L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hrep radialConstantOne, radialConstantOne_coe] with r hr h1
  change (∫ s, K r s ∂radialMeasure) = T radialConstantOne r * radialConstantOne r
  rw [h1, mul_one, hr]
  apply integral_congr_ae
  filter_upwards [radialConstantOne_coe] with s hs
  rw [hs, mul_one]

namespace RadialHeatData
variable {ι : Type*} (d : RadialHeatData ι)

theorem heatKernel_measurable :
    Measurable (fun p : ℝ × (ℝ × ℝ) => d.heatKernel p.1 p.2.1 p.2.2) := by
  let S : Set (ℝ × (ℝ × ℝ)) := {p | 0 < p.1}
  have hm : Continuous (fun p : S =>
      ((⟨p.val.1, p.property⟩ : Ioi (0 : ℝ)), p.val.2)) :=
    ((continuous_fst.comp continuous_subtype_val).subtype_mk _).prodMk
      (continuous_snd.comp continuous_subtype_val)
  have hc := (sandwichPowerKernel_continuous d.kernel d.bound d.measurable d.bounded
    d.continuous_left d.basis (fun i => (d.eigenvalue i)⁻¹)
    (fun i => (inv_pos.mpr (d.eigenvalue_pos i)).le) 2).comp hm
  have hmeas := hc.measurable.dite
    (g := fun _ : (Sᶜ : Set (ℝ × (ℝ × ℝ))) => (0 : ℝ)) measurable_const
    (measurableSet_lt measurable_const measurable_fst)
  convert hmeas using 1
  ext p
  dsimp only [S, heatKernel, powerHeatFunction]
  simp only [Set.mem_setOf_eq]
  split_ifs with h
  · rfl
  · simp only [inner_zero_right]

theorem heatKernel_integrable_tail {T : ℝ} (hT : 0 < T) (r s : ℝ) :
    IntegrableOn (fun t => d.heatKernel t r s) (Ioi T) :=
  (innerSL ℝ (d.row r)).integrable_comp
    (second_powerHeat_integrable_tail d.basis (fun i => (d.eigenvalue i)⁻¹)
      (fun i => (inv_pos.mpr (d.eigenvalue_pos i)).le) hT (d.row s))

theorem heatKernel_lintegral_tail {T : ℝ} (hT : 0 < T)
    {r s : ℝ} (hr : r ∈ Ioc (0 : ℝ) 1) (hs : s ∈ Ioc (0 : ℝ) 1) :
    (∫⁻ t : ℝ in Ioi T, ENNReal.ofReal (d.heatKernel t r s)) =
      ENNReal.ofReal (d.tailKernel hT r s) := by
  rw [← ofReal_integral_eq_lintegral_ofReal (d.heatKernel_integrable_tail hT r s),
    d.heatKernel_integral_tail hT r s]
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact d.heatKernel_nonnegative (hT.trans ht) r hr s hs

theorem heatKernel_lintegral_le_green {r s : ℝ}
    (hr : r ∈ Ioc (0 : ℝ) 1) (hs : s ∈ Ioc (0 : ℝ) 1) :
    (∫⁻ t : ℝ in Ioi 0, ENNReal.ofReal (d.heatKernel t r s)) ≤
      ENNReal.ofReal (d.kernel r s) := by
  let ε : ℕ → ℝ := fun n => 1 / (n + 1 : ℝ)
  have hε (n : ℕ) : 0 < ε n := by dsimp only [ε]; positivity
  have hmono : Monotone (fun n : ℕ => Ioi (ε n)) := by
    intro n m hnm t ht
    have hn : (0 : ℝ) < n + 1 := by positivity
    have hnm' : (n : ℝ) + 1 ≤ (m : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hnm 1
    exact lt_of_le_of_lt (one_div_le_one_div_of_le hn hnm') ht
  have hu : (⋃ n : ℕ, Ioi (ε n)) = Ioi (0 : ℝ) := by
    ext t
    simp only [mem_iUnion, mem_Ioi]
    constructor
    · rintro ⟨n, hn⟩
      exact (hε n).trans hn
    · intro ht
      exact exists_nat_one_div_lt ht
  rw [← hu, setLIntegral_iUnion_of_directed _ hmono.directed_le]
  apply iSup_le
  intro n
  rw [d.heatKernel_lintegral_tail (hε n) hr hs]
  exact ENNReal.ofReal_le_ofReal (d.tailKernel_bounds (hε n) hr hs).2

theorem kernel_nonnegative {r s : ℝ}
    (hr : r ∈ Ioc (0 : ℝ) 1) (hs : s ∈ Ioc (0 : ℝ) 1) : 0 ≤ d.kernel r s :=
  (d.initialKernel_bounds zero_lt_one hr hs).1.trans
    (d.initialKernel_bounds zero_lt_one hr hs).2

theorem kernel_lintegral_mass :
    (∫⁻ p : ℝ × ℝ, ENNReal.ofReal (d.kernel p.1 p.2)
      ∂radialMeasure.prod radialMeasure) =
        ENNReal.ofReal ⟪radialConstantOne, d.green radialConstantOne⟫_ℝ := by
  rw [← ofReal_integral_eq_lintegral_ofReal
    (bounded_kernel_integrable d.kernel d.bound d.measurable d.bounded)]
  · exact congrArg ENNReal.ofReal (bounded_kernel_mass d.kernel d.bound d.measurable
      d.bounded d.green (kernelOperator_coe d.kernel d.bound d.measurable d.bounded))
  · filter_upwards [radialProduct_ae_mem] with p hp
    exact d.kernel_nonnegative hp.1 hp.2

theorem heatKernel_lintegral_mass {t : ℝ} (ht : 0 < t) :
    (∫⁻ p : ℝ × ℝ, ENNReal.ofReal (d.heatKernel t p.1 p.2)
      ∂radialMeasure.prod radialMeasure) =
        ENNReal.ofReal ⟪radialConstantOne, d.heat t radialConstantOne⟫_ℝ := by
  obtain ⟨B, _, hB⟩ := d.heatKernel_uniform ht
  have hm := (d.heatKernel_continuous ht).measurable
  rw [← ofReal_integral_eq_lintegral_ofReal
    (bounded_kernel_integrable (d.heatKernel t) B hm hB)]
  · exact congrArg ENNReal.ofReal (bounded_kernel_mass (d.heatKernel t) B hm hB
      (d.heat t) (d.heatKernel_realization ht))
  · filter_upwards [radialProduct_ae_mem] with p hp
    exact d.heatKernel_nonnegative ht p.1 hp.1 p.2 hp.2

theorem heatKernel_full_time_mass :
    (∫⁻ p : ℝ × ℝ, (∫⁻ t : ℝ in Ioi 0,
      ENNReal.ofReal (d.heatKernel t p.1 p.2)) ∂radialMeasure.prod radialMeasure) =
        ENNReal.ofReal ⟪radialConstantOne, d.green radialConstantOne⟫_ℝ := by
  have hswap := lintegral_lintegral_swap (μ := volume.restrict (Ioi (0 : ℝ)))
    (ν := radialMeasure.prod radialMeasure)
    (f := fun (t : ℝ) (p : ℝ × ℝ) => ENNReal.ofReal (d.heatKernel t p.1 p.2))
    d.heatKernel_measurable.ennreal_ofReal.aemeasurable
  rw [← hswap]
  have heq : (∫⁻ t : ℝ in Ioi 0, ∫⁻ p : ℝ × ℝ,
      ENNReal.ofReal (d.heatKernel t p.1 p.2) ∂radialMeasure.prod radialMeasure) =
      ∫⁻ t : ℝ in Ioi 0,
        ENNReal.ofReal ⟪radialConstantOne, d.heat t radialConstantOne⟫_ℝ := by
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact d.heatKernel_lintegral_mass ht
  rw [heq]
  have hi : IntegrableOn
      (fun t => ⟪radialConstantOne, d.heat t radialConstantOne⟫_ℝ) (Ioi (0 : ℝ)) :=
    (innerSL ℝ radialConstantOne).integrable_comp (d.heat_integrable radialConstantOne)
  rw [← ofReal_integral_eq_lintegral_ofReal hi]
  · have hmap := (innerSL ℝ radialConstantOne).integral_comp_comm
      (d.heat_integrable radialConstantOne)
    change (∫ t : ℝ in Ioi 0, ⟪radialConstantOne, d.heat t radialConstantOne⟫_ℝ) =
      ⟪radialConstantOne, ∫ t : ℝ in Ioi 0, d.heat t radialConstantOne⟫_ℝ at hmap
    rw [hmap]
    have hg := spectralHeat_integral_green d.basis d.eigenvalue d.eigenvalue_pos
      d.green d.green_symmetric d.eigenvector radialConstantOne
    change (∫ t : ℝ in Ioi 0, d.heat t radialConstantOne) = d.green radialConstantOne at hg
    rw [hg]
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact (nonnegativeRadial_iff_inner _).mp
      (d.heat_positive t ht.le radialConstantOne radialConstantOne_nonnegative)
      radialConstantOne radialConstantOne_nonnegative

theorem heatKernel_lintegral_green :
    ∀ᵐ p ∂radialMeasure.prod radialMeasure,
      (∫⁻ t : ℝ in Ioi 0, ENNReal.ofReal (d.heatKernel t p.1 p.2)) =
        ENNReal.ofReal (d.kernel p.1 p.2) := by
  apply ae_eq_of_ae_le_of_lintegral_le
  · filter_upwards [radialProduct_ae_mem] with p hp
    exact d.heatKernel_lintegral_le_green hp.1 hp.2
  · rw [d.heatKernel_full_time_mass]
    exact ENNReal.ofReal_ne_top
  · exact d.measurable.ennreal_ofReal.aemeasurable
  · rw [d.kernel_lintegral_mass, d.heatKernel_full_time_mass]

theorem heatKernel_lintegral_initial {T : ℝ} (hT : 0 < T) :
    ∀ᵐ p ∂radialMeasure.prod radialMeasure,
      (∫⁻ t : ℝ in Ioc 0 T, ENNReal.ofReal (d.heatKernel t p.1 p.2)) =
        ENNReal.ofReal (d.initialKernel hT p.1 p.2) := by
  have hu : Ioc (0 : ℝ) T ∪ Ioi T = Ioi 0 := by
    ext t
    simp only [mem_union, mem_Ioc, mem_Ioi]
    constructor
    · rintro (⟨ht, _⟩ | ht)
      · exact ht
      · exact hT.trans ht
    · intro ht
      by_cases h : t ≤ T
      · exact Or.inl ⟨ht, h⟩
      · exact Or.inr (lt_of_not_ge h)
  have hd : Disjoint (Ioc (0 : ℝ) T) (Ioi T) := by
    refine disjoint_left.mpr ?_
    intro t ht hs
    exact (not_lt_of_ge ht.2) hs
  filter_upwards [d.heatKernel_lintegral_green, radialProduct_ae_mem] with p hp hmem
  have hsum : (∫⁻ t : ℝ in Ioc 0 T, ENNReal.ofReal (d.heatKernel t p.1 p.2)) +
      ENNReal.ofReal (d.tailKernel hT p.1 p.2) = ENNReal.ofReal (d.kernel p.1 p.2) := by
    rw [← d.heatKernel_lintegral_tail hT hmem.1 hmem.2,
      ← lintegral_union measurableSet_Ioi hd, hu]
    exact hp
  have hsplit : ENNReal.ofReal (d.initialKernel hT p.1 p.2) +
      ENNReal.ofReal (d.tailKernel hT p.1 p.2) = ENNReal.ofReal (d.kernel p.1 p.2) := by
    rw [← ENNReal.ofReal_add
      (d.initialKernel_nonnegative hT p.1 hmem.1 p.2 hmem.2)
      (d.tailKernel_nonnegative hT p.1 hmem.1 p.2 hmem.2),
      initialKernel, sub_add_cancel]
  exact (ENNReal.add_left_inj ENNReal.ofReal_ne_top).mp (hsum.trans hsplit.symm)

end RadialHeatData
end UV.ExpandedPositiveHeatGreen

end
end

/-! ## ExpandedActualHeatGreen -/
section

/-! Instantiate the generic positive heat/Green construction on the
literal charged and neutral Friedrichs inverses. The bases are genuine
Green eigenbases, whose existence is proved in the imported operator
construction. The neutral finite-duration lower bound is derived from
the actual quadratic endpoint estimate for the spectral Green tail. -/

noncomputable section
open Set Filter MeasureTheory Real
open UV.CollarEigenmode UV.ExpandedRadialOperator UV.ExpandedNeutralRadial
open UV.ExpandedBoundedRadialKernel UV.ExpandedNormalWord UV.RoughCurvature
open UV.ContinueCollarHSIdentity (radialMeasure)
open scoped InnerProductSpace Topology ENNReal

namespace UV.ExpandedPositiveHeatGreen

theorem kernelOperator_charged {c : ℝ} (hc : 0 < c) :
    kernelOperator (collarGreenKernel c) (6 * c)⁻¹
      (collarGreenKernel_measurable c) (collarGreenKernel_bound hc) = greenOperator hc := by
  apply ContinuousLinearMap.ext
  intro f
  apply Lp.ext
  filter_upwards [kernelOperator_coe (collarGreenKernel c) (6 * c)⁻¹
    (collarGreenKernel_measurable c) (collarGreenKernel_bound hc) f,
    greenOperator_coe hc f] with r hk hg
  exact hk.trans hg.symm

theorem kernelRow_charged {c : ℝ} (hc : 0 < c) (r : ℝ) :
    kernelRow (collarGreenKernel c) (6 * c)⁻¹
      (collarGreenKernel_measurable c) (collarGreenKernel_bound hc) r = greenRow hc r := by
  apply Lp.ext
  filter_upwards [kernelRow_coe (collarGreenKernel c) (6 * c)⁻¹
    (collarGreenKernel_measurable c) (collarGreenKernel_bound hc) r,
    greenRow_coe hc r] with s hk hg
  exact hk.trans hg.symm

def chargedRadialHeatData {ι : Type*} {c : ℝ} (hc : 0 < c)
    (b : HilbertBasis ι ℝ RealRadialL2) (e : ι → ℝ)
    (he : ∀ i, greenOperator hc (b i) = e i • b i) : RadialHeatData ι where
  kernel := collarGreenKernel c
  bound := (6 * c)⁻¹
  measurable := collarGreenKernel_measurable c
  bounded := collarGreenKernel_bound hc
  continuous_left := collarGreenKernel_continuous hc
  symmetric := collarGreenKernel_symm c
  basis := b
  eigenvalue := e
  eigenvalue_pos i := greenOperator_eigenvalue_pos hc (b.orthonormal.ne_zero i) (he i)
  eigenvector i := by rw [kernelOperator_charged hc]; exact he i
  heat_positive t ht f hf := by
    rcases ht.eq_or_lt with hz | hp
    · have ht0 : t = 0 := hz.symm
      subst t
      simpa only [spectralHeat_zero, ContinuousLinearMap.id_apply] using hf
    · exact realRadialHeat_nonnegative hc b e he hp f hf

def neutralRadialHeatData {ι : Type*}
    (b : HilbertBasis ι ℝ RealRadialL2) (e : ι → ℝ)
    (he : ∀ i, neutralGreenOperator (b i) = e i • b i) : RadialHeatData ι where
  kernel := neutralKernel
  bound := 1
  measurable := neutralKernel_measurable
  bounded := neutralKernel_bound
  continuous_left := neutralKernel_continuous
  symmetric := neutralKernel_symm
  basis := b
  eigenvalue := e
  eigenvalue_pos i := neutralGreen_eigenvalue_pos (b.orthonormal.ne_zero i) (he i)
  eigenvector := he
  heat_positive _t ht f hf := neutralRealHeat_nonnegative b e he ht f hf

theorem exists_chargedRadialHeatData {c : ℝ} (hc : 0 < c) :
    ∃ (ι : Type) (d : RadialHeatData ι), d.kernel = collarGreenKernel c := by
  obtain ⟨ι, b, e, he⟩ := greenOperator_eigenbasis hc
  exact ⟨ι, chargedRadialHeatData hc b e he, rfl⟩

theorem exists_neutralRadialHeatData :
    ∃ (ι : Type) (d : RadialHeatData ι), d.kernel = neutralKernel := by
  obtain ⟨ι, b, e, _, he, _⟩ := neutralOperator_eigenbasis
  exact ⟨ι, neutralRadialHeatData b e he, rfl⟩

theorem neutralRadialHeatData_tail {ι : Type*}
    (b : HilbertBasis ι ℝ RealRadialL2) (e : ι → ℝ)
    (he : ∀ i, neutralGreenOperator (b i) = e i • b i) {T : ℝ} (hT : 0 < T)
    (r s : ℝ) :
    (neutralRadialHeatData b e he).tailKernel hT r s =
      neutralHeatTailKernel b e he T r s := by
  simp only [neutralHeatTailKernel, dif_pos hT, RadialHeatData.tailKernel, neutralRadialHeatData]


end UV.ExpandedPositiveHeatGreen

end
end

/-! Final ordinary-compile presence and transitive-axiom gate. -/
run_cmd do
  if ← Lean.MonadLog.hasErrors then
    throwError "Earlier source errors prevent the radial heat proof audit"
  let env ← Lean.getEnv
  for name in #[
      `UV.ExpandedSpectralHeat.power_exp_neg_bound,
      `UV.ExpandedSpectralHeat.power_heat_scalar_bound,
      `UV.ExpandedSpectralHeat.boundedMultiplier_repr,
      `UV.ExpandedSpectralHeat.boundedMultiplier_bound,
      `UV.ExpandedSpectralHeat.powerHeat_repr,
      `UV.ExpandedSpectralHeat.powerHeat_bound,
      `UV.ExpandedSpectralHeat.powerHeat_zero,
      `UV.ExpandedSpectralHeat.green_basis_coeff,
      `UV.ExpandedSpectralHeat.green_powerHeat_one,
      `UV.ExpandedSpectralHeat.first_powerHeat_green_factor,
      `UV.ExpandedSpectralHeat.first_powerHeat_pair_bound,
      `UV.ExpandedSpectralHeat.first_powerHeat_pair_green_bound,
      `UV.ExpandedSpectralHeat.spectralHeat_gap_bound,
      `UV.ExpandedSpectralHeat.green_spectral_gap,
      `UV.ExpandedSpectralHeat.spectralHeat_integrable,
      `UV.ExpandedSpectralHeat.spectralHeat_integral_tail,
      `UV.ExpandedSpectralHeat.spectralHeat_integral_green,
      `UV.ExpandedBoundedRadialKernel.kernelRow_continuous,
      `UV.ExpandedBoundedRadialKernel.sandwichKernel_continuous,
      `UV.ExpandedBoundedRadialKernel.sandwichKernel_uniform,
      `UV.ExpandedBoundedRadialKernel.sandwichKernel_pair,
      `UV.ExpandedBoundedRadialKernel.sandwichKernel_realization,
      `UV.ExpandedSpectralHeat.powerHeat_green_comm,
      `UV.ExpandedSpectralHeat.second_powerHeat_green_factor,
      `UV.ExpandedSpectralHeat.first_powerHeat_green_tail,
      `UV.ExpandedSpectralHeat.powerHeat_split,
      `UV.ExpandedSpectralHeat.powerHeat_continuous_apply,
      `UV.ExpandedSpectralHeat.powerHeat_continuous,
      `UV.ExpandedBoundedRadialKernel.sandwichPowerKernel_continuous,
      `UV.ExpandedRadialOperator.nonnegativeRadial_iff_inner,
      `UV.ExpandedRadialOperator.nonnegativeRadial_integral,
      `UV.ExpandedPositiveRadialKernel.continuous_kernel_response_separate,
      `UV.ExpandedPositiveRadialKernel.continuous_kernel_nonnegative_separate,
      `UV.ExpandedSpectralHeat.powerHeatFunction_continuousOn,
      `UV.ExpandedSpectralHeat.second_powerHeat_integrable_tail,
      `UV.ExpandedSpectralHeat.second_powerHeat_integral_tail,
      `UV.ExpandedSpectralHeat.second_powerHeat_pair_integral_tail,
      `UV.ExpandedSpectralHeat.spectralHeat_integral_initial,
      `UV.ExpandedPositiveHeatGreen.RadialHeatData.green_symmetric,
      `UV.ExpandedPositiveHeatGreen.RadialHeatData.kernel_continuous_right,
      `UV.ExpandedPositiveHeatGreen.RadialHeatData.heat_integrable,
      `UV.ExpandedPositiveHeatGreen.RadialHeatData.heatKernel_continuous,
      `UV.ExpandedPositiveHeatGreen.RadialHeatData.heatKernel_uniform,
      `UV.ExpandedPositiveHeatGreen.RadialHeatData.heatKernel_realization,
      `UV.ExpandedPositiveHeatGreen.RadialHeatData.heatKernel_nonnegative,
      `UV.ExpandedPositiveHeatGreen.RadialHeatData.tailKernel_continuous,
      `UV.ExpandedPositiveHeatGreen.RadialHeatData.tailKernel_uniform,
      `UV.ExpandedPositiveHeatGreen.RadialHeatData.tailKernel_realization,
      `UV.ExpandedPositiveHeatGreen.RadialHeatData.heatKernel_integral_tail,
      `UV.ExpandedPositiveHeatGreen.RadialHeatData.tail_operator_nonnegative,
      `UV.ExpandedPositiveHeatGreen.RadialHeatData.initial_operator_nonnegative,
      `UV.ExpandedPositiveHeatGreen.RadialHeatData.tailKernel_nonnegative,
      `UV.ExpandedPositiveHeatGreen.RadialHeatData.initialKernel_realization,
      `UV.ExpandedPositiveHeatGreen.RadialHeatData.initialKernel_nonnegative,
      `UV.ExpandedPositiveHeatGreen.RadialHeatData.initialKernel_bounds,
      `UV.ExpandedPositiveHeatGreen.RadialHeatData.tailKernel_bounds,
      `UV.ExpandedNeutralRadial.neutralRealResolvent_green_identity,
      `UV.ExpandedNeutralRadial.neutralRealResolvent_continuous_nonnegative,
      `UV.ExpandedNeutralRadial.neutralRealResolvent_nonnegative,
      `UV.ExpandedNeutralRadial.neutralRealHeat_nonnegative,
      `UV.ExpandedNeutralRadial.neutralRealHeat_integral_green,
      `UV.ExpandedNeutralRadial.neutralHeatKernel_continuous,
      `UV.ExpandedNeutralRadial.neutralHeatKernel_realization,
      `UV.ExpandedNeutralRadial.neutralHeatKernel_nonnegative,
      `UV.ExpandedNeutralRadial.neutralHeatTailKernel_realization,
      `UV.ExpandedNeutralRadial.neutralRealHeat_integral_tail_kernel,
      `UV.ExpandedNeutralRadial.neutralHeatTailKernel_quadratic_bound,
      `UV.ExpandedPositiveHeatGreen.radialConstantOne_coe,
      `UV.ExpandedPositiveHeatGreen.radialConstantOne_nonnegative,
      `UV.ExpandedPositiveHeatGreen.bounded_kernel_integrable,
      `UV.ExpandedPositiveHeatGreen.bounded_kernel_mass,
      `UV.ExpandedPositiveHeatGreen.RadialHeatData.heatKernel_measurable,
      `UV.ExpandedPositiveHeatGreen.RadialHeatData.heatKernel_integrable_tail,
      `UV.ExpandedPositiveHeatGreen.RadialHeatData.heatKernel_lintegral_tail,
      `UV.ExpandedPositiveHeatGreen.RadialHeatData.heatKernel_lintegral_le_green,
      `UV.ExpandedPositiveHeatGreen.RadialHeatData.kernel_nonnegative,
      `UV.ExpandedPositiveHeatGreen.RadialHeatData.kernel_lintegral_mass,
      `UV.ExpandedPositiveHeatGreen.RadialHeatData.heatKernel_lintegral_mass,
      `UV.ExpandedPositiveHeatGreen.RadialHeatData.heatKernel_full_time_mass,
      `UV.ExpandedPositiveHeatGreen.RadialHeatData.heatKernel_lintegral_green,
      `UV.ExpandedPositiveHeatGreen.RadialHeatData.heatKernel_lintegral_initial,
      `UV.ExpandedPositiveHeatGreen.kernelOperator_charged,
      `UV.ExpandedPositiveHeatGreen.kernelRow_charged,
      `UV.ExpandedPositiveHeatGreen.exists_chargedRadialHeatData,
      `UV.ExpandedPositiveHeatGreen.exists_neutralRadialHeatData,
      `UV.ExpandedPositiveHeatGreen.neutralRadialHeatData_tail,
      `UV.ExpandedNeutralRadial.neutralForcing_left_zero_germ,
      `UV.ExpandedNeutralRadial.neutralForcing_right_continuous,
      `UV.ExpandedNeutralRadial.neutralForcing_primitives_continuous,
      `UV.ExpandedNeutralRadial.neutralForcing_applied_continuous,
      `UV.ExpandedNeutralRadial.neutralForcing_gradient_continuous,
      `UV.ExpandedNeutralRadial.neutralForcing_potential_energy_continuous,
      `UV.ExpandedNeutralRadial.neutralGreenApplied_smooth_interior,
      `UV.ExpandedNeutralRadial.neutralForcing_energy_identity,
      `UV.ExpandedNeutralRadial.neutralResponse_realization,
      `UV.ExpandedNeutralRadial.neutralResponse_differential_equation,
      `UV.ExpandedNeutralRadial.neutralResponse_smooth_interior,
      `UV.ExpandedNeutralRadial.neutralForcing_potential_integrable,
      `UV.ExpandedNeutralRadial.neutralForcing_energy,
      `UV.ExpandedNeutralRadial.neutralForcing_endpoint_bounds,
      `UV.ExpandedNeutralRadial.neutralComplexGreenReal_apply,
      `UV.ExpandedNeutralRadial.neutralComplexGreenReal_I,
      `UV.ExpandedNeutralRadial.neutralComplexGreen_apply,
      `UV.ExpandedNeutralRadial.realPart_neutralComplexGreen,
      `UV.ExpandedNeutralRadial.imagPart_neutralComplexGreen,
      `UV.ExpandedNeutralRadial.neutralComplexGreen_injective,
      `UV.ExpandedNeutralRadial.neutralComplexGreen_symmetric,
      `UV.ExpandedNeutralRadial.neutralComplexGreen_nonneg,
      `UV.ExpandedNeutralRadial.neutralComplexGreen_isPositive,
      `UV.ExpandedNeutralRadial.neutralComplexGreen_compact,
      `UV.ExpandedNeutralRadial.neutralComplexOperator_dense_domain,
      `UV.ExpandedNeutralRadial.neutralComplexOperator_selfAdjoint,
      `UV.ExpandedNeutralRadial.neutralComplexOperator_closed,
      `UV.ExpandedNeutralRadial.neutralComplexGreen_operator,
      `UV.ExpandedNeutralRadial.neutralComplexOperator_green,
      `UV.ExpandedNeutralRadial.neutralComplexOperator_nonneg,
      `UV.ExpandedNeutralRadial.neutralGreenSquareRoot_nonneg,
      `UV.ExpandedNeutralRadial.neutralGreenSquareRoot_sq,
      `UV.ExpandedNeutralRadial.neutralGreenSquareRoot_sq_apply,
      `UV.ExpandedNeutralRadial.neutralGreenSquareRoot_injective,
      `UV.ExpandedNeutralRadial.neutralGreenSquareRoot_symmetric,
      `UV.ExpandedNeutralRadial.neutralGreenSquareRoot_formDerivative,
      `UV.ExpandedNeutralRadial.neutralFormDerivative_dense_domain,
      `UV.ExpandedNeutralRadial.neutralFormDerivative_selfAdjoint,
      `UV.ExpandedNeutralRadial.neutralFormDerivative_closed,
      `UV.ExpandedNeutralRadial.neutralForm_graph_complete
    ] do
    unless env.contains name do throwError "Missing radial heat/neutral/preparation theorem {name}"
run_cmd do
  if ← Lean.MonadLog.hasErrors then
    throwError "Earlier source errors prevent the radial heat proof audit"
  let env ← Lean.getEnv
  for name in #[
      `UV.ExpandedNeutralRadial.neutralOperator_mem_form_domain,
      `UV.ExpandedNeutralRadial.neutralFormDerivative_operator,
      `UV.ExpandedNeutralRadial.neutralForm_nonneg,
      `UV.ExpandedNeutralRadial.neutralForm_represents_operator,
      `UV.ExpandedNeutralRadial.neutralForm_representation_converse,
      `UV.ExpandedNeutralRadial.neutralOperator_test_energy,
      `UV.ExpandedNeutralRadial.neutralComplexGreen_complexEmbed,
      `UV.ExpandedNeutralRadial.neutral_complex_test_inverse,
      `UV.ExpandedNeutralRadial.neutral_complex_test_mem,
      `UV.ExpandedNeutralRadial.neutralComplexOperator_on_test,
      `UV.ExpandedNeutralRadial.neutralComplexOperator_test_energy,
      `UV.ExpandedNeutralRadial.neutralOperatorFormParam_apply,
      `UV.ExpandedNeutralRadial.neutralFormGraph_eq_closure_operator_range,
      `UV.ExpandedNeutralRadial.neutralFormGraph_eq_closure_smooth_forcing,
      `UV.ExpandedNeutralRadial.neutralFormDerivative_tendsto_of_energy,
      `UV.ExpandedNeutralRadial.neutral_cutoff_scale_tendsto,
      `UV.ExpandedNeutralRadial.neutralCutoffGreenTest_l2_tendsto,
      `UV.ExpandedNeutralRadial.neutralCutoffGreenTest_energy_tendsto,
      `UV.ExpandedNeutralRadial.neutralComplexTestForm_coe,
      `UV.ExpandedNeutralRadial.neutralComplexTestForm_energy,
      `UV.ExpandedNeutralRadial.neutralComplexTestForm_graph_mem,
      `UV.ExpandedNeutralRadial.neutral_complex_forcing_form_energy,
      `UV.ExpandedNeutralRadial.neutral_smooth_forcing_graph_mem_closure,
      `UV.ExpandedNeutralRadial.neutral_friedrichs_form_core,
      `UV.ExpandedNeutralRadial.neutralComplexGreen_basis,
      `UV.ExpandedNeutralRadial.neutralComplexOperator_eigenbasis,
      `UV.ExpandedNeutralRadial.neutralComplexGreen_basis_coeff,
      `UV.ExpandedNeutralRadial.neutralComplexOperator_basis_coeff,
      `UV.ExpandedNeutralRadial.neutral_operator_form_spectral_energy,
      `UV.ExpandedNeutralRadial.neutralEigenmode_continuous,
      `UV.ExpandedNeutralRadial.neutralEigenmode_dirichlet,
      `UV.ExpandedNeutralRadial.neutralEigenmode_coe,
      `UV.ExpandedNeutralRadial.neutralEigenmode_green,
      `UV.ExpandedNeutralRadial.neutralGreenRow_pair,
      `UV.ExpandedNeutralRadial.neutralGreenRow_tip_norm_bound,
      `UV.ExpandedNeutralRadial.neutralResponse_linear_bound,
      `UV.ExpandedNeutralRadial.neutralEigenmode_linear_bound,
      `UV.ExpandedNeutralRadial.neutralGreenApplied_quadratic_bound,
      `UV.ExpandedNeutralRadial.neutralEigenmode_quadratic_bound,
      `UV.ExpandedNeutralRadial.neutralGreen_squared_row_bound,
      `UV.ExpandedNeutralRadial.neutralKernel_symm,
      `UV.ExpandedNeutralRadial.neutralKernel_measurable,
      `UV.ExpandedNeutralRadial.neutralGreen_bounds,
      `UV.ExpandedNeutralRadial.neutralGreen_tip_bound,
      `UV.ExpandedNeutralRadial.neutralKernel_tip_bound,
      `UV.ExpandedNeutralRadial.neutralKernel_bound,
      `UV.ExpandedNeutralRadial.neutralKernel_continuous,
      `UV.ExpandedNeutralRadial.neutralGreenOperator_coe,
      `UV.ExpandedNeutralRadial.neutralGreenOperator_symmetric,
      `UV.ExpandedNeutralRadial.neutralGreenOperator_compact,
      `UV.ExpandedNeutralRadial.neutralGreenOperator_square_columns,
      `UV.ExpandedNeutralRadial.neutralResponse_continuous,
      `UV.ExpandedNeutralRadial.neutralResponse_dirichlet,
      `UV.ExpandedNeutralRadial.neutralResponse_at_continuous,
      `UV.ExpandedNeutralRadial.neutral_inverse_on_test,
      `UV.ExpandedNeutralRadial.neutralGreenOperator_injective,
      `UV.ExpandedNeutralRadial.neutralOperator_selfAdjoint,
      `UV.ExpandedNeutralRadial.neutralOperator_dense_domain,
      `UV.ExpandedNeutralRadial.neutralOperator_closed,
      `UV.ExpandedNeutralRadial.neutralOperator_green,
      `UV.ExpandedNeutralRadial.neutralGreen_operator,
      `UV.ExpandedNeutralRadial.neutralOperator_test_mem,
      `UV.ExpandedNeutralRadial.neutralOperator_on_test,
      `UV.ExpandedNeutralRadial.neutralGreen_classical_mode,
      `UV.ExpandedNeutralRadial.neutralGreen_eigenvalue_pos,
      `UV.ExpandedNeutralRadial.neutralOperator_eigenbasis,
      `UV.ExpandedNeutralRadial.neutralGreen_spectral_form,
      `UV.ExpandedNeutralRadial.neutralGreen_nonneg,
      `UV.ExpandedNeutralRadial.neutralGreen_isPositive,
      `UV.ExpandedNeutralRadial.neutralOperator_nonneg,
      `UV.ExpandedHilbertSchmidt.adjoint_columns_bound,
      `UV.ExpandedHilbertSchmidt.adjoint_columns_eq,
      `UV.ExpandedHilbertSchmidt.left_comp_columns_bound,
      `UV.ExpandedHilbertSchmidt.right_comp_columns_bound,
      `UV.ExpandedHilbertSchmidt.right_comp_columns_pos,
      `UV.ExpandedHilbertSchmidt.positive_square_root,
      `UV.ExpandedHilbertSchmidt.bounded_positive_density,
      `UV.ExpandedBoundedRadialKernel.kernelRow_coe,
      `UV.ExpandedBoundedRadialKernel.kernelRow_uniform,
      `UV.ExpandedBoundedRadialKernel.kernelRow_pair,
      `UV.ExpandedBoundedRadialKernel.kernelOperator_coe,
      `UV.ExpandedBoundedRadialKernel.kernelOperator_symmetric,
      `UV.ExpandedBoundedRadialKernel.kernelOperator_square_columns,
      `UV.ExpandedBoundedRadialKernel.kernelOperator_compact
    ] do
    unless env.contains name do throwError "Missing radial heat/neutral/preparation theorem {name}"

run_cmd do
  if ← Lean.MonadLog.hasErrors then
    throwError "Earlier source errors prevent the radial heat proof audit"
  let env ← Lean.getEnv
  let names := env.constants.toList.filterMap fun (name, _) =>
    if (`UV.ExpandedNeutralRadial).isPrefixOf name ||
        (`UV.ExpandedRadialOperator).isPrefixOf name ||
        (`UV.ExpandedBoundedRadialKernel).isPrefixOf name ||
        (`UV.ExpandedHilbertSchmidt).isPrefixOf name ||
        (`UV.ExpandedSpectralHeat).isPrefixOf name ||
        (`UV.ExpandedPositiveHeatGreen).isPrefixOf name ||
        (`UV.ExpandedPositiveRadialKernel).isPrefixOf name ||
        name.toString.startsWith "_private.UV.ExpandedNeutralRadial" ||
        name.toString.startsWith "_private.UV.ExpandedRadialOperator" ||
        name.toString.startsWith "_private.UV.ExpandedBoundedRadialKernel" ||
        name.toString.startsWith "_private.UV.ExpandedHilbertSchmidt" ||
        name.toString.startsWith "_private.UV.ExpandedRadialHeatKernel"
      then some name else none
  let action : Lean.CollectAxioms.M Unit := do
    for name in names do Lean.CollectAxioms.collect name
  let (_, state) := (action.run env).run {}
  let allowed : Array Lean.Name := #[`propext, `Classical.choice, `Quot.sound]
  for name in state.axioms do
    unless allowed.contains name do throwError "Unapproved radial heat transitive axiom {name}"
  Lean.logInfo "Radial heat/neutral/preparation public roots: 210"
  Lean.logInfo m!"Radial heat/neutral/preparation compiled declarations: {names.length}"
  Lean.logInfo m!"Radial heat/neutral/preparation transitive axioms: {state.axioms.toList}"
