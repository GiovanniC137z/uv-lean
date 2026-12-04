import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Bounded spectral multipliers on an actual Hilbert basis. This file
constructs the operators on the full Hilbert space, rather than merely
specifying their action on individual eigenvectors. -/

noncomputable section

open Filter
open scoped ENNReal InnerProductSpace Topology

namespace UV.ExpandedRadialOperator

variable {ι 𝕜 E : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

private theorem sequence_mul_square_bound (w : ι → 𝕜) (hw : ∀ i, ‖w i‖ ≤ 1)
    (x : ℓ²(ι, 𝕜)) (i : ι) : ‖w i * x i‖^2 ≤ ‖x i‖^2 := by
  apply pow_le_pow_left₀ (norm_nonneg _)
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (hw i)

private theorem sequence_mul_mem (w : ι → 𝕜) (hw : ∀ i, ‖w i‖ ≤ 1)
    (x : ℓ²(ι, 𝕜)) : Memℓp (fun i => w i * x i) 2 := by
  apply memℓp_gen
  have hs : Summable (fun i => ‖x i‖^2) := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
      (lp.memℓp x).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
    Summable.of_nonneg_of_le (fun i => sq_nonneg ‖w i * x i‖)
      (sequence_mul_square_bound w hw x) hs

private def sequenceMultiplierLinear (w : ι → 𝕜) (hw : ∀ i, ‖w i‖ ≤ 1) :
    ℓ²(ι, 𝕜) →ₗ[𝕜] ℓ²(ι, 𝕜) where
  toFun x := ⟨fun i => w i * x i, sequence_mul_mem w hw x⟩
  map_add' x y := by
    apply lp.ext
    funext i
    change w i * (x i + y i) = w i * x i + w i * y i
    ring
  map_smul' k x := by
    apply lp.ext
    funext i
    change w i * (k * x i) = k * (w i * x i)
    ring

private theorem sequenceMultiplierLinear_norm (w : ι → 𝕜) (hw : ∀ i, ‖w i‖ ≤ 1)
    (x : ℓ²(ι, 𝕜)) : ‖sequenceMultiplierLinear w hw x‖ ≤ ‖x‖ := by
  apply lp.norm_le_of_forall_sum_le (by norm_num) (norm_nonneg _)
  intro s
  have hs := lp.sum_rpow_le_norm_rpow (by norm_num : 0 < (2 : ℝ≥0∞).toReal) x s
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hs ⊢
  apply le_trans _ hs
  apply Finset.sum_le_sum
  intro i _
  exact sequence_mul_square_bound w hw x i

def sequenceMultiplier (w : ι → 𝕜) (hw : ∀ i, ‖w i‖ ≤ 1) :
    ℓ²(ι, 𝕜) →L[𝕜] ℓ²(ι, 𝕜) :=
  (sequenceMultiplierLinear w hw).mkContinuous 1
    (fun x => by simpa only [one_mul] using sequenceMultiplierLinear_norm w hw x)

theorem sequenceMultiplier_apply (w : ι → 𝕜) (hw : ∀ i, ‖w i‖ ≤ 1)
    (x : ℓ²(ι, 𝕜)) (i : ι) : sequenceMultiplier w hw x i = w i * x i := rfl

theorem sequenceMultiplier_norm (w : ι → 𝕜) (hw : ∀ i, ‖w i‖ ≤ 1)
    (x : ℓ²(ι, 𝕜)) : ‖sequenceMultiplier w hw x‖ ≤ ‖x‖ :=
  sequenceMultiplierLinear_norm w hw x

def spectralMultiplier (b : HilbertBasis ι 𝕜 E)
    (w : ι → 𝕜) (hw : ∀ i, ‖w i‖ ≤ 1) : E →L[𝕜] E :=
  b.repr.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((sequenceMultiplier w hw).comp b.repr.toContinuousLinearEquiv.toContinuousLinearMap)

theorem spectralMultiplier_repr (b : HilbertBasis ι 𝕜 E)
    (w : ι → 𝕜) (hw : ∀ i, ‖w i‖ ≤ 1) (x : E) (i : ι) :
    b.repr (spectralMultiplier b w hw x) i = w i * b.repr x i := by
  change b.repr (b.repr.symm (sequenceMultiplier w hw (b.repr x))) i = _
  rw [LinearIsometryEquiv.apply_symm_apply, sequenceMultiplier_apply]

theorem spectralMultiplier_norm (b : HilbertBasis ι 𝕜 E)
    (w : ι → 𝕜) (hw : ∀ i, ‖w i‖ ≤ 1) (x : E) :
    ‖spectralMultiplier b w hw x‖ ≤ ‖x‖ := by
  change ‖b.repr.symm (sequenceMultiplier w hw (b.repr x))‖ ≤ ‖x‖
  rw [b.repr.symm.norm_map]
  exact (sequenceMultiplier_norm w hw (b.repr x)).trans_eq (b.repr.norm_map x)

theorem spectralMultiplier_on_basis (b : HilbertBasis ι 𝕜 E)
    (w : ι → 𝕜) (hw : ∀ i, ‖w i‖ ≤ 1) (i : ι) :
    spectralMultiplier b w hw (b i) = w i • b i := by
  classical
  apply b.repr.injective
  apply lp.ext
  funext j
  rw [spectralMultiplier_repr]
  simp only [b.repr_self, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  by_cases h : j = i
  · subst j
    simp
  · simp [lp.single_apply, h]

theorem spectralMultiplier_one (b : HilbertBasis ι 𝕜 E) :
    spectralMultiplier b (fun _ => 1) (fun _ => by simp) = ContinuousLinearMap.id 𝕜 E := by
  ext x
  apply b.repr.injective
  apply lp.ext
  funext i
  rw [spectralMultiplier_repr]
  simp

theorem spectralMultiplier_mul (b : HilbertBasis ι 𝕜 E)
    (v w : ι → 𝕜) (hv : ∀ i, ‖v i‖ ≤ 1) (hw : ∀ i, ‖w i‖ ≤ 1)
    (hvw : ∀ i, ‖v i * w i‖ ≤ 1) :
    spectralMultiplier b (fun i => v i * w i) hvw =
      (spectralMultiplier b v hv).comp (spectralMultiplier b w hw) := by
  ext x
  apply b.repr.injective
  apply lp.ext
  funext i
  simp only [ContinuousLinearMap.comp_apply, spectralMultiplier_repr]
  ring

/-- Pointwise convergence of uniformly contractive coefficients gives
strong convergence of the operators on every Hilbert-space vector. -/
theorem spectralMultiplier_tendsto {α : Type*} {l : Filter α}
    (b : HilbertBasis ι 𝕜 E) (w : α → ι → 𝕜) (w0 : ι → 𝕜)
    (hw : ∀ a i, ‖w a i‖ ≤ 1) (hw0 : ∀ i, ‖w0 i‖ ≤ 1)
    (hlim : ∀ i, Tendsto (fun a => w a i) l (𝓝 (w0 i))) (x : E) :
    Tendsto (fun a => spectralMultiplier b (w a) (hw a) x) l
      (𝓝 (spectralMultiplier b w0 hw0 x)) := by
  let z := b.repr x
  have hs : Summable (fun i => 4 * ‖z i‖^2) := by
    have h : Summable (fun i => ‖z i‖^2) := by
      simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
        (lp.memℓp z).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
    exact h.mul_left 4
  have hpoint (i : ι) : Tendsto (fun a => ‖(w a i - w0 i) * z i‖^2) l (𝓝 (0 : ℝ)) := by
    simpa only [sub_self, zero_mul, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)] using
      (((hlim i).sub_const (w0 i)).mul_const (z i)).norm.pow 2
  have hbound : ∀ a i, ‖‖(w a i - w0 i) * z i‖^2‖ ≤ 4 * ‖z i‖^2 := by
    intro a i
    rw [Real.norm_of_nonneg (sq_nonneg _), norm_mul, mul_pow]
    have hh : ‖w a i - w0 i‖ ≤ 2 :=
      (norm_sub_le _ _).trans (by linarith [hw a i, hw0 i])
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hh 2
    norm_num at hsq
    exact mul_le_mul_of_nonneg_right hsq (sq_nonneg ‖z i‖)
  have hsum := tendsto_tsum_of_dominated_convergence hs hpoint
    (Eventually.of_forall hbound)
  have hnorm (a : α) :
      ‖spectralMultiplier b (w a) (hw a) x - spectralMultiplier b w0 hw0 x‖^2 =
        ∑' i, ‖(w a i - w0 i) * z i‖^2 := by
    rw [← b.repr.norm_map]
    have hn := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
      (b.repr (spectralMultiplier b (w a) (hw a) x - spectralMultiplier b w0 hw0 x))
    simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hn
    rw [hn]
    apply tsum_congr
    intro i
    rw [map_sub, lp.coeFn_sub, Pi.sub_apply, spectralMultiplier_repr, spectralMultiplier_repr]
    dsimp [z]
    rw [sub_mul]
  have hsq : Tendsto
      (fun a => ‖spectralMultiplier b (w a) (hw a) x - spectralMultiplier b w0 hw0 x‖^2)
      l (𝓝 (0 : ℝ)) := by
    simpa only [hnorm, tsum_zero] using hsum
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have h := Real.continuous_sqrt.continuousAt.tendsto.comp hsq
  simpa only [Function.comp_def, Real.sqrt_sq_eq_abs, abs_norm, Real.sqrt_zero] using h

end UV.ExpandedRadialOperator
