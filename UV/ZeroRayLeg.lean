import UV.ZeroRayDifference
import UV.RelativeChordSoftLimit

/-! Real transfer derivatives of the undamped massive Dirac inverse.
The geometric width belongs to the Wilson marks only. -/

noncomputable section
open Real UV.SectorPlane UV.HeatMaxwell UV.HeatLinkMarks
open scoped Matrix.Norms.L2Operator
namespace UV.RayDifference

def leg (m : ℝ) (k v : OSFourSpace) (t : ℝ) := propagator m 0 (k + t • v)

theorem leg_diff {m : ℝ} (hm : 0 < m) (k v : OSFourSpace) :
    Differentiable ℝ (leg m k v) := by
  have hn (p : OSFourSpace) : freeDiracNumerator m p =
      -compressedCliffordVertex p + (m : ℂ) • 1 := by
    simp [freeDiracNumerator, compressedCliffordVertex, neg_smul]
  have h : Differentiable ℝ (freeDiracPropagator m) := by
    unfold freeDiracPropagator
    simp_rw [hn]
    have hc : Differentiable ℝ (fun k : OSFourSpace => ((‖k‖ ^ 2 + m ^ 2 : ℝ) : ℂ)) := by
      exact Complex.ofRealCLM.differentiable.comp
        (show Differentiable ℝ (fun k : OSFourSpace => ‖k‖ ^ 2 + m ^ 2) from by
          simp_rw [← real_inner_self_eq_norm_sq]
          exact (differentiable_id.inner ℝ differentiable_id).add (differentiable_const _))
    have hnz (x : OSFourSpace) : ((‖x‖ ^ 2 + m ^ 2 : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (by positivity)
    have hv : Differentiable ℝ (fun k : OSFourSpace =>
        -compressedCliffordVertex k + (m : ℂ) • (1 : DiracMatrix)) :=
      compressedCliffordVertex.differentiable.neg.add (differentiable_const _)
    exact (hc.inv hnz).smul hv
  unfold leg
  simp_rw [relative_chord_free_leg hm]
  exact h.comp (by fun_prop : Differentiable ℝ (fun t : ℝ => k + t • v))

theorem leg_deriv {m : ℝ} (hm : 0 < m) (k v : OSFourSpace) (t : ℝ) :
    HasDerivAt (leg m k v)
      (leg m k v t * (-compressedCliffordVertex v) * leg m k v t) t := by
  let a := fun s : ℝ => freeDiracSymbol m (k + s • v)
  let b := leg m k v
  let c := compressedCliffordVertex v
  have h₁ (s : ℝ) : a s * b s = 1 := by
    dsimp only [a,b,leg]
    rw [relative_chord_free_leg hm, freeDiracSymbol_mul_propagator hm]
  have h₂ : b t * a t = 1 := by
    dsimp only [a,b,leg]
    rw [relative_chord_free_leg hm, freeDiracPropagator_mul_symbol hm]
  have hp : HasDerivAt (fun s : ℝ => k + s • v) v t := by
    simpa only [one_smul] using ((hasDerivAt_id' t).smul_const v).const_add k
  have ha : HasDerivAt a c t :=
    (compressedCliffordVertex.hasFDerivAt.comp_hasDerivAt t hp).add_const
      ((m : ℂ) • (1 : DiracMatrix))
  have hb : HasDerivAt b (deriv b t) t := (leg_diff hm k v t).hasDerivAt
  have hp' := ha.fun_mul hb
  rw [show (fun s => a s * b s) = (fun _ => (1 : DiracMatrix)) from funext h₁] at hp'
  have he := hp'.unique (hasDerivAt_const t (1 : DiracMatrix))
  have he' := congrArg (fun x => b t * x) he
  dsimp only at he'
  rw [mul_add, ← mul_assoc, ← mul_assoc, h₂, one_mul, mul_zero] at he'
  have hd : deriv b t = b t * (-c) * b t := by
    rw [mul_neg, neg_mul]
    exact eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact he')
  rw [hd] at hb
  exact hb

theorem leg_good {m : ℝ} (hm : 0 < m) (n : ℕ) (v : OSFourSpace) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k, Good n (leg m k v) C := by
  have h0 (k : OSFourSpace) (t : ℝ) : ‖leg m k v t‖ ≤ m⁻¹ :=
    propagator_norm hm 0 _
  induction n with
  | zero => exact ⟨m⁻¹, by positivity, fun k t _ => h0 k t⟩
  | succ n ih =>
    obtain ⟨C,hC,H⟩ := ih
    let A := -compressedCliffordVertex v
    refine ⟨m⁻¹ + 2 ^ n * (2 ^ n * C * ‖A‖) * C, by positivity, fun k => ?_⟩
    exact ⟨fun t _ => (h0 k t).trans (le_add_of_nonneg_right (by positivity)),
      fun t => leg m k v t * A * leg m k v t, fun t _ => leg_deriv hm k v t,
      relax (mul (mul (H k) (constant n A le_rfl)) (H k))
        (le_add_of_nonneg_left (by positivity))⟩

theorem readout_good (n : ℕ) {r : ℝ} (hr : 0 < r) (h1 : r ≤ 1) :
    Good n (fun t => exp (-(2 * r * t))) (2 ^ n * exp 2) := by
  have hv (t : ℝ) (ht : t ∈ window) : ‖exp (-(2 * r * t))‖ ≤ exp 2 := by
    rw [Real.norm_of_nonneg (exp_pos _).le, exp_le_exp]
    nlinarith [mul_lt_mul_of_pos_left ht.1 hr]
  induction n with
  | zero => rw [pow_zero,one_mul]; exact hv
  | succ n ih =>
    have hd (t : ℝ) : HasDerivAt (fun t => exp (-(2 * r * t)))
        (-(2 * r) * exp (-(2 * r * t))) t := by
      simpa only [mul_one, mul_comm (exp _)] using
        (((hasDerivAt_id' t).const_mul (2 * r)).neg.exp)
    refine ⟨fun t ht => (hv t ht).trans (le_mul_of_one_le_left (exp_pos _).le
      (one_le_pow₀ (by norm_num))), fun t => -(2 * r) * exp (-(2 * r * t)), fun t _ => hd t, ?_⟩
    rw [pow_succ]
    have hu : (‖-(2 * r)‖ : ℝ) ≤ 2 := by rw [norm_neg, Real.norm_of_nonneg (by positivity)]; linarith
    have hm := post ih (ContinuousLinearMap.mul ℝ ℝ (-(2 * r)))
    apply relax hm
    have hn : ‖ContinuousLinearMap.mul ℝ ℝ (-(2 * r))‖ ≤ 2 :=
      (ContinuousLinearMap.opNorm_le_bound _ (by norm_num) (fun x => by
        change ‖-(2 * r) * x‖ ≤ 2 * ‖x‖
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right hu (norm_nonneg _)))
    exact (mul_le_mul_of_nonneg_right hn (by positivity)).trans_eq (by ring)

end UV.RayDifference
