import UV.SwitchedFinishResponse

/-! Electric derivatives of the integrated marked coefficients,
including the explicit coupling of the background phase. -/
noncomputable section
namespace UV.ClosedReturn
open UV.OpticalPairVolume UV.SeamResummed UV.RevisionSpectrum
open UV.NeutralTipMaxwell UV.NeutralTipPair UV.SectorPlane UV.NeutralTipCharge
open MeasureTheory Real Set Filter ProbabilityTheory
open scoped RealInnerProductSpace ENNReal NNReal Topology ContDiff

attribute [local instance] Real.fact_zero_lt_one
variable {T d κ m : ℝ} {ℓ:ℤ} {j:ℕ}

private theorem switch_diff_entry (hT:0<T) (d:ℝ) (ℓ:ℤ) (n:ℕ) (B:Fin j→SlabProbe T)
    (e:ℝ) (A:SlabProbe T) (q:ReturnHistory T) :
    HasDerivAt (fun x:ℝ=>switchEntry hT d ℓ n B x A q)
      ((-2*(e:ℂ))*switchEntry hT d ℓ (n+1) B e A q +
        Complex.I*switchEntry hT d ℓ n (Fin.cons A B) e A q) e := by
  have e₁ := ((((hasDerivAt_id' e).pow 2).mul_const (returnCost d q)).neg.exp).ofReal_comp
  have e₂ := (((hasDerivAt_id' e).mul_const (switchLinear hT d q A)).ofReal_comp.mul_const Complex.I).cexp
  unfold switchEntry
  rw [switch_mark_cons]
  convert ((e₁.const_mul _).mul e₂) using 1
  simp only [Pi.neg_apply, Pi.pow_apply]
  push_cast;ring

set_option maxHeartbeats 1100000 in
theorem switch_response_electric (hT:0<T) (hd:0<d) (hk:0<κ) (hm:0<m) (hl:ℓ≠0)
    (n:ℕ) (B:Fin j→SlabProbe T) (e:ℝ) (A:SlabProbe T) :
    HasDerivAt (fun x:ℝ=>switchResponse hT d κ m ℓ n B x A)
      ((-2*(e:ℂ))*switchResponse hT d κ m ℓ (n+1) B e A +
        Complex.I*switchResponse hT d κ m ℓ n (Fin.cons A B) e A) e := by
  let μ := returnLaw hT d κ m
  let F (x:ℝ) := switchEntry hT d ℓ n B x A
  let J := Fin.cons (α:=fun _=>SlabProbe T) A B
  let G (x:ℝ) (q:ReturnHistory T) := (-2*(x:ℂ))*switchEntry hT d ℓ (n+1) B x A q +
    Complex.I*switchEntry hT d ℓ n J x A q
  let K := ‖(-2:ℂ)‖*(1+‖e‖)
  let U (q:ReturnHistory T) := K*‖switchKill ℓ q * returnCost d q^(n+1) * switchMark hT d B q‖ +
    ‖Complex.I‖*‖switchKill ℓ q * returnCost d q^n * switchMark hT d J q‖
  have i : Integrable U μ := ((switched_moments hT hd hk hm hl (n+1) B).norm.const_mul K).add
    ((switched_moments hT hd hk hm hl n J).norm.const_mul _)
  have bounds : ∀ᵐ q ∂μ,∀ x∈Metric.ball e 1,‖G x q‖≤U q := by
    apply ae_of_all
    intro q x hx
    rw [Metric.mem_ball,dist_eq_norm] at hx
    have px : ‖x‖≤1+‖e‖ := by linarith [norm_sub_norm_le x e]
    have pe : ‖-2*(x:ℂ)‖≤K := by
      rw [norm_mul,Complex.norm_real]
      exact mul_le_mul_of_nonneg_left px (norm_nonneg _)
    unfold G U
    apply (norm_add_le _ _).trans
    rw [norm_mul,norm_mul Complex.I]
    exact add_le_add (mul_le_mul pe (switch_entry_norm hT hd ℓ (n+1) B _ _ q)
      (norm_nonneg _) (by unfold K;positivity))
      (mul_le_mul_of_nonneg_left (switch_entry_norm hT hd ℓ n J x A q) (norm_nonneg _))
  have ic := (switch_entry_integrable hT hd hk hm hl (n+1) B e A).const_mul (-2*(e:ℂ))
  have ip := (switch_entry_integrable hT hd hk hm hl n J e A).const_mul Complex.I
  have main := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F:=F) (F':=G) (x₀:=e)
    (bound:=U) (by norm_num : (0:ℝ)<1) (.of_forall fun _=>
      (switched_entry_meas hT hd ℓ n B _ A).aestronglyMeasurable)
    (switch_entry_integrable hT hd hk hm hl n B e A) (ic.add ip).aestronglyMeasurable bounds i
      (.of_forall fun q x _=>switch_diff_entry hT d ℓ n B x A q)).2
  unfold G at main
  rw [integral_add ic ip,integral_const_mul,integral_const_mul] at main
  exact main

theorem switch_response_smooth (hT:0<T) (hd:0<d) (hk:0<κ) (hm:0<m) (hl:ℓ≠0)
    (A:SlabProbe T) (k:ℕ) :
    ∀ n:ℕ, ∀ (j:ℕ) (B:Fin j→SlabProbe T),
    ContDiff ℝ k (fun x:ℝ=>switchResponse hT d κ m ℓ n B x A) := by
  induction k with
  | zero =>
    intro n j B
    exact contDiff_zero.mpr (continuous_iff_continuousAt.mpr fun x=>
      (switch_response_electric hT hd hk hm hl n B x A).continuousAt)
  | succ k ih =>
    intro n j B
    have h := switch_response_electric hT hd hk hm hl n B
    rw [Nat.cast_succ,contDiff_succ_iff_deriv]
    refine ⟨fun x=>(h x A).differentiableAt,?_,?_⟩
    · simp
    · simp_rw [funext fun x=>(h x A).deriv]
      exact (ContDiff.mul (contDiff_const.mul Complex.ofRealCLM.contDiff) (ih (n+1) j B)).add
        (ContDiff.mul contDiff_const (ih n _ (Fin.cons A B)))

end UV.ClosedReturn
