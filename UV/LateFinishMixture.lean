import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-! Distributional magnetic mixture. Test the simple pole against φ and
the double pole against −φ'. The spectral measure may have atoms. -/
noncomputable section
namespace UV.LateFinish
open MeasureTheory Real Filter Set

def magneticShift (b : ℝ) (n : ℕ) := 4*(2*(n:ℝ)+1)*b

/-- The factor s/4 is the specified normalization of each contact. -/
def contactTest (b : ℝ) (φ : ℝ → ℝ) (n : ℕ) (s : ℝ) :=
  let S := s+magneticShift b n
  s/4*(3*b*√(s/4))*(S/4)^(-(5/2:ℝ))*(φ S-2*S/3*deriv φ S)

/-- Pair the translated derivative of s^(3/2) dρ(s) with 8bφ(S)/S^(3/2).
The derivative hits the test, not the input spectral weight. -/
def translatedTest (b : ℝ) (φ : ℝ → ℝ) (n : ℕ) (s : ℝ) :=
  -s^(3/2:ℝ) * deriv (fun y =>
    8*b*(y+magneticShift b n)^(-(3/2:ℝ))*φ (y+magneticShift b n)) s

private theorem contact_eq {b : ℝ} (hb : 0<b) {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ 1 φ) (n : ℕ) {s : ℝ} (hs : 0<s) :
    contactTest b φ n s = translatedTest b φ n s := by
  let d := magneticShift b n
  have hd : 0<d := by unfold d magneticShift; positivity
  have hp : 0<s+d := by positivity
  have h := (hasDerivAt_id' s).add_const d
  have h' := ((h.rpow_const (p:= -(3/2:ℝ)) (Or.inl hp.ne')).const_mul (8*b)).mul
    (((hφ.differentiable le_rfl) (s+d)).hasDerivAt.comp s h)
  have e₁ (t : ℝ) (ht : 0<t) : t^(3/2:ℝ)=t*√t := by
    rw [show (3/2:ℝ)=1+1/2 by norm_num,Real.rpow_add ht,Real.rpow_one,Real.sqrt_eq_rpow]
  have e₂ (t : ℝ) (ht : 0<t) : t^(-(5/2:ℝ))=(t*(t*√t))⁻¹ := by
    rw [Real.rpow_neg ht.le,show (5/2:ℝ)=1+3/2 by norm_num,Real.rpow_add ht,Real.rpow_one,e₁ t ht]
  have de : deriv (fun y => 8*b*(y+d)^(-(3/2:ℝ))*φ (y+d)) s =
      8*b*(1*(-(3/2:ℝ))*(s+d)^(-(3/2:ℝ)-1))*φ (s+d)+
        8*b*(s+d)^(-(3/2:ℝ))*(deriv φ (s+d)*1) := h'.deriv
  unfold contactTest translatedTest
  dsimp only
  rw [de,e₁ s hs,show -(3/2:ℝ)-1= -(5/2:ℝ) by norm_num,e₂ (s+d) hp,
    e₂ ((s+d)/4) (by positivity),Real.rpow_neg hp.le,e₁ (s+d) hp,Real.sqrt_div hs.le,Real.sqrt_div hp.le]
  norm_num
  field_simp
  ring

theorem magnetic_mixture {b s₀ : ℝ} (hb : 0<b) (hs : 0<s₀)
    (ρ : Measure ℝ) [IsFiniteMeasureOnCompacts ρ]
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) :
    (∀ n,IntegrableOn (contactTest b φ n) (Ici s₀) ρ ∧
      IntegrableOn (translatedTest b φ n) (Ici s₀) ρ) ∧
    HasSum (fun n => ∫ s in Ici s₀,contactTest b φ n s ∂ρ)
      (∑' n, ∫ s in Ici s₀,translatedTest b φ n s ∂ρ) := by
  obtain ⟨R,r⟩ := (hc.isCompact.union hc.deriv.isCompact).bddAbove
  have hzero (n : ℕ) (s : ℝ) (h : R<s+magneticShift b n) : contactTest b φ n s = 0 := by
    have a : φ (s+magneticShift b n)=0 := by
      by_contra hn
      exact h.not_ge (r (Or.inl (subset_closure hn)))
    have c : deriv φ (s+magneticShift b n)=0 := by
      by_contra hn
      exact h.not_ge (r (Or.inr (subset_closure hn)))
    simp [contactTest,a,c]
  have e (n) : EqOn (contactTest b φ n) (translatedTest b φ n) (Ici s₀) :=
    fun _ h => contact_eq hb hφ n (hs.trans_le h)
  constructor
  · intro n
    have h : IntegrableOn (contactTest b φ n) (Ici s₀) ρ := by
      have hd : 0<magneticShift b n := by unfold magneticShift; positivity
      have c : ContinuousOn (contactTest b φ n) (Icc s₀ R) := by
        have hc' := hφ.continuous_deriv le_rfl
        have hφ' := hφ.continuous
        intro x hx
        have hp := hs.trans_le hx.1
        apply ContinuousAt.continuousWithinAt
        unfold contactTest
        dsimp only
        fun_prop (disch := first | positivity | left; positivity)
      have i := (integrable_indicator_iff (μ:=ρ) measurableSet_Icc).mpr (c.integrableOn_compact isCompact_Icc)
      refine i.integrableOn.congr_fun ?_ measurableSet_Ici
      intro s h
      by_cases le : s ≤ R
      · exact indicator_of_mem (show s∈Icc s₀ R from ⟨h,le⟩) _
      · rw [indicator_of_notMem (show s∉Icc s₀ R from fun m => le m.2),hzero n s (by linarith)]
    exact ⟨h,h.congr_fun (e n) measurableSet_Ici⟩
  obtain ⟨N,hN⟩ := exists_nat_gt (R/(4*b))
  have h : Summable (fun n => ∫ s in Ici s₀,contactTest b φ n s ∂ρ) := by
    apply summable_of_ne_finset_zero (s:=Finset.range N)
    intro n hn
    have lt : R<(n:ℝ)*(4*b) := (div_lt_iff₀ (by positivity)).mp
      (hN.trans_le (Nat.cast_le.mpr (Nat.le_of_not_gt (by simpa using hn))))
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro s h
    refine hzero n s ?_
    have := hs.trans_le h
    unfold magneticShift
    nlinarith [Nat.cast_nonneg (α:=ℝ) n]
  have eqn (n) : (∫ s in Ici s₀,contactTest b φ n s ∂ρ) =
      ∫ s in Ici s₀,translatedTest b φ n s ∂ρ := setIntegral_congr_fun measurableSet_Ici (e n)
  rw [←tsum_congr eqn]
  exact h.hasSum

end UV.LateFinish
