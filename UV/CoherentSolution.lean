import UV.CoherentFlow

/-! Existence and uniqueness of the full-space heat solution on every state reached by an ordered sequence of arbitrary real kicks. -/

noncomputable section
open Real Set Filter MeasureTheory
open scoped ENNReal Topology RealInnerProductSpace
namespace UV.CoherentVisit
open UV.SewnOverlap
variable {n h : ℕ} {w T : ℝ}



theorem mass_pos (hw : 0<w) (n : ℕ) : 0<mass w n := by unfold mass;positivity
theorem normC_pos (hw : 0<w) (n : ℕ) : 0<normC w n :=
  inv_pos.mpr (Real.sqrt_pos.mpr (mass_pos hw _))

theorem bound (hw : 0<w) (k x : Space n) (ht : 0≤T) :
    ‖evolved w k T x‖ ≤ normC w n * exp (-(w/2*‖x‖^2)) := by
  have he : exponent w k T ≤ 0 := by
    have h := spread_nn hw ht
    unfold exponent energy
    rw [neg_mul]
    exact sub_nonpos.mpr (le_trans (neg_nonpos.mpr (by positivity)) (by positivity))
  rw [evolved,norm_mul,Complex.norm_real,Real.norm_of_nonneg (exp_pos _).le]
  refine le_trans (mul_le_of_le_one_left (norm_nonneg _) (exp_le_one_iff.mpr he)) ?_
  rw [state,norm_mul,Complex.norm_real,Real.norm_of_nonneg (normC_pos hw n).le,
    Complex.norm_exp,Complex.add_re,Complex.ofReal_re,Complex.mul_I_re,Complex.ofReal_im]
  apply le_of_eq
  ring_nf

theorem heated (hw : 0<w) (c : ℂ) (k : Space n) :
    Solution w (fun t x => c * evolved w k t x) := by
  refine ⟨?_,?_,?_⟩
  · unfold Function.uncurry evolved exponent energy spread drift state
    fun_prop
  · intro T ε he
    have lim : Tendsto (fun r : ℝ => ‖c‖*(normC w n * exp (-(w/2*r^2)))) atTop (𝓝 0) := by
      have hl := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
        ((tendsto_pow_atTop (by decide : (2:ℕ)≠0)).const_mul_atTop (half_pos hw)))
      simpa [Function.comp_def] using (hl.const_mul (normC w n)).const_mul ‖c‖
    obtain ⟨R,hR⟩ := eventually_atTop.1 (lim.eventually (gt_mem_nhds he))
    refine ⟨R,fun t ht x hx => ?_⟩
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_left (bound hw k x ht.1) (norm_nonneg c)).trans (hR _ hx).le
  intro t _ x
  let a := (exp (exponent w k t):ℂ)
  let q := drift w t • k
  refine ⟨fun i y => c*(a*(J w q x i y*state w q (x+y • axis i))),
    fun i => c*(a*((J w q x i 0^2-w)*state w q x)), fun i s =>
      ((state_d w q x i s).const_mul a).const_mul c,fun i =>
      ((state_dd w q x i).const_mul a).const_mul c,?_⟩
  rw [←Finset.mul_sum,←mul_smul_comm,←mul_smul_comm,←mul_sub]
  exact (time_spatial hw k x t).const_mul c

theorem evolved_zero (w : ℝ) (k : Space n) (x : Space n) :
    evolved w k 0 x=state w k x := by simp [evolved,exponent,spread,drift0]

theorem unique_evolution (hw : 0<w) (c : ℂ) (k : Space n)
    {f : ℝ → Space n → ℂ} (hf : Solution w f) (h₀ : ∀ x,f 0 x=c*state w k x)
    (ht : 0≤T) (x : Space n) : f T x=c*evolved w k T x :=
  congrFun (hf.unique (heated hw c k) (funext fun y => by rw [h₀,evolved_zero]) ht) x

end UV.CoherentVisit
