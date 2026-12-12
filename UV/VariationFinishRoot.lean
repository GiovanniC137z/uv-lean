import UV.VariationFinishSquare
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! Differentiability of the positive square root from a gap at the base point.
Only nonnegative spectrum is required at nearby parameters. The square root
is not assumed continuous or differentiable a priori. -/
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology
namespace UV.VariationFinish

variable {E : Type*} [NormedRing E] [NormedAlgebra ℝ E] [CompleteSpace E]

def pairHeat (G H : ℝ → E) (V : E) (t : ℝ) := G t * V * H t

omit [NormedAlgebra ℝ E] [CompleteSpace E] in
theorem pairHeat_bound {G H : ℝ → E} {a : ℝ} (g : Contractive G) (h : ∀ t, 0 ≤ t → ‖H t‖ ≤ exp (-t*a))
    (V : E) (t : ℝ) (ht : 0 ≤ t) :
    ‖pairHeat G H V t‖ ≤ ‖V‖ * exp (-a*t) := by
  apply (triple ..).trans
  calc
    _ ≤ 1*‖V‖*exp (-t*a) := by gcongr <;> first | exact g t ht | exact h t ht
    _ = _ := by rw [one_mul,neg_mul,mul_comm t a,neg_mul]

theorem pairHeat_deriv (B A V : E) (t : ℝ) :
    HasDerivAt (pairHeat (heat B) (heat A) V) (-pairHeat (heat B) (heat A) (B*V+V*A) t) t := by
  have h₁ : HasDerivAt (fun v => heat B v) (-(heat B t * B)) t := by
    simpa [heat,Function.comp_def] using (hasDerivAt_exp_smul_const B (-t)).scomp t
      ((hasDerivAt_id' t).neg)
  have h₂ : HasDerivAt (fun v => heat A v) (-(A * heat A t)) t := by
    simpa [heat,Function.comp_def] using (hasDerivAt_exp_smul_const' A (-t)).scomp t
      ((hasDerivAt_id' t).neg)
  convert (h₁.mul_const V).mul h₂ using 1
  unfold pairHeat
  noncomm_ring

theorem sylvester_pair {B A V Q : E} {a : ℝ} (ha : 0 < a) (g : Contractive (heat B)) (h : Gap A a)
    (hs : B*V+V*A = Q) :
    IntegrableOn (pairHeat (heat B) (heat A) Q) (Ioi 0) ∧
    V = (∫ t in Ioi (0:ℝ), pairHeat (heat B) (heat A) Q t) ∧ ‖V‖ ≤ ‖Q‖/a := by
  have hp : -a < 0 := by linarith
  have hi := (integrableOn_exp_mul_Ioi hp 0).const_mul ‖Q‖
  have he : ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)),
      ‖pairHeat (heat B) (heat A) Q t‖ ≤ ‖Q‖*exp (-a*t) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact pairHeat_bound g h Q t (le_of_lt ht)
  have hc : Continuous (pairHeat (heat B) (heat A) Q) :=
    ((heat_time B).mul continuous_const).mul (heat_time A)
  have hint : IntegrableOn (pairHeat (heat B) (heat A) Q) (Ioi 0) :=
    hi.mono' hc.aestronglyMeasurable he
  have hd (t : ℝ) (_ht : t ∈ Ici (0:ℝ)) :
      HasDerivAt (pairHeat (heat B) (heat A) V) (-pairHeat (heat B) (heat A) Q t) t := by
    rw [← hs]; exact pairHeat_deriv _ _ _ _
  have ht : Tendsto (pairHeat (heat B) (heat A) V) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have ht' := (tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg hp)).const_mul ‖V‖
    rw [mul_zero] at ht'
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht'
      (Eventually.of_forall fun _ => norm_nonneg _)
      ((eventually_ge_atTop 0).mono (fun t ht => pairHeat_bound g h V t ht))
  have eq := integral_Ioi_of_hasDerivAt_of_tendsto' hd hint.neg ht
  have hf : V = ∫ t in Ioi (0:ℝ), pairHeat (heat B) (heat A) Q t := by
    simpa only [integral_neg,zero_sub,pairHeat,heat_zero,one_mul,mul_one,neg_inj] using eq.symm
  refine ⟨hint,hf,?_⟩
  rw [hf]
  apply (norm_integral_le_of_norm_le hi he).trans_eq
  rw [integral_const_mul,integral_exp_mul_Ioi hp,mul_zero,exp_zero]
  ring


theorem root_derivative {A L : ℝ → E} {Q : E} {x M a : ℝ}
    (hl : HasDerivAt L Q x)
    (hs : ∀ᶠ y in 𝓝 x, A y * A y = L y + M^2 • (1:E))
    (hc : ∀ᶠ y in 𝓝 x, Contractive (heat (A y))) (ha : 0 < a) (hg : Gap (A x) a) :
    HasDerivAt A (∫ v in Ioi (0:ℝ), heat (A x) v * Q * heat (A x) v) x := by
  have ht : Tendsto (fun t => x+t) (𝓝[≠] (0:ℝ)) (𝓝 x) := by
    simpa only [add_zero] using
      (show Tendsto id (𝓝[≠] (0:ℝ)) (𝓝 (0:ℝ)) from nhdsWithin_le_nhds).const_add x
  have hrel : ∀ᶠ t in 𝓝[≠] (0:ℝ),
      A (x+t)*(A (x+t)-A x)+(A (x+t)-A x)*A x = L (x+t)-L x := by
    filter_upwards [ht.eventually hs] with t h
    rw [mul_sub,sub_mul,h,hs.self_of_nhds]
    abel
  have hcont : Tendsto (fun t => A (x+t)) (𝓝[≠] (0:ℝ)) (𝓝 (A x)) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    have h := (tendsto_iff_norm_sub_tendsto_zero.mp (hl.continuousAt.tendsto.comp ht)).div_const a
    rw [zero_div] at h
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
      (Eventually.of_forall fun _ => norm_nonneg _)
    filter_upwards [hrel,ht.eventually hc] with t he hp
    exact (sylvester_pair ha hp hg he).2.2
  let W := fun t => t⁻¹ • (L (x+t)-L x)
  let F := fun t => pairHeat (heat (A (x+t))) (heat (A x)) (W t)
  have hlim : Tendsto (fun t => ∫ v in Ioi (0:ℝ), F t v) (𝓝[≠] (0:ℝ))
      (𝓝 (∫ v in Ioi (0:ℝ), heat (A x) v * Q * heat (A x) v)) := by
    apply tendsto_integral_filter_of_dominated_convergence
      (fun v => (‖Q‖+1)*exp (-a*v))
    · filter_upwards with t
      have hf : Continuous (F t) :=
        ((heat_time _).mul continuous_const).mul (heat_time _)
      exact hf.aestronglyMeasurable
    · filter_upwards [ht.eventually hc,hl.tendsto_slope_zero.norm.eventually
        (gt_mem_nhds (lt_add_one ‖Q‖))] with t hp hq
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
      exact (pairHeat_bound hp hg (W t) v (le_of_lt hv)).trans
        (mul_le_mul_of_nonneg_right hq.le (exp_pos _).le)
    · exact (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ha) 0).const_mul _
    · filter_upwards with v
      exact (((heat_cont.continuousAt.tendsto.comp (hcont.prodMk_nhds tendsto_const_nhds)).mul
        hl.tendsto_slope_zero).mul tendsto_const_nhds)
  apply hasDerivAt_iff_tendsto_slope_zero.mpr
  refine hlim.congr' ?_
  filter_upwards [ht.eventually hc,hrel] with t hp he
  have hh : A (x+t)*(t⁻¹ • (A (x+t)-A x))+(t⁻¹ • (A (x+t)-A x))*A x = W t := by
    rw [mul_smul_comm,smul_mul_assoc,←smul_add,he]
  exact (sylvester_pair ha hp hg hh).2.1.symm

end UV.VariationFinish
