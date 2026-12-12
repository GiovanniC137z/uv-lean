import UV.VariationFinishContact
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! The square root, inverse Sylvester integral and its mixed contact.
The square identities use differentiability on the specified domain.
The integral estimate uses a positive lower spectral bound. -/
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology
namespace UV.VariationFinish

variable {E : Type*} [NormedRing E] [NormedAlgebra ℝ E] [CompleteSpace E]

omit [CompleteSpace E] in
theorem square {A L : ℝ → E} {V Q : E} {t M : ℝ}
    (ha : HasDerivAt A V t) (hl : HasDerivAt L Q t)
    (hs : ∀ᶠ z in 𝓝 t, A z * A z = L z + M^2 • (1:E)) :
    A t*V + V*A t = Q := by
  rw [add_comm]
  exact (ha.mul ha).unique ((hl.add_const _).congr_of_eventuallyEq hs)

/- The two variations are taken in the stated order. The two first
variations are independent and need not commute. -/
omit [CompleteSpace E] in
theorem square_mixed {A L : ℝ → ℝ → E} {V Q : ℝ → E} {U W D : E} {x y M : ℝ}
    (ha : HasDerivAt (fun t => A t y) U x)
    (hv : HasDerivAt V W x) (hq : HasDerivAt Q D x)
    (he : ∀ᶠ t in 𝓝 x, HasDerivAt (A t) (V t) y ∧ HasDerivAt (L t) (Q t) y ∧
      ∀ᶠ z in 𝓝 y, A t z * A t z = L t z + M^2 • (1:E)) :
    A x y * W + W * A x y = D - U * V x - V x * U := by
  have hs : ∀ᶠ t in 𝓝 x, A t y * V t + V t * A t y = Q t :=
    he.mono fun _ h => square h.1 h.2.1 h.2.2
  have he' := ((ha.mul hv).add (hv.mul ha)).unique (hq.congr_of_eventuallyEq hs)
  rw [← he']
  abel

def Gap (A : E) (a : ℝ) := ∀ t : ℝ, 0 ≤ t → ‖heat A t‖ ≤ exp (-t*a)

def sandwich (H : ℝ → E) (V : E) (t : ℝ) := H t * V * H t

omit [NormedAlgebra ℝ E] [CompleteSpace E] in
theorem sandwich_bound {H : ℝ → E} {a : ℝ} (h : ∀ t, 0 ≤ t → ‖H t‖ ≤ exp (-t*a))
    (V : E) (t : ℝ) (ht : 0 ≤ t) :
    ‖sandwich H V t‖ ≤ ‖V‖ * exp (-(2*a)*t) := by
  apply (triple ..).trans
  calc
    _ ≤ exp (-t*a)*‖V‖*exp (-t*a) := by gcongr <;> exact h t ht
    _ = _ := by rw [mul_comm _ ‖V‖,mul_assoc,←exp_add]; congr 2; ring

theorem sandwich_deriv (A V : E) (t : ℝ) :
    HasDerivAt (sandwich (heat A) V) (-sandwich (heat A) (A*V+V*A) t) t := by
  have h₁ : HasDerivAt (fun v => heat A v) (-(heat A t * A)) t := by
    simpa [heat,Function.comp_def] using (hasDerivAt_exp_smul_const A (-t)).scomp t
      ((hasDerivAt_id' t).neg)
  have h₂ : HasDerivAt (fun v => heat A v) (-(A * heat A t)) t := by
    simpa [heat,Function.comp_def] using (hasDerivAt_exp_smul_const' A (-t)).scomp t
      ((hasDerivAt_id' t).neg)
  convert (h₁.mul_const V).mul h₂ using 1
  unfold sandwich
  noncomm_ring

theorem sylvester {A V Q : E} {a : ℝ} (ha : 0 < a) (h : Gap A a)
    (hs : A*V+V*A = Q) :
    IntegrableOn (sandwich (heat A) Q) (Ioi 0) ∧
    V = (∫ t in Ioi (0:ℝ), sandwich (heat A) Q t) ∧ ‖V‖ ≤ ‖Q‖/(2*a) := by
  have hp : -(2*a) < 0 := by linarith
  have hi := (integrableOn_exp_mul_Ioi hp 0).const_mul ‖Q‖
  have he : ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)),
      ‖sandwich (heat A) Q t‖ ≤ ‖Q‖*exp (-(2*a)*t) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact sandwich_bound h Q t (le_of_lt ht)
  have hc : Continuous (sandwich (heat A) Q) :=
    ((heat_time A).mul continuous_const).mul (heat_time A)
  have hint : IntegrableOn (sandwich (heat A) Q) (Ioi 0) :=
    hi.mono' hc.aestronglyMeasurable he
  have hd (t : ℝ) (_ht : t ∈ Ici (0:ℝ)) :
      HasDerivAt (sandwich (heat A) V) (-sandwich (heat A) Q t) t := by
    rw [← hs]; exact sandwich_deriv _ _ _
  have ht : Tendsto (sandwich (heat A) V) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have ht' := (tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg hp)).const_mul ‖V‖
    rw [mul_zero] at ht'
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht'
      (Eventually.of_forall fun _ => norm_nonneg _)
      ((eventually_ge_atTop 0).mono (fun t ht => sandwich_bound h V t ht))
  have eq := integral_Ioi_of_hasDerivAt_of_tendsto' hd hint.neg ht
  have hf : V = ∫ t in Ioi (0:ℝ), sandwich (heat A) Q t := by
    simpa only [integral_neg,zero_sub,sandwich,heat_zero,one_mul,mul_one,neg_inj] using eq.symm
  refine ⟨hint,hf,?_⟩
  rw [hf]
  apply (norm_integral_le_of_norm_le hi he).trans_eq
  rw [integral_const_mul,integral_exp_mul_Ioi hp,mul_zero,exp_zero]
  ring

theorem mixed_sylvester_bound {A W U V D : E} {a : ℝ} (ha : 0 < a) (h : Gap A a)
    (hs : A*W+W*A = D-U*V-V*U) :
    ‖W‖ ≤ (‖D‖+2*‖U‖*‖V‖)/(2*a) := by
  apply (sylvester ha h hs).2.2.trans
  apply div_le_div_of_nonneg_right _ (by positivity)
  linarith [norm_sub_le (D-U*V) (V*U),norm_sub_le D (U*V),norm_mul_le U V,norm_mul_le V U]

theorem variation {A L : ℝ → E} {V Q : E} {t M a : ℝ}
    (ha : HasDerivAt A V t) (hl : HasDerivAt L Q t)
    (hs : ∀ᶠ z in 𝓝 t, A z * A z = L z + M^2 • (1:E))
    (hp : 0 < a) (hg : Gap (A t) a) (r : ℝ) :
    A t*V+V*A t = Q ∧
    V = (∫ v in Ioi (0:ℝ), heat (A t) v * Q * heat (A t) v) ∧
    ‖V‖ ≤ ‖Q‖/(2*a) ∧
    HasDerivAt (fun z => heat (A z-M • (1:E)) r)
      (-(∫ v in (0:ℝ)..r, heat (A t-M • (1:E)) (r-v) * V * heat (A t-M • (1:E)) v)) t := by
  have h := square ha hl hs
  have hw := sylvester hp hg h
  exact ⟨h, hw.2.1, hw.2.2, duhamel (ha.sub_const _) r⟩

end UV.VariationFinish
