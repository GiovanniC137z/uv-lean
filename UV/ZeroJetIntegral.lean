import UV.ZeroChargeGrowth
import UV.ZeroHeatSmooth
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! The photon insertion is independent of the electric charge. Its
absolute mixed moments with the field norm suffice for all exchanges
of differentiation and integration. No sample derivatives are assumed
measurable. -/

noncomputable section
open Filter MeasureTheory UV.BoundedHop
open scoped ContDiff Topology
namespace UV.ChargeGrowth

variable {X : Type} [MeasurableSpace X] {P : Measure X}

theorem measurable_variation {f : ℝ → X → ℂ} {g : X → ℂ} {t : ℝ}
    (hf : ∀ u, AEStronglyMeasurable (f u) P)
    (hd : ∀ x, HasDerivAt (fun u => f u x) (g x) t) :
    AEStronglyMeasurable g P := by
  let r (n : ℕ) := ((n:ℝ)+1)⁻¹
  have hr : Tendsto r atTop (𝓝[≠] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨tendsto_inv_atTop_zero.comp
      (tendsto_atTop_add_const_right atTop (1:ℝ) tendsto_natCast_atTop_atTop),?_⟩
    exact .of_forall fun n => (show r n ≠ 0 by dsimp [r]; positivity)
  apply aestronglyMeasurable_of_tendsto_ae atTop
    (fun n : ℕ => ((hf (t+r n)).sub (hf t)).const_smul (r n)⁻¹)
  exact ae_of_all _ (fun x => (hd x).tendsto_slope_zero.comp hr)

variable {W : X → ℝ} {f : X → ℝ → ℂ} {J : X → ℂ}

def weighted (f : X → ℝ → ℂ) (J : X → ℂ) (n : ℕ) (t : ℝ) (x : X) :=
  iteratedDeriv n (f x) t * J x

omit [MeasurableSpace X] in
theorem weighted_deriv (hf : Jets W f) (J : X → ℂ) (n : ℕ) (t : ℝ) (x : X) :
    HasDerivAt (fun u => weighted f J n u x) (weighted f J (n+1) t x) t := by
  unfold weighted
  rw [iteratedDeriv_succ]
  exact (diff_at_order (hf.smooth x) n t).hasDerivAt.mul_const _

theorem weighted_meas (hf : Jets W f)
    (h : ∀ t, AEStronglyMeasurable (fun x => f x t * J x) P) (n : ℕ) (t : ℝ) :
    AEStronglyMeasurable (weighted f J n t) P := by
  induction n generalizing t with
  | zero => simpa only [weighted,iteratedDeriv_zero] using h t
  | succ n ih => exact measurable_variation ih (weighted_deriv hf J n t)

theorem weighted_majorant (hf : Jets W f)
    (hm : ∀ k : ℕ, Integrable (fun x => W x ^ k * ‖J x‖) P) (n : ℕ) :
    ∃ B : X → ℝ, Integrable B P ∧ ∀ x t, ‖weighted f J n t x‖ ≤ B x := by
  obtain ⟨C,_,k,hk⟩ := hf.bound n
  refine ⟨_,(hm k).const_mul C,fun x t => ?_⟩
  rw [weighted,norm_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hk x t) (norm_nonneg _)

theorem mean_jets (hf : Jets W f)
    (h : ∀ t, AEStronglyMeasurable (fun x => f x t * J x) P)
    (hm : ∀ k : ℕ, Integrable (fun x => W x ^ k * ‖J x‖) P) :
    let z := fun t => ∫ x, f x t * J x ∂P
    ContDiff ℝ ∞ z ∧ ∀ n, iteratedDeriv n z =
      fun t => ∫ x, iteratedDeriv n (f x) t * J x ∂P := by
  let a := fun n t => ∫ x, weighted f J n t x ∂P
  have hd (n : ℕ) (t : ℝ) : HasDerivAt (a n) (a (n+1) t) t := by
    obtain ⟨_,hi,hb⟩ := weighted_majorant hf hm n
    obtain ⟨B,hB,hM⟩ := weighted_majorant hf hm (n+1)
    have he := weighted_meas hf h
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ:=P) (x₀:=t)
      (F:=weighted f J n) (F':=weighted f J (n+1)) (bound:=B) zero_lt_one
      (.of_forall (he n)) (hi.mono' (he n t) (.of_forall fun x => hb x t)) (he _ _)
      (.of_forall fun x u _ => hM x u) hB
      (.of_forall fun x u _ => weighted_deriv hf J n u x)).2
  simpa only [a,weighted,iteratedDeriv_zero] using iterated_family a hd

end UV.ChargeGrowth