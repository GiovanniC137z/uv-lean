import UV.WindingDiracProper
import UV.WindingDiracProfiles

/-! The absolutely convergent noncontractible sector of each marked
Duhamel coefficient. No bound is used on the strength of the external
field. The circle mass may be any positive mass, in particular 1/L. -/

noncomputable section
open MeasureTheory Real Set Filter UV.ExtendNativeHolonomy UV.MarkedRoot.OrderedAction
open scoped ENNReal
namespace UV.ChargedWord

variable {E : Type} [NormedAddCommGroup E] (C : NormalCircle E)
variable {n r : ℕ} {X : Type} [MeasurableSpace X]

def scale (r d : ℕ) (θ : ℝ) (j : ℕ) (w : ℤ) (t : ℝ) :=
  ENNReal.ofReal (moment j) * (size C r d w t θ * ENNReal.ofReal (t ^ exponent j))

theorem scale_cost (r d : ℕ) (θ : ℝ) (j : ℕ) : nonzeroCost (scale C r d θ j) < ⊤ := by
  apply lt_of_le_of_lt _ (ENNReal.mul_lt_top (ENNReal.ofReal_lt_top (r := moment j))
    (proper_cost C r d θ (exponent j)))
  unfold nonzeroCost
  rw [← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro w
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact lintegral_mono fun t => by by_cases hw : w = 0 <;> simp [hw, scale]

theorem total_cost (r d : ℕ) (θ : ℝ) {K : ℝ≥0∞} (hK : K < ⊤)
    (F : ℤ → ℝ → ℝ≥0∞)
    (h : ∀ w t, 0 < t → F w t ≤ K * (scale C r d θ 0 w t + scale C r d θ r w t)) :
    nonzeroCost F < ⊤ := by
  apply lt_of_le_of_lt _ (ENNReal.mul_lt_top hK
    (ENNReal.add_lt_top.mpr ⟨scale_cost C r d θ 0, scale_cost C r d θ r⟩))
  unfold nonzeroCost
  rw [← ENNReal.tsum_add, ← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro w
  have hm : Measurable (fun t => if w = 0 then (0:ℝ≥0∞) else scale C r d θ 0 w t) := by
    by_cases hw : w = 0
    · simp [hw]
    simp only [if_neg hw, scale, size, proper, windingNormalHeatTerm]
    fun_prop
  rw [← lintegral_add_left hm, ← lintegral_const_mul' _ _ hK.ne]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  by_cases hw : w = 0
  · simp [hw]
  simpa only [if_neg hw] using h w t ht

/-- With the sign, factorial and Fourier normalization collected in Z,
and A the product of external Fourier profiles, this is the actual integrand
of one ordered trace before taking the holonomy derivatives. -/
def integrand (u : Axes n) (v : Fin r → Block n) (q : Wave n)
    (Z A : ℂ) (w : ℤ) (t : ℝ) (s : Fin r → ℝ) (k : OSFourSpace) (θ : ℝ) : ℂ :=
  proper C r w t θ * (Z * A * heat u q v (fraction s) t k)

theorem derivative (u : Axes n) (v : Fin r → Block n) (q : Wave n)
    (Z A : ℂ) (w : ℤ) (t : ℝ) (s : Fin r → ℝ) (k : OSFourSpace) (θ : ℝ) (d : ℕ) :
    ‖iteratedDeriv d (integrand C u v q Z A w t s k) θ‖ₑ =
      size C r d w t θ * ‖Z‖ₑ * ‖A‖ₑ * ‖heat u q v (fraction s) t k‖ₑ := by
  let z := (((t ^ ((r:ℝ)-3/2) * exp (-(C.mass^2*t)) : ℝ) : ℂ)) *
    (Z * A * heat u q v (fraction s) t k)
  have he : integrand C u v q Z A w t s k =
      fun y => z * windingNormalHeatTerm C t y w := by
    funext y; unfold z integrand proper; ring
  rw [he, phase_derivative]
  simp only [size, z, proper, enorm_mul]
  ring

def absolute (u : Axes n) (v : Fin r → Block n) (q : X → Wave n) (Z : ℂ)
    (A : X → ℂ) (μ : Measure X) (θ : ℝ) (d : ℕ) :=
  nonzeroCost (fun w t => ∫⁻ s, ∫⁻ x, ∫⁻ k,
    ‖iteratedDeriv d (integrand C u v (q x) Z (A x) w t s k) θ‖ₑ ∂volume ∂μ ∂simplexLaw r)

set_option maxHeartbeats 600000 in
theorem word_absolute (u : Axes n) (v : Fin r → Block n) (q : X → Wave n) (Z : ℂ)
    (A : X → ℂ) (μ : Measure X) (θ : ℝ) (d : ℕ)
    (h : Integrable (fun x => ‖A x‖ * budget (q x) ^ r) μ) :
    absolute C u v q Z A μ θ d < ⊤ := by
  let H := fun x => ‖A x‖ * budget (q x) ^ r
  let K := ‖Z‖ₑ * ENNReal.ofReal (cost r) * (↑(r+1) : ℝ≥0∞)
  have hk : K < ⊤ := by unfold K; finiteness
  apply total_cost C r d θ (ENNReal.mul_lt_top h.hasFiniteIntegral hk)
  intro w t ht
  let B := K * (scale C r d θ 0 w t + scale C r d θ r w t)
  have hb : B < ⊤ := by unfold B K scale size; finiteness
  rw [mul_assoc]
  refine le_trans (b := ∫⁻ _s, (∫⁻ x, ‖H x‖ₑ * B ∂μ) ∂simplexLaw r) ?_ ?_
  · apply lintegral_mono_ae
    have hae : ∀ᵐ s ∂simplexLaw r, s ∈ directionalOrderedSet r :=
      Measure.smul_absolutelyContinuous.ae_le (ae_restrict_mem (directionalOrderedSet_open r).measurableSet)
    filter_upwards [hae] with s hs
    apply lintegral_mono
    intro x
    simp_rw [derivative]
    rw [lintegral_const_mul' _ _ (by unfold size; finiteness)]
    apply (mul_le_mul_of_nonneg_left (gaussian_bound u (q x) v (fun i => (fractions_positive hs i).le)
      (fractions_sum s) ht) (zero_le _)).trans
    have hp : 0 ≤ budget (q x) := zero_le_one.trans (budget_ge_one _)
    rw [← ofReal_norm_eq_enorm (H x), show ‖H x‖ = ‖A x‖ * budget (q x)^r from
      Real.norm_of_nonneg (by unfold H; positivity), ENNReal.ofReal_mul (norm_nonneg _),
      ofReal_norm_eq_enorm]
    dsimp only [B, K, scale]
    exact le_of_eq (by ring)
  · rw [lintegral_const, measure_univ, mul_one, lintegral_mul_const' _ _ hb.ne]

theorem tested_absolute (u : Axes (n+1)) (v : Fin r → Block (n+1)) (Z : ℂ)
    (f : Profiles (n+1)) (θ : ℝ) (d : ℕ) :
    absolute C u v (momentumExteriorTransfers (n := n)) Z
      (fun x => fields f (momentumExteriorTransfers x)) volume θ d < ⊤ :=
  word_absolute C u v _ Z _ volume θ d (tested_integrable r f)

theorem free_absolute (Z : ℂ) (θ : ℝ) (d : ℕ) :
    absolute C (n := 0) (r := 0) Fin.elim0 Fin.elim0 (fun _ : Unit => Fin.elim0)
      Z (fun _ => 1) (Measure.dirac ()) θ d < ⊤ :=
  word_absolute C _ _ _ Z _ _ θ d (integrable_const _)

end UV.ChargedWord
