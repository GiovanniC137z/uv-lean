import UV.MovingSeamMaxTests

/-! Moment assumptions for a single mesh are stated as tested integral inequalities. They will be derived from the radial transition law. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology InnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.MovingChargedDepth.Maximal

set_option maxHeartbeats 1300000

variable {s x y z v r R : ℝ}
variable {Ω : Type} [MeasurableSpace Ω]
namespace Grid
variable (G : Grid Ω) (D : Rule) (R : ℝ)

variable (μ : Measure Ω)

structure Costs (τ η F s J : ℝ) (σ : ℝ → ℝ) : Prop where
  bounded : Small σ
  centered : ∀ i, i < G.N → ∀ g : History → ℝ, Small g →
    (∫ ω, g (G.seq i ω) * G.jump D i ω ∂μ) = 0
  variance : ∀ i, i < G.N → ∀ g : History → ℝ, Measurable g →
    ∀ A : ℝ, (∀ h, g h ∈ Icc 0 A) →
      (∫ ω, g (G.seq i ω) * (G.jump D i ω)^2 ∂μ) ≤
        2 * τ * (∫ ω, g (G.seq i ω) * (σ (G.atTime i ω))^2 ∂μ) + A * η
  fourth : ∀ i, i < G.N → (∫ ω, (G.jump D i ω)^4 ∂μ) ≤ F
  moment : ∀ i, i < G.N → (∫ ω, |σ (G.atTime i ω)|^s ∂μ) = J

theorem account_step (hR : 0 ≤ R) (hs : 2 ≤ s) {ε : ℝ} (he : 0 < ε)
    {i : ℕ} (hi : i < G.N) (ω : Ω) :
    G.account D R s (i+1) ω ≤ G.account D R s i ω +
      D.price R s i (G.seq i ω) * G.jump D i ω +
      quadratic s * (D.charge R s ε i (G.seq i ω) * (G.jump D i ω)^2) +
      errorPrice s (R+D.K) ε * (G.jump D i ω)^4 := by
  let x := G.first D R i ω
  let v := D.gate R i x * G.jump D i ω
  let r := G.peak D R i ω
  have hz : G.first D R (i+1) ω = x+v := G.first_step D R hi ω
  have hnext := D.stop_bounds R hR (i+1) (G.seq (i+1) ω)
  have hh : |x+v| ≤ R + D.K := by
    rw [←hz]; exact hnext.1.trans hnext.2
  have h := D.stop_bounds R hR i (G.seq i ω)
  have hl := localized hs he (show |x| ≤ r from h.1) h.2 hh
  have hu : |v| ≤ |G.jump D i ω| := by
    unfold v
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (D.gate_unit R i x)
  have ha := pow_le_pow_left₀ (abs_nonneg _) hu 2
  have hb := pow_le_pow_left₀ (abs_nonneg _) hu 4
  rw [sq_abs,sq_abs] at ha
  simp only [Even.pow_abs (by norm_num : Even 4)] at hb
  have hp := mul_le_mul_of_nonneg_left ha
    (mul_nonneg (quadratic_pos hs).le (largest_nn s he r))
  have hq := mul_le_mul_of_nonneg_left hb (errorPrice_nn hs (add_nonneg hR D.pos) ε)
  unfold account
  rw [G.peak_step D R hi ω,hz]
  change reserve s (x+v) (max r |x+v|) ≤ reserve s x r +
    linear s x r * D.gate R i x * G.jump D i ω +
    quadratic s * (largest s ε r * (G.jump D i ω)^2) +
    errorPrice s (R+D.K) ε * (G.jump D i ω)^4
  dsimp only [v] at hl hp hq
  linarith only [hl,hp,hq]

end Grid

end UV.MovingChargedDepth.Maximal
