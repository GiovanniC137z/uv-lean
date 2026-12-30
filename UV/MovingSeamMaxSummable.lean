import UV.MovingSeamMaxRates

/-! A summable bound on nonnegative expectations implies almost sure decay of the entire sequence. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology InnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.MovingChargedDepth.Maximal

set_option maxHeartbeats 1300000

variable {s x y z v r R : ℝ}
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.ExpandedNeutralRadial
open scoped ComplexInnerProductSpace
open UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed UV.OpticalMoment
open UV.SectorPlane UV.NeutralTipPair UV.NeutralTipCharge UV.OpticalCurrentCone
open UV.OpticalMoment.Hopping
open ProbabilityTheory RadialCut
attribute [local instance] RadialCut.lawProb
variable {j : Gap.Sector} {a : Hopping.Free j} (f : Hopping.Profile a)
    (M : Model false) {T : ℝ}
variable {φ σ : ℝ → ℝ} {ε F η τ : ℝ}
variable {t : ℝ}

theorem vanishing_sum {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {F : ℕ → Ω → ℝ}
    (m : ∀ n, Measurable (F n)) (h : ∀ n, Integrable (F n) μ)
    (hn : ∀ n x, 0 ≤ F n x) (hs : Summable (fun n => ∫ x, F n x ∂μ)) :
    ∀ᵐ x ∂μ, Tendsto (fun n => F n x) atTop (𝓝 0) := by
  let L := fun n x => ENNReal.ofReal (F n x)
  have hm (n) : Measurable (L n) := (m n).ennreal_ofReal
  have hi : (∫⁻ x, ∑' n, L n x ∂μ) ≠ ⊤ := by
    rw [lintegral_tsum (fun n => (hm n).aemeasurable)]
    have he n : (∫⁻ x, L n x ∂μ) = ENNReal.ofReal (∫ x, F n x ∂μ) :=
      (ofReal_integral_eq_lintegral_ofReal (h n) (ae_of_all _ (hn n))).symm
    simp_rw [he]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => integral_nonneg (hn n)) hs]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_lt_top (Measurable.ennreal_tsum hm) hi] with x hx
  have hS : Summable (fun n => F n x) := by
    simpa only [L,ENNReal.toReal_ofReal (hn _ _)] using ENNReal.summable_toReal hx.ne
  exact hS.tendsto_atTop_zero

theorem dyadic_sum (T : ℝ) : Summable (tick T) := by
  have h := (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 2⁻¹) (by norm_num)).mul_left T
  simpa only [tick,div_eq_mul_inv,inv_pow] using h

theorem count_bound {C : ℝ} (hC : 0 ≤ C) (m : ℕ) :
    ((2^m+1:ℕ):ℝ) * (C*(tick T m)^2) ≤ 2*C*T*tick T m := by
  have h : 1 ≤ 2^m := (Nat.one_le_pow m 2 (by decide))
  have hb : ((2^m+1:ℕ):ℝ) ≤ 2*((2^m:ℕ):ℝ) := by exact_mod_cast (show 2^m+1 ≤ 2*(2^m:ℕ) by omega)
  refine (mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ C*(tick T m)^2)).trans_eq ?_
  linear_combination 2*C*tick T m * tick_count (T:=T) m

end UV.MovingChargedDepth.Maximal
