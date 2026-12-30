import UV.MovingSeamMaxBounds

/-! Convert the real-power moment estimate to the actual Lˢ seminorm, for arbitrary finite positive real s. -/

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
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {u v : Ω → ℝ} {C D : ℝ}

theorem lp_rpow (μ : Measure Ω) (u : Ω → ℝ) (hs : 0 < s) :
    eLpNorm u (ENNReal.ofReal s) μ =
      (∫⁻ x, ENNReal.ofReal (|u x|^s) ∂μ)^s⁻¹ := by
  rw [eLpNorm_eq_lintegral_rpow_enorm (ENNReal.ofReal_pos.mpr hs).ne'
    ENNReal.ofReal_ne_top,ENNReal.toReal_ofReal hs.le,one_div]
  simp only [←ofReal_norm_eq_enorm,Real.norm_eq_abs,
    ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hs.le]

theorem lp_observation (ρ : Measure ℝ) (hs : 0 < s)
    (hi : Integrable (fun x => |σ x|^s) ρ) :
    eLpNorm σ (ENNReal.ofReal s) ρ = ENNReal.ofReal ((moment ρ σ s)^s⁻¹) := by
  rw [lp_rpow _ _ hs,←ofReal_integral_eq_lintegral_ofReal hi
    (ae_of_all _ (fun x => Real.rpow_nonneg (abs_nonneg _) _))]
  exact ENNReal.ofReal_rpow_of_nonneg (moment_nn ρ σ s) (inv_nonneg.mpr hs.le)

theorem MomentLE.root (h : MomentLE μ s u C) (hc : 0 ≤ C)
    (hs : 0 < s) (hn : ∀ᵐ x ∂μ, 0 ≤ u x) :
    eLpNorm u (ENNReal.ofReal s) μ ≤ ENNReal.ofReal (C^s⁻¹) := by
  rw [lp_rpow _ _ hs,←ENNReal.ofReal_rpow_of_nonneg hc (inv_nonneg.mpr hs.le)]
  refine ENNReal.rpow_le_rpow ((lintegral_congr_ae ?_).trans_le h) (inv_nonneg.mpr hs.le)
  filter_upwards [hn] with x hx
  rw [abs_of_nonneg hx]

theorem MomentLE.lp (h : MomentLE μ s u C) (hc : 0 ≤ C) (hs : 0 < s)
    (hn : ∀ᵐ x ∂μ, 0 ≤ u x) (hm : AEStronglyMeasurable u μ) :
    MemLp u (ENNReal.ofReal s) μ :=
  ⟨hm,(h.root hc hs hn).trans_lt ENNReal.ofReal_lt_top⟩

end UV.MovingChargedDepth.Maximal
