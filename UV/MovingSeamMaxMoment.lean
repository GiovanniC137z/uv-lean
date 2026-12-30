import UV.MovingSeamMaxCrest

/-! Use the nonnegative integral during passage to the limit. Finite upper bounds yield integrability without prior moment assumptions. -/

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

def MomentLE (μ : Measure Ω) (s : ℝ) (u : Ω → ℝ) (C : ℝ) :=
  (∫⁻ x, ENNReal.ofReal ((u x)^s) ∂μ) ≤ ENNReal.ofReal C

theorem MomentLE.of_integral (h : Integrable (fun x => (u x)^s) μ)
    (hn : ∀ x, 0 ≤ u x) (hb : (∫ x, (u x)^s ∂μ) ≤ C) : MomentLE μ s u C := by
  unfold MomentLE
  rw [←ofReal_integral_eq_lintegral_ofReal h (ae_of_all _ (fun x => Real.rpow_nonneg (hn x) _))]
  exact ENNReal.ofReal_le_ofReal hb

theorem MomentLE.finite (h : MomentLE μ s u C) (m : Measurable u) (hn : ∀ x, 0 ≤ u x) :
    Integrable (fun x => (u x)^s) μ :=
  ⟨(m.pow_const _).aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (ae_of_all μ (fun x => Real.rpow_nonneg (hn x) s))).mpr
      (lt_of_le_of_lt h ENNReal.ofReal_lt_top)⟩

theorem MomentLE.real (h : MomentLE μ s u C) (m : Measurable u) (hn : ∀ x, 0 ≤ u x) (hc : 0 ≤ C) :
    (∫ x, (u x)^s ∂μ) ≤ C := by
  have hi := h.finite m hn
  unfold MomentLE at h
  rw [←ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ (fun x => Real.rpow_nonneg (hn x) _))] at h
  exact (ENNReal.ofReal_le_ofReal_iff hc).mp h

theorem MomentLE.liminf (U : ℕ → Ω → ℝ) {B : ℕ → ℝ}
    (hm : ∀ m, Integrable (U m) μ) (hn : ∀ m x, 0 ≤ U m x)
    (h : ∀ᵐ x ∂μ, ENNReal.ofReal ((u x)^s) ≤
      Filter.liminf (fun m => ENNReal.ofReal (U m x)) atTop)
    (he : ∀ m, (∫ x, U m x ∂μ) ≤ B m) (ht : Tendsto B atTop (𝓝 C)) :
    MomentLE μ s u C := by
  refine (lintegral_mono_ae h).trans ((lintegral_liminf_le'
    (fun m => (hm m).aemeasurable.ennreal_ofReal)).trans ?_)
  refine le_trans (liminf_le_liminf (Eventually.of_forall (fun m => ?_)))
    (ENNReal.tendsto_ofReal ht).liminf_eq.le
  rw [←ofReal_integral_eq_lintegral_ofReal (hm m) (ae_of_all _ (hn m))]
  exact ENNReal.ofReal_le_ofReal (he m)

theorem MomentLE.pass {U : ℕ → Ω → ℝ} (hm : ∀ m, Measurable (U m))
    (he : ∀ m, MomentLE μ s (U m) C)
    (h : ∀ᵐ x ∂μ, Tendsto (fun m => U m x) atTop (𝓝 (u x))) (hs : 0 ≤ s) :
    MomentLE μ s u C := by
  unfold MomentLE
  refine le_trans (lintegral_mono_ae (g:=fun x => Filter.liminf
    (fun m => ENNReal.ofReal ((U m x)^s)) atTop) ?_) ?_
  · filter_upwards [h] with x hx
    exact (ENNReal.tendsto_ofReal (hx.rpow_const (Or.inr hs))).liminf_eq.symm.le
  refine (lintegral_liminf_le (f:=fun m x => ENNReal.ofReal ((U m x)^s))
    (fun m => ((hm m).pow_const _).ennreal_ofReal)).trans ?_
  refine le_trans (liminf_le_liminf (Eventually.of_forall he)) ?_
  exact tendsto_const_nhds.liminf_eq.le

theorem MomentLE.trim (hR : ∀ R : ℝ, 0 ≤ R → MomentLE μ s (fun x => min R (u x)) C)
    (hm : Measurable u) (hs : 0 ≤ s) : MomentLE μ s u C := by
  refine MomentLE.pass (U:=fun m x => min (m:ℝ) (u x)) (fun _ => measurable_const.min hm)
    (fun m => hR _ (Nat.cast_nonneg _)) (ae_of_all _ fun x => ?_) hs
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (u x))] with m hx
  exact (min_eq_right hx).symm

end UV.MovingChargedDepth.Maximal
