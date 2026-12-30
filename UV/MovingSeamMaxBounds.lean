import UV.MovingSeamMaxMaximal

/-! Nonnegative moment bounds can be compared, scaled and added before taking an Lˢ root. -/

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

theorem MomentLE.weaken (h : MomentLE μ s u C) (he : C ≤ D) : MomentLE μ s u D :=
  le_trans h (ENNReal.ofReal_le_ofReal he)

theorem MomentLE.dom (h : MomentLE μ s u C) (hs : 0 ≤ s)
    (hv : ∀ᵐ x ∂μ, 0 ≤ v x ∧ v x ≤ u x) : MomentLE μ s v C := by
  refine le_trans (lintegral_mono_ae ?_) h
  filter_upwards [hv] with x hx
  exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow hx.1 hx.2 hs)

theorem MomentLE.dom_all (h : MomentLE μ s u C) (hs : 0 ≤ s)
    (hv : ∀ x, 0 ≤ v x ∧ v x ≤ u x) : MomentLE μ s v C :=
  h.dom hs (ae_of_all _ hv)

theorem MomentLE.scale (h : MomentLE μ s u C) (hn : ∀ x, 0 ≤ u x) {c : ℝ} (hc : 0 ≤ c) :
    MomentLE μ s (fun x => c * u x) (c^s * C) := by
  unfold MomentLE
  simp_rw [Real.mul_rpow hc (hn _),ENNReal.ofReal_mul (Real.rpow_nonneg hc _)]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact mul_le_mul_left' h _

theorem MomentLE.add (hu : MomentLE μ s u C) (hv : MomentLE μ s v D)
    (hs : 0 ≤ s) (hc : 0 ≤ C) (hd : 0 ≤ D)
    (mu : Measurable u) (nu : ∀ x, 0 ≤ u x) (nv : ∀ x, 0 ≤ v x) :
    MomentLE μ s (fun x => u x + v x) ((2:ℝ)^s * (C + D)) := by
  unfold MomentLE
  rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_add hc hd]
  refine le_trans ?_ (mul_le_mul_left' (add_le_add hu hv) (ENNReal.ofReal ((2:ℝ)^s)))
  rw [←lintegral_add_left ((mu.pow_const s).ennreal_ofReal),
    ←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro x
  have h1 := nu x
  have h2 := nv x
  have he : u x + v x ≤ 2 * max (u x) (v x) := by
    rw [two_mul]; exact add_le_add (le_max_left _ _) (le_max_right _ _)
  have hh := (Real.rpow_le_rpow (add_nonneg h1 h2) he hs).trans (two_peaks s h1 h2)
  dsimp only
  rw [←ENNReal.ofReal_add (by positivity) (by positivity),←ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal hh

theorem moment_nn (ρ : Measure ℝ) (φ : ℝ → ℝ) (s : ℝ) : 0 ≤ moment ρ φ s :=
  integral_nonneg (fun _ => Real.rpow_nonneg (abs_nonneg _) _)

end UV.MovingChargedDepth.Maximal
