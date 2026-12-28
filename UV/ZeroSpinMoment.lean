import UV.ZeroSpinCost
import UV.ZeroPositiveLine

/-! Integrable fourth-power error for an arbitrary sequence of
positive carrier frequencies. Periodic spinors and a translated
spin lattice use the same estimate. -/

noncomputable section
open MeasureTheory Filter UV.SectorPlane UV.RelativeSoft UV.HeatLinkMarks
open UV.CellSpectrum Matrix
open scoped Topology ComplexInnerProductSpace ComplexConjugate Matrix.Norms.L2Operator
namespace UV.RelativeSpectrum

set_option maxHeartbeats 1300000


open UV.RelativeSoft.Chord UV.RelativeSoft.FlatPhoton UV.HeatLinkGround
open UV.FurtherCurvatureShell UV.HeatLinkMaxwell UV.NextCurvatureLaw
open UV.ContinueRelativeSpectralMoment
attribute [local instance] Measure.Subtype.measureSpace

local notation "V" => OSFourSpace
variable (D : ChordFrame) {L : ℝ} (hL : 0 < L) (θ : V) (s e : ℝ)

variable {m : ℝ} (hm : 0 < m)

def fourthCost (L m : ℝ) := (preCost D s e L * (L^4)⁻¹) * (1/m)

theorem trial_cost (y : Draw) (k : TorusMode) {w : ℝ} (hw : 0 < w)
    (hk : D.mom k + θ = axis w) :
    w^4 * ‖spinShift D hL θ s e y (spinFree D hL θ hm (spinTrial D hL k))‖ ≤
      fourthCost D s e L m * scalePower 15 y := by
  let v := spinTrial D hL k
  have he : spinFree D hL θ hm v = UV.ContinueRelativeSpectralMoment.kernel w m • v := trial_eigen D hL θ hm k hk
  have hR : MassIdentity m (spinFree D hL θ hm) := free_mass hm _ _
  have hu : ‖v‖ = 1 := trial_unit D hL k
  have hc := mass_estimate (hR v) hm
  rw [he,norm_smul,hu,mul_one] at hc
  have hd := spin_decay D hL θ s e y k
  rw [hk] at hd
  rw [trial_eigen D hL θ hm k hk,map_smul,norm_smul]
  have hp := preCost_nonneg D hL s e
  have hj := scalePower_pos 15 y
  apply (mul_le_mul_of_nonneg_left (mul_le_mul hc hd (norm_nonneg _) (by positivity))
    (pow_pos hw 4).le).trans
  calc
    _ = (preCost D s e L * (1/m) * scalePower 15 y) *
        (w^4 * normalPacketWeight (L • axis w)) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left (packet_four hL hw)
      (by positivity : 0 ≤ preCost D s e L * (1/m) * scalePower 15 y)).trans_eq
        (by unfold fourthCost; ring)

structure AxisSamples (D : ChordFrame) (θ : V) where
  k : ℕ → TorusMode
  w : ℕ → ℝ
  pos : ∀ n, 0 < w n
  top : Tendsto w atTop atTop
  atRest : ∀ n, D.mom (k n) + θ = axis (w n)

variable (A : AxisSamples D θ) (P : Measure Draw) [IsProbabilityMeasure P]

def openSample (n : ℕ) :=
  diagonal P (spinFree D hL θ hm) (spinShift D hL θ s e) (spinTrial D hL (A.k n))

theorem open_exclusion (hi : Integrable (scalePower 15) P)
    (hn : ¬ ∀ᵐ y ∂P, spinShift D hL θ s e y
      (spinFree D hL θ hm (spinTrial D hL (A.k 0))) = 0) :
    ¬ ∃ ρ : Measure ℝ, (∀ n, Integrable (UV.ContinueRelativeSpectralMoment.kernel (A.w n)) ρ) ∧
      ∀ n, openSample D hL θ s e hm A P n = UV.ContinueRelativeSpectralMoment.coefficient ρ (A.w n) :=
  no_positive_line P hm (free_mass hm _ _) (spin_skew D hL θ s e)
    (spin_meas D hL θ s e) A.w A.pos A.top (fun n => spinTrial D hL (A.k n))
    (fun n => trial_unit D hL (A.k n)) (fun n => trial_eigen D hL θ hm _ (A.atRest n))
    (hi.const_mul (fourthCost D s e L m))
    (fun n y => trial_cost D hL θ s e hm y _ (A.pos n) (A.atRest n))
    (free_injective hm _ _) 0 hn

end UV.RelativeSpectrum