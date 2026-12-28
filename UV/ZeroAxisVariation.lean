import UV.ZeroRayMark
import UV.ZeroUniformJet
import UV.ContinueHeatMaxwellNativeWidth

/-! Identify the Wilson displacement derivative in the orthonormal locked-plane chart at arbitrary heat width. -/

noncomputable section
open MeasureTheory Real Set Filter UV.SectorPlane UV.HeatMaxwell UV.HeatLinkMarks
open UV.RelativeSoft UV.FurtherCurvatureShell
open scoped Matrix.Norms.L2Operator Topology RealInnerProductSpace ContDiff
namespace UV.ThermalTrace

local instance instZeroAxisVariationMeasurableSpaceDiracMatrix : MeasurableSpace DiracMatrix := borel _
local instance instZeroAxisVariationBorelSpaceDiracMatrix : BorelSpace DiracMatrix := ⟨rfl⟩

local notation "V" => OSFourSpace

set_option maxHeartbeats 1800000

local notation "W" => EuclideanPlaneMomentum
local notation "E" => heatSectorCoordinates
local notation "u₁" => softLongitudinal.val
local notation "u₂" => softTransverse.val

local instance instZeroAxisVariationMeasurableSpaceEuclideanPlaneMomentum : MeasurableSpace EuclideanPlaneMomentum := borel _
local instance instZeroAxisVariationBorelSpaceEuclideanPlaneMomentum : BorelSpace EuclideanPlaneMomentum := ⟨rfl⟩

def spinLift : W →L[ℝ] DiracMatrix :=
  compressedCliffordVertex.comp heatSectorCoordinates.toContinuousLinearEquiv.toContinuousLinearMap

theorem shift_derivatives (σ : ℝ) (k : V) (v : UnitVector V) (n : ℕ) :
    iteratedDeriv n (fun s : ℝ => kinetic σ (k+s • v.val)) =
      fun t => mark σ (fun _ : Fin n => v) (k+t • v.val) := by
  induction n with
  | zero =>
    rw [iteratedDeriv_zero]
    funext t
    simp [mark]
  | succ n ih =>
    rw [iteratedDeriv_succ,ih]
    funext t
    have hv : Fin.cons v (fun _ : Fin n => v) = (fun _ : Fin (n+1) => v) := by
      funext i
      cases i using Fin.cases <;> simp
    simpa only [one_mul,one_smul,hv] using
      (UV.RayDifference.moving_mark σ (fun _ : Fin n => v) v k 1 t).deriv

theorem width_local_mark (σ : ℝ) (k : W) (r : ℝ) (n : ℕ) :
    mark σ (fun _ : Fin n => lockedUnit softTransverse) (E (k+r • u₁)) =
      spinLift (heatWidthLocal σ n k r) := by
  let f := fun θ : ℝ => heatWidthSymbol σ (k+r • u₁+θ • u₂)
  have hc : ContDiff ℝ ∞ (heatWidthSymbol σ) :=
    (Real.contDiff_exp.comp (contDiff_const.mul (contDiff_norm_sq ℝ)).neg).smul contDiff_id
  have hf : ContDiff ℝ ∞ f := hc.comp (by fun_prop)
  have he : spinLift ∘ f = (fun θ : ℝ => kinetic σ (E (k+r • u₁) +
      θ • (lockedUnit softTransverse).val)) := by
    funext θ
    change compressedCliffordVertex (E (heatWidthSymbol σ (k+r • u₁+θ • u₂))) =
      kinetic σ (E (k+r • u₁)+θ • E u₂)
    rw [←map_smul,←map_add,heatWidthSymbol,kinetic,map_smul,map_smul,heatSectorCoordinates.norm_map]
  have h := congrFun (UV.ChargeGrowth.linear_derivative spinLift hf n) 0
  simp only [he,shift_derivatives,zero_smul,add_zero] at h
  exact h

theorem local_continuous {σ : ℝ} (hs : 0<σ) (k : W) :
    Continuous (heatWidthLocal σ 1 k) ∧ Continuous (heatWidthLocal σ 2 k) := by
  constructor
  · have he : heatWidthLocal σ 1 k = fun r =>
        (σ⁻¹*σ^1) • heatFirstLocal (σ • k) (σ*r) := by
      funext r
      rw [heat_width_local hs,iteratedDeriv_one]
      rfl
    rw [he]
    exact continuous_const.smul ((heat_first_local_contDiff _).continuous.comp
      (continuous_const.mul continuous_id))
  · have he : heatWidthLocal σ 2 k = fun r =>
        (σ⁻¹*σ^2) • heatContactLocal (σ • k) (σ*r) := by
      funext r
      rw [heat_width_local hs,iteratedDeriv_succ,iteratedDeriv_one]
      rfl
    rw [he]
    exact continuous_const.smul ((heat_contact_local_contDiff _).continuous.comp
      (continuous_const.mul continuous_id))

end UV.ThermalTrace