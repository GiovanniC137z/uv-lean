import UV.AngularMultiplicity
import UV.AngularPenalty

/-! Integrate all modes at a fixed base radius before discarding any mode. -/

noncomputable section
open Real Filter MeasureTheory Set
open UV.CollarEigenmode UV.ChargedBridge UV.ExpandedRadialOperator UV.ExpandedPositiveHeatGreen
open UV.ContinueCollarHSIdentity (radialMeasure)
open scoped RealInnerProductSpace Topology ENNReal
open UV.ChargedSurvival UV.ExpandedNormalWord
namespace UV.AngularWord

local notation "R" => Ioc (0:ℝ) 1
local notation "μ" => radialMeasure
local instance : IsFiniteMeasure radialMeasure := ⟨by simp [radialMeasure,volume_Ioc]⟩

variable {n : ℕ}

def slice (S : NormalWordSpectra) (p : Fin (n+1) → ℝ)
    (s : Fin (n+1) → ℤ) (u : Fin (n+1) → ℝ) (j : ℤ) (x : ℝ) : ℝ≥0∞ :=
  if ∀ i, j+s i≠0 then
    ∫⁻ z, radialHeatWordIntegrand S p (fun i => j+s i) u (prepend x z) ∂cube n
  else 0

theorem word_meas (S : NormalWordSpectra) (p u : Fin (n+1) → ℝ) (s : Fin (n+1) → ℤ) :
    Measurable (radialHeatWordIntegrand S p s u) :=
  (radialHeatWordIntegrand_measurable S p s).comp (f:=fun z => (u,z))
    (measurable_const.prodMk measurable_id)

theorem slice_meas (S : NormalWordSpectra) (p u : Fin (n+1) → ℝ)
    (s : Fin (n+1) → ℤ) (j : ℤ) :
    Measurable (slice S p s u j) := by
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0).symm
  have he : Measurable (Function.uncurry (prepend (n:=n))) := by
    have h : Function.uncurry (prepend (n:=n)) = e := funext fun ⟨x,z⟩ => (prepend_eq x z).symm
    rw [h]
    exact e.measurable
  change Measurable (fun x => slice S p s u j x)
  by_cases h : ∀ i, j+s i≠0
  · simp only [slice,if_pos h]
    apply Measurable.lintegral_prod_right
    exact (word_meas S p u (fun i => j+s i)).comp he
  simp only [slice,if_neg h]
  exact measurable_const

theorem by_radius (S : NormalWordSpectra) (p u : Fin (n+1) → ℝ) (s : Fin (n+1) → ℤ) :
    allCharged S p s u = ∫⁻ r, ∑' j,slice S p s u j r ∂μ := by
  rw [lintegral_tsum (f:=slice S p s u) (fun j => (slice_meas S p u s j).aemeasurable)]
  apply tsum_congr
  intro j
  by_cases h : ∀ i, j+s i≠0
  · simp only [slice,contribution,if_pos h]
    exact prepend_integral _ (word_meas S p u (fun i => j+s i))
  simp only [slice,contribution,if_neg h,lintegral_zero]

theorem slice_floor (S : NormalWordSpectra) {p u : Fin (n+1) → ℝ}
    (s : Fin (n+1) → ℤ) {j k : ℤ} (hk : k≠0) (b : ChargedBasis ⟨k,hk⟩)
    (hb : modeHeatKernel S k = (data b).heatKernel)
    (hj : ∀ i,j+s i≠0) (hle : ∀ i,|j+s i|≤|k|) (hu : ∀ i,0<u i)
    {x : ℝ} (hx : x∈R) :
    (∫⁻ z,radialWordWeight p (prepend x z)*path (data b) u x x z ∂cube n) ≤
      slice S p s u j x := by
  rw [slice,if_pos hj]
  apply lintegral_mono_ae
  filter_upwards [ae_cube n] with z hz
  rw [←cycle_prepend]
  apply mul_le_mul' le_rfl
  apply Finset.prod_le_prod'
  intro i _
  have hr := pre_interval hx hz
  have h := antitone S (hj i) hk (hle i) (hu i) (hr i) (hr (i+1))
  rw [hb] at h
  exact ENNReal.ofReal_le_ofReal h

end UV.AngularWord
