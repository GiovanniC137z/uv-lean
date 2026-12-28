import UV.ZeroOrientedChord
import UV.ZeroThermalCenter

/-! Identification with the continuum heat response at finite external momentum. The positive logarithm convention gives the overall minus sign. -/

noncomputable section
open MeasureTheory Real Set Filter UV.SectorPlane UV.HeatMaxwell UV.HeatLinkMarks
open UV.RelativeSoft UV.FurtherCurvatureShell
open scoped Matrix.Norms.L2Operator Topology RealInnerProductSpace ContDiff
namespace UV.ThermalTrace

local instance instZeroThermalNativeMeasurableSpaceDiracMatrix : MeasurableSpace DiracMatrix := borel _
local instance instZeroThermalNativeBorelSpaceDiracMatrix : BorelSpace DiracMatrix := ⟨rfl⟩

local notation "V" => OSFourSpace

set_option maxHeartbeats 1800000

local notation "W" => EuclideanPlaneMomentum
local notation "E" => heatSectorCoordinates
local notation "u₁" => softLongitudinal.val
local notation "u₂" => softTransverse.val

local instance instZeroThermalNativeMeasurableSpaceEuclideanPlaneMomentum : MeasurableSpace EuclideanPlaneMomentum := borel _
local instance instZeroThermalNativeBorelSpaceEuclideanPlaneMomentum : BorelSpace EuclideanPlaneMomentum := ⟨rfl⟩

variable {m σ : ℝ} (hm : 0<m) (hs : 0<σ)
include hm

theorem heat_inverse (σ : ℝ) (k : W) :
    propagator m σ (E k) = freeDiracPropagator m (E (heatWidthSymbol σ k)) := by
  rw [heat_leg hm,heatWidthSymbol,map_smul,heatSectorCoordinates.norm_map]

include hs

theorem native_spin (t : ℝ) (k : W) :
    direct m σ softTransverse (E (t • u₁)) (E k) -
      twoStep m σ softTransverse (E (t • u₁)) (E (k+(-t/2) • u₁)) =
      -4*heatWidthNativeResponse m σ k t := by
  let w := E (t • u₁)
  have h0 {n : ℕ} (a : Fin (n+1) → ℝ) : (transferVertex softTransverse 0 a w).incoming = 0 :=
    zero_smul ℝ w
  have h1 : E (k+(-t/2) • u₁) +
      (transferVertex softTransverse 1 (fun _ : Fin 1 => -1) w).incoming =
      E (k+(t/2) • u₁) := by
    change E _ + 1 • E (t • u₁) = _
    rw [one_smul,←map_add,add_assoc,←add_smul,show -t/2+t=t/2 by ring]
  have he (z) : spinLift z = Complex.I • diracSlash (E z) := rfl
  unfold direct twoStep contactTerm bubbleTerm Vertex.block
  rw [h0,add_zero,h0,add_zero,h1,axial_twice hs,axial_forward hs,axial_backward hs,
    heat_inverse hm,heat_inverse hm,heat_inverse hm,he,he,heat_native_bubble,heat_native_contact]
  simp only [heatWidthNativeResponse,Complex.ofReal_re,heatSectorCoordinates.norm_map,
    heatSectorCoordinates.inner_map_map]
  ring

theorem thermal_integral (t : ℝ) :
    (∫ k, thermalResponse m σ softTransverse (E (t • u₁)) k) =
      -4 * ∫ k, heatWidthNativeResponse m σ k t := by
  rw [recenter hm hs _ _ (E ((-t/2) • u₁)),←integral_const_mul]
  rw [← heatSectorCoordinates.measurePreserving.integral_comp
    heatSectorCoordinates.toHomeomorph.measurableEmbedding]
  exact integral_congr_ae (ae_of_all _ fun k => by
    dsimp only
    rw [←map_add]
    exact native_spin hm hs t k)

end UV.ThermalTrace