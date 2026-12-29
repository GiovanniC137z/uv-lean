import UV.OpticalEndpointInfiniteVector

/-! Fourier conversion of any simultaneous set of displacement factors. The spinor formula gives the projection on every unit vector and so determines the spatial vector before the fixed Clifford map. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.SectorPlane UV.NeutralTipPair UV.MovingChargedDepth

open Product
namespace Model
variable (M : Model)
open CircleClock RadialCut ProbabilityTheory
attribute [local instance] RadialCut.lawProb radial_stationary


open ContinuousLoop

open UV.FixedShell
open scoped RealInnerProductSpace

def positionIntegral (r : ℝ) {d : ℕ} (u : Directions d) (x : Spatial) :=
  ∫ z, phase x z * ((∏ j,Complex.I * (⟪(u j).val,z⟫_ℝ:ℂ)) *
    ((M.g:ℂ) * (twoBandDisplacementDensity (M.spread r) z:ℂ)))

theorem character_derivatives {r : ℝ} (hr : 0<r) {d : ℕ} (u : Directions d) (x : Spatial) :
    M.positionIntegral r u x = Complex.ofReal (mark (twoBandSpatialHop M.g (M.spread r)) u x) := by
  unfold mark
  rw [←twoBand_displacement_fourier_derivative _ (M.spread_pos hr) u x]
  apply integral_congr_ae
  filter_upwards with z
  unfold phase twoBandDisplacementWave
  simp only [real_inner_comm x z,real_inner_comm (u _).val z]

theorem scalar_displacements (hb : M.E.b=0) {r : ℝ} (hr : 0<r) {d : ℕ} (u : Directions d)
    (x : Spatial) :
    M.positionIntegral r u x=Complex.ofReal (mark (M.zoomSymbol M.scalarSeed r) u x) := by
  rw [M.character_derivatives hr,M.marked_symbol hb]

theorem vector_displacements (hb : M.E.b=1) {r : ℝ} (hr : 0<r) {d : ℕ} (u : Directions d)
    (w : UnitVector Spatial) (x : Spatial) :
    M.positionIntegral r (Fin.snoc u w) x/((-2*M.spread r^2:ℝ):ℂ) =
      (⟪mark (M.zoomSymbol M.spinSeed r) u x,w.val⟫_ℝ:ℂ) := by
  rw [M.character_derivatives hr,M.vector_component hb hr,Complex.ofReal_mul]
  have p := M.spread_pos hr
  exact mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr (by positivity))

end Model

end UV.OpticalMoment
