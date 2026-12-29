import UV.OpticalEndpointInfinitePolygon
import UV.OpticalEndpointOrderedMarks

/-! The derivative of the scalar Fourier hop gives the vector symbol at precisely the same moving lapse. One further unit-vector insertion yields every component at every derivative order. -/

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
variable {cal : Bool} (M : Model cal)
open CircleClock RadialCut ProbabilityTheory
attribute [local instance] RadialCut.lawProb radial_stationary


open ContinuousLoop

open UV.FixedShell
open scoped RealInnerProductSpace

def spinPair (r : ℝ) : Spatial→L[ℝ]Spatial→L[ℝ]ℝ :=
  (-2*M.spread r^2) • innerSL ℝ

theorem vector_gradient (hb : M.E.b=1) {r : ℝ} (hr : 0<r) :
    fderiv ℝ (twoBandSpatialHop M.g (M.spread r)) =
      M.spinPair r ∘ M.zoomSymbol M.spinSeed r := by
  ext x y
  have h:=((((hasFDerivAt_id x).norm_sq.const_mul (M.spread r^2)).neg.exp).const_mul M.g)
  rw [show fderiv ℝ (twoBandSpatialHop M.g (M.spread r)) x = _ from h.fderiv,
    Function.comp_apply,M.vector_symbol hb hr]
  change M.g*(exp (-(M.spread r^2*‖x‖^2)) * (-(M.spread r^2*(2 • ⟪x,y⟫_ℝ)))) =
    (-2*M.spread r^2)*⟪(M.g * exp (-(M.κ*M.pulse r^2)*‖x‖^2)) • x,y⟫_ℝ
  rw [two_smul,real_inner_smul_left,M.spread_sq,neg_mul (M.κ*M.pulse r^2)]
  ring

theorem vector_smooth (r : ℝ) : ContDiff ℝ ∞ (M.zoomSymbol M.spinSeed r) :=
  contDiff_const.smul ((vhop_smooth _ _).comp (contDiff_const.smul contDiff_id))

theorem vector_component (hb : M.E.b=1) {r : ℝ} (hr : 0<r) {d : ℕ} (u : Directions d)
    (w : UnitVector Spatial) (x : Spatial) :
    mark (twoBandSpatialHop M.g (M.spread r)) (Fin.snoc u w) x =
      (-2*M.spread r^2)*⟪mark (M.zoomSymbol M.spinSeed r) u x,w.val⟫_ℝ := by
  unfold mark
  rw [iteratedFDeriv_succ_apply_right,Fin.snoc_last]
  have t : Fin.init (fun i=> (Fin.snoc (α:=fun _ : Fin (d+1)=>UnitVector Spatial) u w i : UnitVector Spatial).val) =
      (fun i=>(u i).val) := by
    funext i
    rw [Fin.init,Fin.snoc_castSucc]
  rw [t,M.vector_gradient hb hr,(M.spinPair r).iteratedFDeriv_comp_left
    (M.vector_smooth r).contDiffAt (show (d:WithTop ℕ∞)≤↑(⊤:ℕ∞) by exact_mod_cast le_top)]
  rfl

end Model

end UV.OpticalMoment
