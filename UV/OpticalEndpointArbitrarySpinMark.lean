import UV.OpticalEndpointArbitraryComponents
import UV.OpticalEndpointArbitraryFractions

/-! Fourier symbol of every marked moving-depth derivative heat step. The measure on the right carries one independent fraction per spatial mark. -/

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


open AllStrength UV.FixedShell Clifford
open scoped Matrix Matrix.Norms.L2Operator

open UV.SlabPhoton.Vacuum
open scoped RealInnerProductSpace

variable {d:ℕ} (u:Directions d) (b:Spatial) (q:Fin d→Spatial) (k:Spatial)

def spinVisit (r:ℝ) (s:Fin d→ℝ) :=
  mark (M.zoomSymbol M.spinSeed r) u (k+(b+∑ j,s j • q j))

theorem mark_component (hb:M.E.b=1) {r:ℝ} (hr:0<r) (w:UnitVector Spatial) :
    twoBandGaussianWilsonMark M.g (M.spread r) (Fin.snoc u w) b (Fin.snoc q 0) k =
      (-2*M.spread r^2)*(∫ s,⟪M.spinVisit u b q k r s,w.val⟫_ℝ ∂twoBandPathFractions d) := by
  unfold twoBandGaussianWilsonMark twoBandGaussianMarkAverage
  have h (x:Spatial) : iteratedFDeriv ℝ (d+1) (twoBandSpatialHop M.g (M.spread r)) x
      (fun i=>((Fin.snoc (α:=fun _:Fin (d+1)=>UnitVector Spatial) u w) i).val)=
        (-2*M.spread r^2)*⟪mark (M.zoomSymbol M.spinSeed r) u x,w.val⟫_ℝ :=
    M.vector_component hb hr u w x
  simp_rw [h,remove_last_momentum]
  rw [integral_const_mul]
  exact congrArg (_ * ·) (remove_last (fun s=>⟪M.spinVisit u b q k r s,w.val⟫_ℝ))

theorem component_mark (hb:M.E.b=1) {r:ℝ} (hr:0<r) (i j:Slot) (l:Fin 3) :
    (∫ z,M.oneDirection u b q k (M.spread r) i j l z)=
      (↑(∫ s,⟪M.spinVisit u b q k r s,(axis l).val⟫_ℝ ∂twoBandPathFractions d):ℂ)*
        corner (axis l).val i j := by
  unfold oneDirection
  rw [integral_const_mul,twoBand_fourier_link_eq_gaussian_wilson_mark M.g (M.spread_pos hr),
    M.mark_component u b q k hb hr,Complex.ofReal_mul (-2*M.spread r^2)]
  have h:=M.spread_pos hr
  have e:((-2*M.spread r^2:ℝ):ℂ)≠0:=Complex.ofReal_ne_zero.mpr (by positivity)
  rw [←mul_assoc,div_mul_cancel₀ _ e,mul_comm]

theorem derivative_lift (hb:M.E.b=1) {r:ℝ} (hr:0<r) (i j:Slot) (x:Spatial) :
    (∫ y,∑' n,M.markedLift u b q k (M.spread r) i j (M.cord x y n) ∂M.cellLaw)=
      ∑ l,(↑(∫ s,⟪M.spinVisit u b q k r s,(axis l).val⟫_ℝ ∂twoBandPathFractions d):ℂ)*
        corner (axis l).val i j := by
  rw [M.lifted_integral (M.markedLift_i u b q k (M.spread_pos hr) i j)]
  simp_rw [M.resolve_lift u b q k hb]
  rw [integral_finset_sum _ (fun l _=>M.oneDirection_i u b q k (M.spread_pos hr) i j l)]
  exact Finset.sum_congr rfl fun l _=>M.component_mark u b q k hb hr i j l

end Model

end UV.OpticalMoment
