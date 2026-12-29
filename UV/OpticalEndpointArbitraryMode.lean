import UV.OpticalEndpointArbitraryComponents
import UV.OpticalEndpointOrderedDual

/-! Action of the zero-charge sum of actual winds on a reciprocal plane wave in the fundamental cell. No extra per-mode volume factor is introduced. -/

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


theorem place_action (k:Site) (x y:Spatial) (n:LiftIndex) :
    M.placeWave k y=M.placeWave k x*twoBandDisplacementWave (M.momentum k) (M.cord x y n) := by
  have h:twoBandDisplacementWave (M.momentum k) (M.cord x y n)=M.placeWave k (y-x) := by
    rw [twoBandDisplacementWave,real_inner_comm]
    exact M.place_period k (y-x) n
  rw [h,placeWave,placeWave,placeWave,←Complex.exp_add,←add_mul,←Complex.ofReal_add,
    ←inner_add_right,add_sub_cancel]

theorem free_lift (p:M.Path) (t:ℝ) (k:Site) (x y:Spatial) (i j:Slot) (n:LiftIndex) :
    M.matrixLift p noField 0 t (x,i) (y,j) n*M.placeWave k y=
      M.placeWave k x*M.markedLift (d:=0) Fin.elim0 0 Fin.elim0 (M.momentum k)
        (M.lapseAt p t) i j (M.cord x y n) := by
  rw [M.place_action k x y n]
  simp only [markedLift,twoBandFourierLinkKernel,twoBand_link_variations_eval,Complex.exp_zero,
    add_zero,List.prod_ofFn,Fin.prod_univ_zero,mul_one,matrixLift,oneImage,zero_mul,
    Complex.ofReal_zero,mul_zero,Complex.ofReal_mul]
  unfold cord liftedDensity
  ring

theorem free_action (p:M.Path) (t:ℝ) (k:Site) {x:Spatial} (hx:x∈M.cell) (i j:Slot) :
    (∫ y,M.spatialStep p noField 0 t (x,i) (y,j)*M.placeWave k y ∂M.cellLaw)=
      M.placeWave k x*(∫ y,∑' n,M.markedLift (d:=0) Fin.elim0 0 Fin.elim0 (M.momentum k)
        (M.lapseAt p t) i j (M.cord x y n) ∂M.cellLaw) := by
  rw [←integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem M.cell_m] with y hy
  rw [spatialStep,if_pos (show (x,i).1∈M.cell ∧ (y,j).1∈M.cell from ⟨hx,hy⟩),
    ←tsum_mul_right,←tsum_mul_left]
  exact tsum_congr (M.free_lift p t k x y i j)

end Model

end UV.OpticalMoment
