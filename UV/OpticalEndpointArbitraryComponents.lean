import UV.OpticalEndpointArbitraryInsertion
import UV.OpticalEndpointArbitraryLifts

/-! Resolve the derivative kernel into the three spatial unit directions. The extra contraction carries zero wavevector. -/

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

def markedLift (s:ℝ) (i j:Slot) (z:Spatial) :=
  M.matrixWeight s z i j*twoBandFourierLinkKernel M.g s u b q k z

def oneDirection (s:ℝ) (i j:Slot) (l:Fin 3) (z:Spatial) :=
  corner (axis l).val i j/((-2*s^2:ℝ):ℂ)*
    twoBandFourierLinkKernel M.g s (Fin.snoc u (axis l)) b (Fin.snoc q 0) k z

theorem resolve_lift (hb:M.E.b=1) (s:ℝ) (i j:Slot) (z:Spatial) :
    M.markedLift u b q k s i j z=∑ l,M.oneDirection u b q k s i j l z := by
  simp only [markedLift,matrixWeight,hb,one_ne_zero,if_false,oneDirection,last_direction]
  rw [corner_axes,Finset.mul_sum,Finset.sum_div,Finset.sum_mul]
  exact Finset.sum_congr rfl fun l _=>by ring

theorem oneDirection_i {s:ℝ} (hs:0<s) (i j:Slot) (l:Fin 3) :
    Integrable (M.oneDirection u b q k s i j l) :=
  (twoBand_fourier_link_kernel_integrable M.g hs (Fin.snoc u (axis l)) b
    (Fin.snoc q 0) k).const_mul _

theorem markedLift_i {s:ℝ} (hs:0<s) (i j:Slot) :
    Integrable (M.markedLift u b q k s i j) := by
  rcases M.E.slots with h|h
  · unfold markedLift
    simp only [matrixWeight,h,if_true]
    exact (twoBand_fourier_link_kernel_integrable M.g hs u b q k).const_mul _
  · have a:M.markedLift u b q k s i j=fun z=>∑ l,M.oneDirection u b q k s i j l z :=
      funext (M.resolve_lift u b q k h s i j)
    rw [a]
    exact integrable_finset_sum _ fun l _=>M.oneDirection_i u b q k hs i j l

end Model

end UV.OpticalMoment
