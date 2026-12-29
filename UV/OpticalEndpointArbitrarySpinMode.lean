import UV.OpticalEndpointArbitraryHeatMark
import UV.OpticalEndpointArbitrarySpinMark
import UV.OpticalEndpointSpinMask
import UV.OpticalEndpointGapChart

/-! Recover the matrix Fourier symbol and both slots of the generator from the same zero-charge background. -/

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

theorem spin_mode (hb:M.E.b=1) (p:M.Path) {t:ℝ} (ht:t∈Icc 0 M.T) (k:Site)
    {x:Spatial} (hx:x∈M.cell) (i j:Slot) :
    (∫ y,M.spatialStep p noField 0 t (x,i) (y,j)*M.placeWave k y ∂M.cellLaw)=
      M.placeWave k x*corner (M.zoomSymbol M.spinSeed (p.val t) (M.momentum k)) i j := by
  rw [M.free_action p t k hx i j,lapseAt,M.clip_self ht,
    M.derivative_lift (d:=0) _ _ _ _ hb (p.property t ht),corner_axes]
  simp [spinVisit,mark,iteratedFDeriv_zero_apply]

def recovered (p:M.Path) (t:ℝ) (k:Site) : Spin :=
  corner (M.zoomSymbol M.spinSeed (p.val t) (M.charged k))

theorem recover_generator (hb:M.E.b=1) (p:M.Path) (k:Site) {t:ℝ} (ht:t∈Icc 0 M.T) :
    generator (M.charged k) M.m (M.field p (fun _=> -1) k t)=
      -((M.m:ℂ) • beta + (M.recovered p t k*AllStrength.bridge+
        AllStrength.bridge*M.recovered p t k)) := by
  rw [M.generator_exact hb p k ht,recovered,(corner_reconstruct _).2.2]

end Model

end UV.OpticalMoment
