import UV.OpticalEndpointBundleIntegrated
import UV.OpticalEndpointBundleGaussian
import UV.OpticalEndpointOrderedReference

/-! Reference transport in a measurable trivialization of the cube. The transition map for the winding is part of the unitary. The flat connection acts on the complete lifted displacement. -/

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


open AllStrength Magnetic UV.FixedShell Clifford
open scoped Matrix Matrix.Norms.L2Operator
open scoped Classical

structure Parallel where
  U:Spatial→Spatial→LiftIndex→ℂ
  m:∀ k, Measurable (fun z:Spatial × Spatial=>U z.1 z.2 k)
  unit:∀ x y k,‖U x y k‖=1
  reverse:∀ x y k,U y x (-k)=conj (U x y k)

def bundleTwist (β:Spatial) (x y:Spatial) (k:LiftIndex) :=
  Complex.exp ((inner ℝ β (M.cord x y k):ℂ)*Complex.I)

def magneticHop (p:M.Path) (P:Parallel) (β:Spatial) : SpinLift :=
  fun t x y k=>(P.U x.1 y.1 k * M.bundleTwist β x.1 y.1 k)*M.matrixLift p noField 0 t x y k

structure BaseLift (p:M.Path) (a:ℝ) (F:SpinLift) : Prop where
  nn:0≤a
  m:lift_meas F
  bound:∀ t x y k, ‖F t x y k‖≤a*M.spreadRate (p.val (M.clip t))*
    M.liftedDensity (2*M.lapseAt p t) x.1 y.1 k

theorem magnetic_base (p:M.Path) (P:Parallel) (β:Spatial) :
    M.BaseLift p 1 (M.magneticHop p P β) := by
  refine ⟨zero_le_one,fun k=>?_,fun t x y k=>?_⟩
  · have e:Measurable (fun z:Spatial × Spatial=>M.bundleTwist β z.1 z.2 k):=by
      unfold bundleTwist cord;fun_prop
    exact (((P.m k).mul e).comp (measurable_snd.fst.fst.prodMk measurable_snd.snd.fst)).mul
      (M.matrixLift_m (p:=fun _=>p) measurable_const (constant_flux noField)
        measurable_const measurable_fst measurable_snd.fst measurable_snd.snd k)
  simpa only [magneticHop,bundleTwist,norm_mul,P.unit,Complex.norm_exp_ofReal_mul_I,one_mul] using
    M.matrixLift_le p noField 0 t x y k

theorem magnetic_reverse (p:M.Path) (P:Parallel) (β:Spatial) (t:ℝ) (x y:Mesh) (k:LiftIndex) :
    M.magneticHop p P β t y x (-k)=conj (M.magneticHop p P β t x y k) := by
  simp only [magneticHop,P.reverse,matrixLift_adj,map_mul,bundleTwist,cord_rev,inner_neg_right,
    ←Complex.exp_conj,Complex.conj_I,Complex.conj_ofReal,Complex.ofReal_neg,neg_mul,mul_neg]

theorem magnetic_adjoint (p:M.Path) (P:Parallel) (β:Spatial) (t:ℝ) (x y:Mesh) :
    M.periodize (M.magneticHop p P β) t y x=conj (M.periodize (M.magneticHop p P β) t x y) := by
  unfold periodize
  by_cases h:x.1∈M.cell ∧ y.1∈M.cell
  · rw [if_pos h,if_pos h.symm,←(Equiv.neg LiftIndex).tsum_eq (M.magneticHop p P β t y x),
      Complex.conj_tsum]
    exact tsum_congr (fun k=>M.magnetic_reverse p P β t x y k)
  rw [if_neg h,if_neg (mt And.symm h),map_zero]

end Model

end UV.OpticalMoment
