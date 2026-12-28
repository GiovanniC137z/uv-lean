import UV.ExchangeDepthUnfold
import UV.ExchangeDepthCharts

/-! A cell kernel on the four lifted vertices at fixed times and radial path. Closing-edge winding is invisible to the intermediate Gauss occupation. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.BandExchange
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.ClosedReturn UV.RevisionSpectrum UV.NeutralTipMaxwell UV.NeutralTipPair UV.SectorPlane UV.NeutralTipCharge
open scoped ENNReal

variable {T d κ m : ℝ}

attribute [local instance] Real.fact_zero_lt_one

def replaceLifts (q : Cross T) (w : OrderedHopWinding) (z : ExchangeShape) : Cross T :=
  (q.1,gaps q,w,base q,z)
def partialPath (q : Cross T) (v : QuadEdge) :=
  replaceLifts q 0 (fun i => v i.castSucc)

theorem partialPath_cont (q : Cross T) : Continuous (partialPath q) := by
  unfold partialPath replaceLifts
  fun_prop

variable (M : Model) (B : SlabProbe M.T) (f : Bool) (q : Cross M.T)

def liftY (v : QuadEdge) := exchangeHalfVariance (pitch M) (M.L^3)
    (startPoint (partialPath q v)) v (depth f q) (crossTime f q) +
    crossedGauss M.L f (partialPath q v)

def liftProbe (v : QuadEdge) :=
  ∑ i,probeChord M.L B (boundedTime M.ht f q i) (depth f q i)
    (startPoint (partialPath q v) i) (v i)

def liftPay (v : QuadEdge) :=
  exp (-(2*M.m*massTime q))*exp (-((M.ℓ:ℝ)^2*crossedAng q))*envelope M.κ (depth f q) v

def liftKernel (e b : ℝ) (v : QuadEdge) : ℂ :=
  (liftPay M f q v:ℂ) * (exp (-(e^2*liftY M f q v)):ℂ) *
    Complex.exp (↑(e*(b*liftProbe M B f q v))*Complex.I)

theorem liftY_meas : Measurable (liftY M f q) := by
  refine Measurable.add ?_ ((crossedGauss_meas M.L f).comp (partialPath_cont q).measurable)
  exact meas_maxwell _ _ (x:=fun v=>startPoint (partialPath q v)) (z:=id)
    (u:=fun _=>depth f q) (t:=fun _=>crossTime f q)
    (fun i=>(start_cont i).measurable.comp (partialPath_cont q).measurable)
    (fun i=>measurable_pi_apply i) (fun _=>measurable_const) (fun _=>measurable_const)

theorem liftProbe_meas : Measurable (liftProbe M B f q) := by
  apply Finset.measurable_sum
  intro i _
  let D : QuadEdge → (Icc (0:ℝ) M.T × ℝ) × (Spatial × Spatial) :=
    fun v => ((boundedTime M.ht f q i,depth f q i),(startPoint (partialPath q v) i,v i))
  have c : Continuous D :=
    continuous_const.prodMk (((start_cont i).comp (partialPath_cont q)).prodMk (continuous_apply i))
  exact ((probe_chord_continuous M.L B).comp c).measurable

theorem liftPay_meas : Measurable (liftPay M f q) := by
  apply Measurable.mul measurable_const
  apply Finset.measurable_prod
  intro i _
  unfold heat twoBandDisplacementDensity
  fun_prop

theorem kernel_meas (e b : ℝ) : Measurable (liftKernel M B f q e b) := by
  have y := liftY_meas M f q
  have v := liftProbe_meas M B f q
  have w := liftPay_meas M f q
  unfold liftKernel
  fun_prop

end UV.BandExchange
