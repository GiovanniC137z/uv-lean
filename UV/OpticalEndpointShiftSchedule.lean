import UV.OpticalEndpointShiftNoise

/-! Exact flat-bundle propagator on consecutive intervals, with an independently specified real frequency on each interval. -/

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


theorem lift_read (p : M.Path) (θ : Theta) {s t : ℝ}
    (hs : s∈Icc (0:ℝ) M.T) (ht : t∈Icc (0:ℝ) M.T) :
    ∀ᵐ z ∂noise,M.liftAngle (M.plant p z θ) t-M.liftAngle (M.plant p z θ) s =
      z (M.increment p s t) := by
  let c:=M.clock p M.T
  filter_upwards [stretch_read c (stamp c (M.clock p t)),stretch_read c (stamp c (M.clock p s)),
    sub_eval (spot c (M.clock p t)) (spot c (M.clock p s))] with z x y h
  unfold liftAngle
  rw [sub_sub_sub_cancel_right]
  change (stretch c z (M.index p t)-stretch c z 1)-(stretch c z (M.index p s)-stretch c z 1)=_
  rw [sub_sub_sub_cancel_right,index,index,M.clip_self ht,M.clip_self hs,increment]
  exact (congrArg₂ (·-·) x y).trans h.symm

theorem bundle_heat {ι : Type} [Fintype ι] (p : M.Path) (θ : Theta) (j : ι→ℝ) (s t : ι→ℝ)
    (hs : ∀ i,s i∈Icc 0 M.T) (ht : ∀ i,t i∈Icc 0 M.T)
    (h : ∀ i,s i≤t i) (sep : ∀ i k,i≠k→t i≤s k ∨ t k≤s i) :
    (∫ z,∏ i,carrierPhase (j i) (M.liftAngle (M.plant p z θ) (t i)-M.liftAngle (M.plant p z θ) (s i)) ∂noise) =
    ∏ i,(Real.exp (-((j i:ℝ)^2*(M.clock p (t i)-M.clock p (s i)))):ℂ) := by
  let V₀ (i : ι):=M.increment p (s i) (t i)
  have e : (∫ z,∏ i,carrierPhase (j i) (M.liftAngle (M.plant p z θ) (t i)-M.liftAngle (M.plant p z θ) (s i)) ∂noise) =
      ∫ z,∏ i,carrierPhase (j i) (z (V₀ i)) ∂noise := by
    apply integral_congr_ae
    filter_upwards [ae_all_iff.mpr (fun i=>M.lift_read p θ (hs i) (ht i))] with z h
    exact Finset.prod_congr rfl fun i _=>congrArg (carrierPhase (j i)) (h i)
  have o (i k : ι) (a : i≠k) : inner ℝ (V₀ i) (V₀ k)=0 :=
    no_overlap (M.cycle p) (M.clock_range p (hs i)) (M.clock_range p (ht i))
      (M.clock_range p (hs k)) (M.clock_range p (ht k))
      (M.clock_order p (hs i) (ht i) (h i)) (M.clock_order p (hs k) (ht k) (h k))
      ((sep i k a).imp (M.clock_order p (ht i) (hs k)) (M.clock_order p (ht k) (hs i)))
  have a (i : ι) : ‖V₀ i‖^2=2*(M.clock p (t i)-M.clock p (s i)) :=
    spot_diff (M.cycle p) (M.clock_range p (hs i)) (M.clock_range p (ht i))
      (M.clock_order p (hs i) (ht i) (h i))
  rw [e,lift_gaussian,realChainNorm V₀ j o,←Complex.ofReal_prod,←Real.exp_sum]
  apply congrArg Complex.ofReal
  apply congrArg Real.exp
  rw [Finset.sum_div,←Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [a]
  ring

end Model

end UV.OpticalMoment
