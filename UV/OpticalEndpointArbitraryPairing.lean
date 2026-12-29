import UV.OpticalEndpointOrderedSections

/-! Pair the two retarded legs at the later time. The lost terminal contribution is a positive rank-one kernel. -/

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



def exitWeight (s:ℝ) : ℂ := (exp (-M.m*(M.T-s)):ℂ)

theorem slot_real (t s:ℝ) : conj (M.directSlot false t s)=M.directSlot false t s := by
  simp only [directSlot,bareSlot_explicit,Bool.false_eq_true,if_false]
  split <;> simp only [Complex.conj_ofReal,map_zero]

theorem slot_one (i:Bool) (t s:ℝ) : ‖M.directSlot i t s‖≤1 :=
  (M.timeSlots.bareSlot_le i t s).trans (M.timeSlots.bareDecay_range t s).2

theorem slot_pair_lt {t s:ℝ} (hs:s∈Ioc 0 M.T) (ht:t<s) :
    (2*M.m:ℂ)*(∫ u,M.directSlot false u t*M.directSlot false u s ∂M.slab)+
    M.exitWeight t*M.exitWeight s=M.directSlot false s t := by
  let f:=fun u=>exp (-M.m*(u-t))*exp (-M.m*(u-s))
  have d (u:ℝ) : HasDerivAt f ((-2*M.m)*f u) u := by
    have a (w:ℝ) := (((hasDerivAt_id' u).sub_const w).const_mul (-M.m)).exp
    convert (a t).mul (a s) using 1
    dsimp only [f]
    ring
  have h:=intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=s) (b:=M.T)
    (f:=f) (f':=fun u=>(-2*M.m)*f u) (fun u _=>d u)
    (by exact (show Continuous (fun u=>(-2*M.m)*f u) by unfold f;fun_prop).intervalIntegrable _ _)
  rw [intervalIntegral.integral_of_le hs.2,integral_const_mul] at h
  have e:(∫ u,M.directSlot false u t*M.directSlot false u s ∂M.slab)=
      ((∫ u in Ioc s M.T,f u):ℝ) := by
    unfold slab
    rw [←integral_complex_ofReal,←integral_indicator measurableSet_Ioc,
      ←integral_indicator measurableSet_Ioc]
    refine integral_congr_ae (ae_of_all _ fun u=>?_)
    simp only [indicator,Ioc,mem_setOf_eq,directSlot,bareSlot_explicit,Bool.false_eq_true,
      if_false,f,Complex.ofReal_mul]
    by_cases a:s<u
    · simp [a,ht.trans a,hs.1.trans a,timeSlots]
    · simp [a]
  rw [e]
  simp only [directSlot,bareSlot_explicit,Bool.false_eq_true,if_false,if_pos ht,exitWeight,
    timeSlots,←Complex.ofReal_mul,←Complex.ofReal_ofNat,←Complex.ofReal_add]
  norm_cast
  have a : f s = exp (-M.m*(s-t)) := by simp [f]
  rw [←a]
  change _+f M.T=_
  linarith

theorem slot_pair {t s:ℝ} (ht:t∈Ioc 0 M.T) (hs:s∈Ioc 0 M.T) (hne:t≠s) :
    (2*M.m:ℂ)*(∫ u,M.directSlot false u t*M.directSlot false u s ∂M.slab)+
    M.exitWeight t*M.exitWeight s=M.directSlot false s t+M.directSlot false t s := by
  rcases lt_or_gt_of_ne hne with e|e
  · have z:M.directSlot false t s=0 := by simp [directSlot,bareSlot_explicit,not_lt.mpr e.le]
    rw [z,add_zero]
    exact M.slot_pair_lt hs e
  · have z:M.directSlot false s t=0 := by simp [directSlot,bareSlot_explicit,not_lt.mpr e.le]
    rw [z,zero_add,mul_comm (M.exitWeight t)]
    simp_rw [mul_comm (M.directSlot false _ t) (M.directSlot false _ s)]
    exact M.slot_pair_lt ht e

end Model

end UV.OpticalMoment
