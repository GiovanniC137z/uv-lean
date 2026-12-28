import UV.ExchangeDepthLevels

/-! Read the three successive angular multipliers directly from each occupied-site history. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.BandExchange
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.ClosedReturn UV.RevisionSpectrum UV.NeutralTipMaxwell UV.NeutralTipPair UV.SectorPlane UV.NeutralTipCharge
open scoped ENNReal

variable {T d κ m : ℝ}

theorem two_orders {a b c d : ℝ} (hab : a<b) (hbc : b<c) (hcd : c<d) :
    alternating a c b d = level a b c d ∧ alternating a d b c = level a b c d := by
  suffices h : ∀ v,alternating a c b d v = level a b c d v ∧
      alternating a d b c v = level a b c d v from
    ⟨funext fun v=>(h v).1,funext fun v=>(h v).2⟩
  intro v
  by_cases h : v≤a
  · have u := h.trans hab.le
    simp [alternating,level,indicator,mem_Ioc,not_lt.mpr h,not_lt.mpr u]
  have x := lt_of_not_ge h
  by_cases k : v≤b
  · have y := k.trans hbc.le
    simp [alternating,level,indicator,mem_Ioc,x,y,y.trans hcd.le,not_lt.mpr k]
  have y := lt_of_not_ge k
  by_cases u : v≤c
  · norm_num [alternating,level,indicator,mem_Ioc,x,y,u,u.trans hcd.le]
  · by_cases w : v≤d <;> simp [alternating,level,indicator,mem_Ioc,x,y,u,w]

def twinAngle (q : Twin T) (ℓ : ℤ) := exp (-((ℓ:ℝ)^2 * bothAng q))

theorem apart_angle {q : Twin T} (h : valid q) (u : q∈apart T) (ℓ : ℤ) :
    twinAngle q ℓ=blocks q.1.2 (timeOrder q 0) (timeOrder q 1) (timeOrder q 2) (timeOrder q 3) ℓ 0 :=
  alternating_action q.1.2 ℓ (a:=timeOrder q 0) (b:=timeOrder q 1) (c:=timeOrder q 2)
    (d:=timeOrder q 3) h.1.1.le h.1.2.1 u h.2.2.1 h.2.2.2.le

theorem same_angle {q : Twin T} (h : valid q) (u : q∈same T) (ℓ : ℤ) :
    twinAngle q ℓ=blocks q.1.2 (timeOrder q 0) (timeOrder q 2) (timeOrder q 1) (timeOrder q 3) ℓ (ℓ+ℓ) := by
  have e : pairCount q=level (timeOrder q 0) (timeOrder q 2) (timeOrder q 1) (timeOrder q 3) :=
    (two_orders u.1 u.2.1 u.2.2).1
  unfold twinAngle bothAng
  rw [e]
  exact simultaneous _ _ h.1.1.le u.1 u.2.1 u.2.2 h.2.2.2.le

theorem nested_angle {q : Twin T} (h : valid q) (u : q∈nested T) (ℓ : ℤ) :
    twinAngle q ℓ=blocks q.1.2 (timeOrder q 0) (timeOrder q 2) (timeOrder q 3) (timeOrder q 1) ℓ (ℓ+ℓ) := by
  have e : pairCount q=level (timeOrder q 0) (timeOrder q 2) (timeOrder q 3) (timeOrder q 1) :=
    (two_orders u.1 h.2.2.1 u.2).2
  unfold twinAngle bothAng
  rw [e]
  exact simultaneous _ _ h.1.1.le u.1 h.2.2.1 u.2 h.1.2.2.le

theorem crossed_angle {q : Cross T} (h : q∈ordered T) (ℓ : ℤ) :
    exp (-((ℓ:ℝ)^2 * crossedAng q))=
      blocks (path q) (beginAt q) (second q) (third q) (stopAt q) ℓ (ℓ+ℓ) := by
  have e : countCross q = level (beginAt q) (second q) (third q) (stopAt q) := by
    funext v
    simp [countCross,occupied,stage₂,level]
  rw [crossedAng_eq h,e]
  obtain ⟨a,b,c⟩ := chronological h
  exact simultaneous (path q) ℓ h.1.le a b c h.2.2.le

end UV.BandExchange
