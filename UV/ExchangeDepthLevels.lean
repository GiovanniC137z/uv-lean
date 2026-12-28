import UV.ExchangeDepthChronology

/-! Disjoint time blocks of a vacuum word. The middle charge is zero for an alternating word and twice the elementary charge for either simultaneous-pair contraction. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.BandExchange
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.ClosedReturn UV.RevisionSpectrum UV.NeutralTipMaxwell UV.NeutralTipPair UV.SectorPlane UV.NeutralTipCharge
open scoped ENNReal

variable {T d κ m : ℝ}

def block (p : RadialHistory T) (a b : ℝ) (k : ℤ) :=
  exp (-((k:ℝ)^2 * switchAction a b p))

def blocks (p : RadialHistory T) (a b c d : ℝ) (ℓ j : ℤ) :=
  block p a b ℓ * block p b c j * block p c d ℓ

def level (a b c d v : ℝ) : ℝ :=
  if v∈Ioc a d then (if v∈Ioc b c then 2 else 1) else 0

def paid (p : RadialHistory T) (a b : ℝ) := (Ioc a b).indicator (clock p)

theorem paid_int (p : RadialHistory T) (a b : ℝ) :
    Integrable (paid p a b) (slab T) := (clock_int p).indicator measurableSet_Ioc

theorem paid_value (p : RadialHistory T) {a b : ℝ} (ha : 0≤a) (hb : b≤T) :
    (∫ v,paid p a b v ∂slab T)=switchAction a b p := by
  have incl : Ioc a b ⊆ Ioc (0:ℝ) T :=
    fun _ h => ⟨ha.trans_lt h.1,h.2.trans hb⟩
  rw [paid,integral_indicator measurableSet_Ioc,slab,Measure.restrict_restrict measurableSet_Ioc,
    inter_eq_left.mpr incl]
  rfl

theorem append_action (p : RadialHistory T) {a b c : ℝ}
    (ha : 0≤a) (hab : a<b) (hbc : b<c) (hc : c≤T) :
    switchAction a b p+switchAction b c p=switchAction a c p := by
  rw [←paid_value p ha (hbc.le.trans hc),←paid_value p (ha.trans hab.le) hc,
    ←paid_value p ha hc,←integral_add (paid_int ..) (paid_int ..)]
  apply integral_congr_ae
  filter_upwards with v
  rcases le_or_gt v b with h|h
  · simp [paid,indicator,mem_Ioc,h,h.trans hbc.le,not_lt.mpr h]
  · simp [paid,indicator,mem_Ioc,h,hab.trans h,not_le.mpr h]

theorem simultaneous (p : RadialHistory T) (ℓ : ℤ) {a b c d : ℝ}
    (ha : 0≤a) (hab : a<b) (hbc : b<c) (hcd : c<d) (hd : d≤T) :
    exp (-((ℓ:ℝ)^2 * ang p (level a b c d)))=blocks p a b c d ℓ (ℓ+ℓ) := by
  have eq : ang p (level a b c d) =
      switchAction a d p+3*switchAction b c p := by
    rw [←paid_value p ha hd,←paid_value p (ha.trans hab.le) (hcd.le.trans hd),
      ←integral_const_mul,←integral_add (paid_int ..) ((paid_int ..).const_mul 3)]
    apply integral_congr_ae
    filter_upwards with v
    by_cases h : v∈Ioc b c
    · have h' : v∈Ioc a d := ⟨hab.trans h.1,h.2.trans hcd.le⟩
      simp [level,paid,h,h'] <;> ring
    · by_cases e : v∈Ioc a d <;> simp [level,paid,h,e]
  rw [eq,←append_action p ha hab (hbc.trans hcd) hd,
    ←append_action p (ha.trans hab.le) hbc hcd hd,blocks,block,block,block,
    ←exp_add,←exp_add]
  push_cast
  ring_nf

def alternating (a b c d v : ℝ) :=
  (Ioc a b).indicator (fun _=> (1:ℝ)) v + (Ioc c d).indicator (fun _=> (1:ℝ)) v

theorem alternating_action (p : RadialHistory T) (ℓ : ℤ) {a b c d : ℝ}
    (ha : 0≤a) (hab : a<b) (hbc : b<c) (hcd : c<d) (hd : d≤T) :
    exp (-((ℓ:ℝ)^2 * ang p (alternating a b c d)))=blocks p a b c d ℓ 0 := by
  have eq : ang p (alternating a b c d)=switchAction a b p+switchAction c d p := by
    have ev (v : ℝ) : alternating a b c d v ^2 * clock p v =
        paid p a b v+paid p c d v := by
      by_cases h : v∈Ioc a b
      · have e : v∉Ioc c d := fun k => (not_le_of_gt (hbc.trans k.1)) h.2
        simp [alternating,paid,h,e]
      · by_cases u : v∈Ioc c d <;> simp [alternating,paid,h,u]
    unfold ang
    simp_rw [ev]
    rw [integral_add (paid_int ..) (paid_int ..)]
    rw [paid_value _ ha ((hbc.trans hcd).le.trans hd),paid_value _ (ha.trans (hab.trans hbc).le) hd]
  rw [eq,blocks,block,block,block,←exp_add,←exp_add]
  push_cast
  ring_nf

end UV.BandExchange
