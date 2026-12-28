import UV.ExchangeDepthWords
import UV.ExchangeDepthTwinProbe

/-! The direct chart uses creation order to label the two pairs. It contains the alternating word and both equal permutations exactly once. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.BandExchange
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.ClosedReturn UV.RevisionSpectrum UV.NeutralTipMaxwell UV.NeutralTipPair UV.SectorPlane UV.NeutralTipCharge
open scoped ENNReal

variable {T d κ m : ℝ}

def apart (T : ℝ) := {q : Twin T | timeOrder q 1 < timeOrder q 2}
def same (T : ℝ) := {q : Twin T | timeOrder q 0 < timeOrder q 2 ∧
  timeOrder q 2 < timeOrder q 1 ∧ timeOrder q 1 < timeOrder q 3}
def nested (T : ℝ) := {q : Twin T | timeOrder q 0 < timeOrder q 2 ∧ timeOrder q 3 < timeOrder q 1}
def orders (T : ℝ) := apart T ∪ same T ∪ nested T
theorem time_meas (i : Fin 4) : Measurable (fun q : Twin T => timeOrder q i) := by
  fin_cases i <;> simp [timeOrder] <;> fun_prop

theorem same_meas (T : ℝ) : MeasurableSet (same T) :=
  (measurableSet_lt (time_meas 0) (time_meas 2)).inter
    ((measurableSet_lt (time_meas 2) (time_meas 1)).inter (measurableSet_lt (time_meas 1) (time_meas 3)))
theorem nested_meas (T : ℝ) : MeasurableSet (nested T) :=
  (measurableSet_lt (time_meas 0) (time_meas 2)).inter (measurableSet_lt (time_meas 3) (time_meas 1))

theorem direct_labels (q : Twin T) (validq : valid q) :
    q∈orders T ↔ timeOrder q 0 < timeOrder q 2 ∧
      timeOrder q 1 ≠ timeOrder q 2 ∧ timeOrder q 1 ≠ timeOrder q 3 := by
  have h : timeOrder q 0 < timeOrder q 1 := validq.1.2.1
  have k : timeOrder q 2 < timeOrder q 3 := validq.2.2.1
  simp only [orders,mem_union,apart,same,nested,mem_setOf_eq]
  constructor
  · rintro ((a|⟨b,c,e⟩)|⟨b,c⟩)
    · exact ⟨h.trans a,a.ne,(a.trans k).ne⟩
    · exact ⟨b,c.ne',e.ne⟩
    · exact ⟨b,(k.trans c).ne',c.ne'⟩
  · rintro ⟨a,b,c⟩
    rcases b.lt_or_gt with d|d
    · exact Or.inl (Or.inl d)
    rcases c.lt_or_gt with f|f
    · exact Or.inl (Or.inr ⟨a,d,f⟩)
    · exact Or.inr ⟨a,f⟩

theorem disjoint_orders (hT : 0<T) (d : ℝ) {F : Twin T → ℂ} (hi : Integrable F (twinLaw hT d)) :
    (∫ q in orders T,F q ∂twinLaw hT d)=
      (∫ q in apart T,F q ∂twinLaw hT d)+(∫ q in same T,F q ∂twinLaw hT d)+
      (∫ q in nested T,F q ∂twinLaw hT d) := by
  have dis : Disjoint (apart T) (same T) :=
    Set.disjoint_left.mpr fun _ a b => (not_lt_of_ge b.2.1.le) a
  have nd : AEDisjoint (twinLaw hT d) (apart T ∪ same T) (nested T) := by
    refine measure_mono_null ?_ (ae_iff.mp (twin_valid hT d))
    rintro q ⟨a,b⟩ h
    have u : timeOrder q 2 < timeOrder q 3 := h.2.2.1
    rcases a with a|a
    · exact (not_lt_of_ge (u.trans b.2).le) a
    · exact (not_lt_of_ge b.2.le) a.2.2
  rw [orders,integral_union_ae nd (nested_meas T).nullMeasurableSet hi.integrableOn hi.integrableOn,
    setIntegral_union dis (same_meas T) hi.integrableOn hi.integrableOn]

theorem direct_sites (d : ℝ) (q : Twin T) :
    starts q 0+lifts d q 0=starts q 1 ∧
    starts q 1+lifts d q 1=starts q 0+orderedHopLattice (2*π/d) (left q).2.1 ∧
    starts q 2+lifts d q 2=starts q 3 ∧
    starts q 3+lifts d q 3=starts q 2+orderedHopLattice (2*π/d) (right q).2.1 := by
  simp [starts,lifts,lastLift,add_assoc]

end UV.BandExchange
