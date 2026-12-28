import UV.ExchangeDepthTwinGauss
import UV.ExchangeDepthTwinBound
import UV.ExchangeProbe

/-! Both insertions are evaluated on the oriented four-chord current of a common transverse probe. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.BandExchange
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.ClosedReturn UV.RevisionSpectrum UV.NeutralTipMaxwell UV.NeutralTipPair UV.SectorPlane UV.NeutralTipCharge
open scoped ENNReal

attribute [local instance] Real.fact_zero_lt_one
variable {T d κ m : ℝ}

def pairRead (hT : 0<T) (d : ℝ) (B : SlabProbe T) (q : ReturnHistory T) :=
  probeChord (2*π/d) B (projIcc 0 T hT.le q.1.1.1) (firstR q) q.2.2.1 (firstLift q) +
  probeChord (2*π/d) B (projIcc 0 T hT.le q.1.1.2) (lastR q)
    (q.2.2.1+firstLift q) (lastLift d q)

def twinRead (hT : 0<T) (d : ℝ) (B : SlabProbe T) (q : Twin T) :=
  pairRead hT d B (left q)+pairRead hT d B (right q)

theorem pairRead_meas (hT : 0<T) (d : ℝ) (B : SlabProbe T) : Measurable (pairRead hT d B) := by
  have mp := (continuous_projIcc (h:=hT.le)).measurable
  have b : Measurable (fun q : ReturnHistory T => q.2.2.1) := measurable_snd.snd.fst
  have c := (probe_chord_continuous (2*π/d) B).measurable
  exact (c.comp (((mp.comp measurable_fst.fst.fst).prodMk firstR_continuous.measurable).prodMk
    (b.prodMk firstLift_continuous.measurable))).add
    (c.comp (((mp.comp measurable_fst.fst.snd).prodMk lastR_continuous.measurable).prodMk
      ((b.add firstLift_continuous.measurable).prodMk (lastLift_measurable d))))

theorem twinRead_meas (hT : 0<T) (d : ℝ) (B : SlabProbe T) : Measurable (twinRead hT d B) :=
  ((pairRead_meas hT d B).comp left_meas).add ((pairRead_meas hT d B).comp right_meas)

theorem read_cap (hT : 0<T) (hd : 0<d) (B : SlabProbe T) (q : ReturnHistory T) :
    |pairRead hT d B q|≤‖B‖*size d q := by
  unfold pairRead
  apply (abs_add_le ..).trans
  apply (add_le_add (probe_chord_bound ..) (probe_chord_bound ..)).trans
  rw [←mul_add]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left
    (add_nonneg zero_le_one ((return_cost_data hd).2 _))) (norm_nonneg _)

theorem size_sum_cap (hd : 0<d) (q : Twin T) :
    size d (left q)+size d (right q)≤2*(size d (left q)*size d (right q)) := by
  have a := size_one hd (left q)
  have b := size_one hd (right q)
  linarith only [le_mul_of_one_le_left (zero_le_one.trans b) a,
    le_mul_of_one_le_right (zero_le_one.trans a) b]

theorem twinRead_cap (hT : 0<T) (hd : 0<d) (B : SlabProbe T) (q : Twin T) :
    |twinRead hT d B q|≤ 2*‖B‖*(size d (left q)*size d (right q)) := by
  unfold twinRead
  apply (abs_add_le ..).trans
  apply (add_le_add (read_cap hT hd B _) (read_cap hT hd B _)).trans
  rw [←mul_add]
  exact (mul_le_mul_of_nonneg_left (size_sum_cap hd q) (norm_nonneg _)).trans_eq (by ring)

theorem twinCost_cap (hd : 0<d) (q : Twin T) (h : valid q) :
    twinCost d q ≤ 4*(size d (left q)*size d (right q)) := by
  have e (p : ReturnHistory T) : returnCost d p ≤ size d p :=
    le_add_of_le_of_nonneg (le_add_of_nonneg_left zero_le_one) (by positivity)
  linarith only [twinCost_bound hd q h,e (left q),e (right q),size_sum_cap hd q]

theorem twin_valid (hT : 0<T) (d : ℝ) : ∀ᵐ q ∂twinLaw hT d, valid q := by
  have h : ∀ᵐ q ∂switchLaw hT, q.1∈returnTimes T :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem (return_times_meas T))
  exact Measure.quasiMeasurePreserving_fst.ae ((radLifts hT).2 _ h)

end UV.BandExchange
