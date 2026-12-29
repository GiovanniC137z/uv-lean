import UV.RelativisticFlightSeaResult
import UV.MassTowerVisits

/-! Retarded and advanced kernels with unbounded level-dependent masses on the full slab. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.OpticalMoment

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.NeutralTipPair UV.MovingChargedDepth
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed
open scoped NNReal RealInnerProductSpace Classical
open UV.Flight
open Product
namespace Model
variable {M:Model}
open CircleClock RadialCut ProbabilityTheory
attribute [local instance] RadialCut.lawProb radial_stationary
open Hopping Hopping.Window Gap Magnetic
local notation "S" => Spatial
open AllStrength SlabKernel
namespace Tower

/-- All levels use the same clock and slab. The spectral parameter is
the mass-shell rate of the output level and need not be bounded above. -/
structure Rates (M:Model) (X:Type) where
  speed:X→ℝ
  lo:∀ x,M.m≤speed x

namespace Rates
variable {X:Type} [MeasurableSpace X] [Countable X] [MeasurableSingletonClass X]
  (R:Rates M X) (K:Entry X) (μ:Measure X) [IsFiniteMeasure μ]

def band (x:X):Model:={M with m:=R.speed x,hm:=M.hm.trans_le (R.lo x)}
theorem slot_m (i:Bool):Measurable (fun z:(ℝ × X) × ℝ × X=>(R.band z.1.2).directSlot i z.1.1 z.2.1):=by
  have h:Measurable (fun z: (ℝ × ℝ) × X=>(R.band z.2).directSlot i z.1.1 z.1.2):=
    measurable_from_prod_countable_left fun x=>(R.band x).timeSlots.bareSlot_m i measurable_fst measurable_snd
  exact h.comp ((measurable_fst.fst.prodMk measurable_snd.fst).prodMk measurable_fst.snd)

def fullEdge (i:Bool) : Bounded (ℝ × X) where
  val u v := (R.band u.2).directSlot i u.1 v.1*K.hop v.1 u.2 v.2
  measurable:=(R.slot_m i).mul
    (K.m.comp (measurable_snd.fst.prodMk (measurable_fst.snd.prodMk measurable_snd.snd)))
  bound:=K.C
  nonneg:=K.nn
  bounded u v:=(norm_mul_le _ _).trans ((mul_le_mul ((R.band u.2).slot_one i u.1 v.1)
    (K.b _ _ _) (norm_nonneg _) zero_le_one).trans_eq (one_mul _))

abbrev fullOp (i:Bool) := operator (M.spaceTime μ) (R.fullEdge K i)
def slotSample (i:Bool) (f:AllStrength.Sample (ℝ × X)) :=
  output (M.spaceTime μ) (R.fullEdge K i) (f.vec (M.spaceTime μ))

theorem slot_vec (i:Bool) (f:AllStrength.Sample (ℝ × X)) :
    (R.slotSample K μ i f).vec (M.spaceTime μ) = R.fullOp K μ i (f.vec (M.spaceTime μ)) :=
  output_vec _ _ _

theorem slot_factor (i:Bool) (f:AllStrength.Sample (ℝ × X)) (t:ℝ) (x:X) :
    (R.slotSample K μ i f).val (t,x)=(R.band x).timeStep i ((K.applySpace μ f).atY x).val t := by
  let H:=R.fullEdge K i
  have hi:Integrable (fun p=>H.val (t,x) p*f.val p) (M.spaceTime μ) := by
    refine Integrable.of_bound ?_ (H.bound*f.C) ?_
    · exact ((H.measurable.comp (measurable_const.prodMk measurable_id)).mul f.m).aestronglyMeasurable
    · exact ae_of_all _ fun p=>(norm_mul_le _ _).trans
        (mul_le_mul (H.bounded _ _) (f.b p) (norm_nonneg _) H.nonneg)
  calc
    _=∫ p,H.val (t,x) p*f.val p ∂M.spaceTime μ := by
      apply integral_congr_ae
      filter_upwards [f.rep (M.spaceTime μ)] with p hp
      rw [hp]
    _= _ := by
      rw [integral_prod _ hi,timeStep]
      apply integral_congr_ae
      refine ae_of_all _ fun s=>?_
      change (∫ y,((R.band x).directSlot i t s*K.hop s x y)*f.val (s,y) ∂μ)=
        (R.band x).directSlot i t s*(∫ y,K.hop s x y*f.val (s,y) ∂μ)
      simp_rw [mul_assoc,integral_const_mul]

theorem slot_slice (f:AllStrength.Sample (ℝ × X)) (x:X) :
    let a:=((K.applySpace μ f).atY x).vec M.slab
    ((R.slotSample K μ false f).atY x).vec M.slab=(R.band x).Pleg a ∧
    ((R.slotSample K μ true f).atY x).vec M.slab= -(R.band x).Qleg a := by
  let b:=(K.applySpace μ f).atY x
  obtain ⟨u,v⟩:=(R.band x).timeStep_rep b.val (b.mem M.slab)
  constructor
  · symm
    apply AllStrength.Sample.uniq
    filter_upwards [u] with t ht
    exact ht.trans (R.slot_factor K μ false f t x).symm
  · symm
    apply AllStrength.Sample.uniq
    filter_upwards [v] with t ht
    exact ht.trans (R.slot_factor K μ true f t x).symm

end Rates
end Tower
end Model
end UV.OpticalMoment
