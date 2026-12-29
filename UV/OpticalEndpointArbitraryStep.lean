import UV.OpticalEndpointArbitraryDissipation
import UV.OpticalEndpointArbitrarySlice
import UV.OpticalEndpointArbitraryBackground

/-! Factor the full directed kernel at the source time of the spatial hop. The same spatial operator occurs in both slots. -/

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


open SlabKernel AllStrength
variable {X:Type} [MeasurableSpace X] (K:Background X) (μ:Measure X) [IsFiniteMeasure μ]

def fullEdge (i:Bool) : Bounded (ℝ × X) where
  val u v := M.directSlot i u.1 v.1*K.hop v.1 u.2 v.2
  measurable:=(M.timeSlots.bareSlot_m i measurable_fst.fst measurable_snd.fst).mul
    (K.m.comp (measurable_snd.fst.prodMk (measurable_fst.snd.prodMk measurable_snd.snd)))
  bound:=K.C
  nonneg:=K.nn
  bounded u v:=(norm_mul_le _ _).trans ((mul_le_mul (M.slot_one i u.1 v.1)
    (K.b _ _ _) (norm_nonneg _) zero_le_one).trans_eq (one_mul _))

abbrev spaceTime := M.slab.prod μ
abbrev fullOp (i:Bool) := operator (M.spaceTime μ) (M.fullEdge K i)
def slotSample (i:Bool) (f:AllStrength.Sample (ℝ × X)) :=
  output (M.spaceTime μ) (M.fullEdge K i) (f.vec (M.spaceTime μ))

theorem slot_vec (i:Bool) (f:AllStrength.Sample (ℝ × X)) :
    (M.slotSample K μ i f).vec (M.spaceTime μ) = M.fullOp K μ i (f.vec (M.spaceTime μ)) :=
  output_vec _ _ _

theorem slot_factor (i:Bool) (f:AllStrength.Sample (ℝ × X)) (t:ℝ) (x:X) :
    (M.slotSample K μ i f).val (t,x)=M.timeStep i ((K.applySpace μ f).atY x).val t := by
  let H:=M.fullEdge K i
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
      change (∫ y,(M.directSlot i t s*K.hop s x y)*f.val (s,y) ∂μ)=
        M.directSlot i t s*(∫ y,K.hop s x y*f.val (s,y) ∂μ)
      simp_rw [mul_assoc,integral_const_mul]

theorem slot_slice (f:AllStrength.Sample (ℝ × X)) (x:X) :
    let a:=((K.applySpace μ f).atY x).vec M.slab
    ((M.slotSample K μ false f).atY x).vec M.slab=M.Pleg a ∧
    ((M.slotSample K μ true f).atY x).vec M.slab= -M.Qleg a := by
  let b:=(K.applySpace μ f).atY x
  obtain ⟨u,v⟩:=M.timeStep_rep b.val (b.mem M.slab)
  constructor
  · symm
    apply AllStrength.Sample.uniq
    filter_upwards [u] with t ht
    exact ht.trans (M.slot_factor K μ false f t x).symm
  · symm
    apply AllStrength.Sample.uniq
    filter_upwards [v] with t ht
    exact ht.trans (M.slot_factor K μ true f t x).symm

end Model

end UV.OpticalMoment
