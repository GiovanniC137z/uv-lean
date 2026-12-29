import UV.OpticalEndpointBundleLegs
import UV.OpticalEndpointBundleSliced

/-! On a single half use its exact slab operator. Across the cut use the spatial injection and terminal row. The four possible placements hold at the L² level. -/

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


open SlabKernel AllStrength Magnetic
variable {X:Type} [MeasurableSpace X] (μ:Measure X) [IsFiniteMeasure μ]
variable (K L R:Entry X)

def depart := M.endRead K μ false M.T

theorem depart_rep (v:Lp ℂ 2 (M.spaceTime μ)) :
    ∀ᵐ x ∂μ,M.depart μ K v x=∫ y,M.directSlot false M.T y.1*K.hop y.1 x y.2*v y ∂M.spaceTime μ :=
  ((M.timeRead K μ false v).atX M.T).rep μ

def segmentOp (r l i:Bool) (v:Lp ℂ 2 (M.half.spaceTime μ)) :=
  if r=l then
    (if r then -M.half.fullOp K μ (!i) v else M.half.fullOp K μ i v)
  else if i=l then
    (if i then -M.half.inlet μ (M.half.depart μ K v)
      else M.half.inlet μ (M.half.depart μ K v))
  else 0

theorem segment_rep (r l i:Bool) (v:Lp ℂ 2 (M.half.spaceTime μ)) :
    ∀ᵐ x ∂M.half.spaceTime μ,M.portion μ K r l i v x=M.segmentOp μ K r l i v x := by
  let F:=M.half.inlet μ (M.half.depart μ K v)
  filter_upwards [M.block_interior μ,operator_coe _ (M.half.fullEdge K i) v,
    operator_coe _ (M.half.fullEdge K (!i)) v,Lp.coeFn_neg (M.half.fullOp K μ (!i) v),
    M.half.inlet_rep μ (M.half.depart μ K v),Lp.coeFn_neg F,
    (Measure.quasiMeasurePreserving_snd (μ:=M.half.slab)).ae (M.half.depart_rep μ K v),
    Lp.coeFn_zero ℂ 2 (M.half.spaceTime μ)] with x hx a b c d e g z
  have h:M.portion μ K r l i v x=(∫ y,M.partSlot r l i x.1 y.1*K.hop y.1 x.2 y.2*v y
      ∂M.half.spaceTime μ):=by
    apply integral_congr_ae
    filter_upwards [M.block_interior μ] with y hy
    rw [M.part_exact r l i hx hy]
  change M.half.fullOp K μ i v x=_ at a
  change M.half.fullOp K μ (!i) v x=_ at b
  change (-F) x= -F x at e
  rw [h]
  unfold segmentOp partSlot
  by_cases q:r=l
  · simp only [if_pos q]
    by_cases t:r=true
    · simp only [if_pos t,neg_mul,integral_neg]
      rw [c,Pi.neg_apply,b]
      rfl
    simp only [if_neg t]
    exact a.symm
  simp only [if_neg q]
  by_cases p:i=l
  · simp only [if_pos p,mul_assoc,integral_const_mul]
    by_cases j:i=true
    · simp only [if_pos j]
      rw [e,show F x=_ from d,g,neg_mul]
      simp only [mul_assoc]
    simp only [if_neg j]
    rw [d,g]
    simp only [mul_assoc]
  simp only [if_neg p,zero_mul,integral_zero]
  exact z.symm

theorem both_segments (r i:Bool) (v:Lp ℂ 2 (M.spaceTime μ))
    (a:M.halved K false L) (d:M.halved K true R) :
    M.halfRead μ r (M.fullOp K μ i v)=M.segmentOp μ L r false i (M.halfRead μ false v)+
      M.segmentOp μ R r true i (M.halfRead μ true v) := by
  apply Lp.ext
  filter_upwards [M.separated μ K L R r i v a d,
    M.segment_rep μ L r false i (M.halfRead μ false v),
    M.segment_rep μ R r true i (M.halfRead μ true v),
    Lp.coeFn_add (M.segmentOp μ L r false i (M.halfRead μ false v))
      (M.segmentOp μ R r true i (M.halfRead μ true v))] with x e f g h
  rw [e,f,g,h,Pi.add_apply]

end Model

end UV.OpticalMoment
