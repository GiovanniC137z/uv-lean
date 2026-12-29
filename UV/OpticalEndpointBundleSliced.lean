import UV.OpticalEndpointBundleRetraction
import UV.OpticalEndpointBundleReadout

/-! Restriction of a slab operator to the two inward time charts. Both the kernel and the vector are pulled back before the leg factorization. -/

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

def halved (r:Bool) (A:Entry X) :=
  ∀ t∈Ioo 0 M.half.T,∀ x y,K.hop (M.foldTime r t) x y=A.hop t x y

theorem halved_flip (r:Bool) (h:M.halved K r L) : M.halved K.dagger r L.dagger :=
  fun t a x y=>congrArg conj (h t a y x)

def portion (r l i:Bool) (v:Lp ℂ 2 (M.half.spaceTime μ)) (x:ℝ × X) :=
  ∫ y,M.directSlot i (M.foldTime r x.1) (M.foldTime l y.1)*K.hop y.1 x.2 y.2*v y
    ∂M.half.spaceTime μ

theorem separated (r i:Bool) (v:Lp ℂ 2 (M.spaceTime μ))
    (a:M.halved K false L) (d:M.halved K true R) :
    ∀ᵐ x ∂M.half.spaceTime μ,
      M.halfRead μ r (M.fullOp K μ i v) x=
        M.portion μ L r false i (M.halfRead μ false v) x+
        M.portion μ R r true i (M.halfRead μ true v) x := by
  filter_upwards [M.half_rep μ r (M.fullOp K μ i v),
    M.block_ae μ r (operator_coe _ (M.fullEdge K i) v)] with x t e
  let F:=M.fullEdge K i
  let g (y:ℝ × X):=F.val (M.foldPoint r x) y*v y
  have m:Measurable g:=(F.measurable.comp (measurable_const.prodMk measurable_id)).mul
    (Lp.stronglyMeasurable v).measurable
  have h:Integrable g (M.spaceTime μ):=by
    apply (((Lp.memLp v).integrable (by norm_num)).norm.const_mul F.bound).mono'
      m.aestronglyMeasurable
    exact ae_of_all _ fun y=>(norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_right (F.bounded _ _) (norm_nonneg _))
  have c (l:Bool) (E:Entry X) (j:M.halved K l E) :
      (∫ y,g (M.foldPoint l y) ∂M.half.spaceTime μ)=
        M.portion μ E r l i (M.halfRead μ l v) x := by
    apply integral_congr_ae
    filter_upwards [M.block_interior μ,M.half_rep μ l v] with y hy q
    change M.directSlot i (M.foldTime r x.1) (M.foldTime l y.1)*
      K.hop (M.foldTime l y.1) x.2 y.2*v (M.foldPoint l y)=_
    rw [j _ hy,q]
  rw [t,e,M.block_integral μ m h,c false L a,c true R d]

end Model

end UV.OpticalMoment
