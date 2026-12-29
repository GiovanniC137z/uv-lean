import UV.RelativisticFlightTowerEnd

/-! Cut a variable-mass kernel into its four restrictions to the time half-slabs. The right half is reflected. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.OpticalMoment

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.NeutralTipPair UV.MovingChargedDepth
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed
open scoped NNReal Classical
open Product
namespace Model
variable {M:Model}
open CircleClock RadialCut ProbabilityTheory
attribute [local instance] RadialCut.lawProb radial_stationary
open Hopping Hopping.Window Gap Magnetic
local notation "S" => Spatial
open AllStrength SlabKernel
namespace Tower
namespace Rates
variable {X:Type} [MeasurableSpace X] [Countable X] [MeasurableSingletonClass X]
  (R:Rates M X) (K:Entry X) (μ:Measure X) [IsFiniteMeasure μ]
variable (L W:Entry X)

def half:Rates M.half X:=⟨R.speed,R.lo⟩
def portion (r l i:Bool) (v:Lp ℂ 2 (M.half.spaceTime μ)) (x:ℝ × X) :=
  ∫ y,(R.band x.2).directSlot i (M.foldTime r x.1) (M.foldTime l y.1)*K.hop y.1 x.2 y.2*v y
    ∂M.half.spaceTime μ

theorem separated (r i:Bool) (v:Lp ℂ 2 (M.spaceTime μ))
    (a:M.halved K false L) (d:M.halved K true W) :
    ∀ᵐ x ∂M.half.spaceTime μ,
      M.halfRead μ r (R.fullOp K μ i v) x=
        R.portion L μ r false i (M.halfRead μ false v) x+
        R.portion W μ r true i (M.halfRead μ true v) x := by
  filter_upwards [M.half_rep μ r (R.fullOp K μ i v),
    M.block_ae μ r (operator_coe _ (R.fullEdge K i) v)] with x t e
  let F:=R.fullEdge K i
  let g (y:ℝ × X):=F.val (M.foldPoint r x) y*v y
  have m:Measurable g:=(F.measurable.comp (f:=fun y=>(M.foldPoint r x,y)) (measurable_const.prodMk measurable_id)).mul
    (Lp.stronglyMeasurable v).measurable
  have h:Integrable g (M.spaceTime μ):=by
    apply (((Lp.memLp v).integrable (by norm_num)).norm.const_mul F.bound).mono'
      m.aestronglyMeasurable
    exact ae_of_all _ fun y=>(norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_right (F.bounded _ _) (norm_nonneg _))
  have c (l:Bool) (E:Entry X) (j:M.halved K l E) :
      (∫ y,g (M.foldPoint l y) ∂M.half.spaceTime μ)=
        R.portion E μ r l i (M.halfRead μ l v) x := by
    apply integral_congr_ae
    filter_upwards [M.block_interior μ,M.half_rep μ l v] with y hy q
    change (R.band x.2).directSlot i (M.foldTime r x.1) (M.foldTime l y.1)*
      K.hop (M.foldTime l y.1) x.2 y.2*v (M.foldPoint l y)=_
    rw [j _ hy,q]
  rw [t,e,M.block_integral μ m h,c false L a,c true W d]

end Rates
end Tower
end Model
end UV.OpticalMoment
