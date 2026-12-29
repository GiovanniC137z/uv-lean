import UV.RelativisticFlightTowerReturn

/-! Bounded tests lift to bounded representatives of the half-slab solution. -/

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
variable {I:Type} [DecidableEq I] (b:HilbertBasis I ℂ (Lp ℂ 2 (M.spaceTime μ)))
open UV.ExpandedFredholm

variable (v:AllStrength.Sample X)

def inletSample : AllStrength.Sample (ℝ × X) where
  val z:=(R.band z.2).directSlot false M.T z.1*v.val z.2
  m:=(measurable_from_prod_countable_left (f:=fun z:ℝ × X=>(R.band z.2).directSlot false M.T z.1)
    fun x=>(R.band x).timeSlots.bareSlot_m false measurable_const measurable_id).mul (v.m.comp measurable_snd)
  C:=v.C
  nn:=v.nn
  b z:=(norm_mul_le _ _).trans ((mul_le_mul ((R.band z.2).slot_one ..) (v.b _) (norm_nonneg _)
    zero_le_one).trans_eq (one_mul _))

theorem sample_inlet : (R.inletSample v).vec (M.spaceTime μ)=R.inlet μ (v.vec μ) := by
  symm
  apply AllStrength.Sample.uniq
  filter_upwards [R.inlet_rep μ (v.vec μ),M.interior_time μ,
    (Measure.quasiMeasurePreserving_snd (μ:=M.slab)).ae (v.rep μ)] with x a t w
  rw [a,w,inletSample]
  simp only [directSlot,bareSlot_explicit,Bool.false_eq_true,if_false,if_pos t.2]
  rfl

theorem sample_solution :
    let Z:=R.retTerms K μ b
    ∃ y:AllStrength.Sample (ℝ × X),
      y.vec (M.spaceTime μ)-Z.op (y.vec (M.spaceTime μ))=R.inlet μ (v.vec μ) := by
  intro Z
  let x:=R.inlet μ (v.vec μ)
  let f:=R.inletSample v
  let g:=R.timeRead K.dagger μ true (R.fwd K μ (Z.res x))
  let y:AllStrength.Sample (ℝ × X):=
    ⟨fun z=>f.val z+g.val z,f.m.add g.m,_,add_nonneg f.nn g.nn,
      fun z=>(norm_add_le _ _).trans (add_le_add (f.b _) (g.b _))⟩
  let ρ:=M.spaceTime μ
  have p:g.vec ρ=Z.op (Z.res x):=by
    rw [show Z.op=R.bwd K μ*R.fwd K μ from R.ret_op K μ b]
    exact R.read_vec ..
  have e:y.vec ρ=f.vec ρ+g.vec ρ:=by
    symm
    apply y.uniq (M.spaceTime μ)
    filter_upwards [Lp.coeFn_add (f.vec ρ) (g.vec ρ),f.rep ρ,g.rep ρ] with z a c d
    rw [a,Pi.add_apply,c,d]
  have h:Z.res x-Z.op (Z.res x)=x:=DFunLike.congr_fun (Z.right (R.ret_live K μ b)) _
  rw [p,show f.vec ρ=x from R.sample_inlet μ v,←eq_add_of_sub_eq h] at e
  exact ⟨y,by rw [e];exact h⟩

end Rates
end Tower
end Model
end UV.OpticalMoment
