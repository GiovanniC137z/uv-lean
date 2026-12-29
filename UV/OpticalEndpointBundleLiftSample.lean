import UV.OpticalEndpointBundleInletPair

/-! A dense class for testing the interface operator. Resolvent images of these inputs have bounded measurable representatives on each fixed slab. -/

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

variable {I:Type} [DecidableEq I] (b:HilbertBasis I ℂ (Lp ℂ 2 (M.spaceTime μ)))

theorem sample_ext (g h:Lp ℂ 2 μ→ℂ) (a:Continuous g) (d:Continuous h)
    (e:∀ v:AllStrength.Sample X, g (v.vec μ)=h (v.vec μ)) : g=h := by
  apply (Lp.simpleFunc.denseRange (E:=ℂ) (μ:=μ)
    (by norm_num : (2:ℝ≥0∞)≠⊤)).equalizer a d
  funext x
  let f:=Lp.simpleFunc.toSimpleFunc x
  obtain ⟨C,t⟩:=f.exists_forall_norm_le
  let v:AllStrength.Sample X:=⟨f,f.measurable,|C|,abs_nonneg _,fun z=>(t z).trans (le_abs_self _)⟩
  have j:(x:Lp ℂ 2 μ)=v.vec μ:=v.uniq _ _ (Lp.simpleFunc.toSimpleFunc_eq_toFun x).symm
  change g (x:Lp ℂ 2 μ)=h (x:Lp ℂ 2 μ)
  rw [j,e]

variable (v:AllStrength.Sample X)

def inletSample : AllStrength.Sample (ℝ × X) where
  val z:=M.directSlot false M.T z.1*v.val z.2
  m:=(M.timeSlots.bareSlot_m false measurable_const measurable_fst).mul (v.m.comp measurable_snd)
  C:=v.C
  nn:=v.nn
  b _:=(norm_mul_le _ _).trans ((mul_le_mul (M.slot_one ..) (v.b _) (norm_nonneg _)
    zero_le_one).trans_eq (one_mul _))

theorem sample_inlet : (M.inletSample v).vec (M.spaceTime μ)=M.inlet μ (v.vec μ) := by
  symm
  apply AllStrength.Sample.uniq
  filter_upwards [M.inlet_rep μ (v.vec μ),M.interior_time μ,
    (Measure.quasiMeasurePreserving_snd (μ:=M.slab)).ae (v.rep μ)] with x a t w
  rw [a,w,inletSample]
  simp only [directSlot,bareSlot_explicit,Bool.false_eq_true,if_false,if_pos t.2]
  rfl

theorem sample_solution :
    let Z:=M.retTerms μ K b
    ∃ y:AllStrength.Sample (ℝ × X),
      y.vec (M.spaceTime μ)-Z.op (y.vec (M.spaceTime μ))=M.inlet μ (v.vec μ) := by
  intro Z
  let x:=M.inlet μ (v.vec μ)
  let f:=M.inletSample v
  let g:=M.timeRead K.dagger μ true (M.fwd K μ (Z.res x))
  let y:AllStrength.Sample (ℝ × X):=
    ⟨fun z=>f.val z+g.val z,f.m.add g.m,_,add_nonneg f.nn g.nn,
      fun z=>(norm_add_le _ _).trans (add_le_add (f.b _) (g.b _))⟩
  let ρ:=M.spaceTime μ
  have p:g.vec ρ=Z.op (Z.res x):=by
    rw [show Z.op=M.bwd K μ*M.fwd K μ from M.ret_op μ K b]
    exact M.read_vec ..
  have e:y.vec ρ=f.vec ρ+g.vec ρ:=by
    symm
    apply y.uniq (M.spaceTime μ)
    filter_upwards [Lp.coeFn_add (f.vec ρ) (g.vec ρ),f.rep ρ,g.rep ρ] with z a c d
    rw [a,Pi.add_apply,c,d]
  have h:Z.res x-Z.op (Z.res x)=x:=DFunLike.congr_fun (Z.right (M.ret_live μ K b)) _
  rw [p,show f.vec ρ=x from M.sample_inlet μ v,←eq_add_of_sub_eq h] at e
  exact ⟨y,by rw [e];exact h⟩

end Model

end UV.OpticalMoment
