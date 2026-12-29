import UV.OpticalEndpointArbitraryMatrixMeasure
import UV.OpticalEndpointArbitraryRates
import UV.OpticalEndpointArbitraryBasis
import UV.OpticalEndpointArbitraryParameter

/-! The pathwise onsite transfer. The off-support value is chosen to be zero for the hopping kernel and is never used in a physical matrix element. -/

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


open AllStrength UV.FixedShell Clifford
open scoped Matrix Matrix.Norms.L2Operator


open scoped Classical
def movingBackground (p:M.Path) (A:Flux) (e:ℝ) : Background Mesh where
  hop t x y:=if M.inside p then M.spatialStep p A e t x y else 0
  m:=by
    by_cases h:M.inside p
    · simp only [if_pos h]
      exact M.spatialStep_m (p:=fun _=>p) measurable_const (constant_flux A)
        measurable_const measurable_fst measurable_snd.fst measurable_snd.snd
    · simp only [if_neg h];exact measurable_const
  C:=if h:M.inside p then (M.step_bounded p h).choose else 0
  nn:=by
    split
    · rename_i h;exact (M.step_bounded p h).choose_spec.1
    · exact le_rfl
  b t x y:=by
    by_cases h:M.inside p
    · rw [if_pos h,dif_pos h]
      exact (M.step_bounded p h).choose_spec.2 A e t x y
    · rw [if_neg h,dif_neg h,norm_zero]
  adj t x y:=by split;exact M.spatialStep_adj ..;exact (map_zero _).symm

abbrev CarrierBasis (I:Type) := HilbertBasis I ℂ (Lp ℂ 2 (M.spaceTime M.meshLaw))

theorem has_carrier_basis : ∃ I:Type,Countable I ∧ Nonempty (M.CarrierBasis I) :=
  has_complex_basis _

variable {I:Type} [DecidableEq I] (b:M.CarrierBasis I)
def movingDet (p:M.Path) (A:Flux) (e:ℝ) :=
  M.slabPartition (M.movingBackground p A e) M.meshLaw b

theorem movingDet_pos [Countable I] (p:M.Path) (A:Flux) (e:ℝ) :
    0<M.movingDet b p A e:=M.slab_strict _ _ b

theorem movingDet_initial (p:M.Path) (A:Flux) :
    M.movingDet b p A 0=M.movingDet b p noField 0 := by
  have h (i:Bool) : M.fullOp (M.movingBackground p A 0).toEntry M.meshLaw i=
      M.fullOp (M.movingBackground p noField 0).toEntry M.meshLaw i := by
    let F:=fun a=>M.fullEdge (M.movingBackground p a 0).toEntry i
    ext f : 1
    apply Lp.ext
    filter_upwards [SlabKernel.operator_coe _ (F A) f,SlabKernel.operator_coe _ (F noField) f]
      with x u v
    rw [fullOp,fullOp,u,v]
    simp only [F,fullEdge,movingBackground,spatialStep,matrixLift,oneImage,zero_mul]
  rw [movingDet,movingDet,slabPartition,slabPartition,h,h]

variable {Ω:Type} [MeasurableSpace Ω] {p:Ω→M.Path} {A:Ω→Flux} {u:Ω→ℝ}
  (mp:Measurable p) (ma:flux_m A) (me:Measurable u)
include mp ma me

theorem movingDet_meas [Countable I] :
    Measurable (fun z=>M.movingDet b (p z) (A z) (u z)) := by
  let K:=fun z i=>M.fullEdge (M.movingBackground (p z) (A z) (u z)).toEntry i
  have k (i:Bool) : Measurable (fun q:(Ω × (ℝ × Mesh)) × (ℝ × Mesh)=>
      (K q.1.1 i).val q.1.2 q.2) := by
    apply (M.timeSlots.bareSlot_m i measurable_fst.snd.fst measurable_snd.fst).mul
    exact Measurable.ite (M.inside_m.preimage (mp.comp measurable_fst.fst))
      (M.spatialStep_m (mp.comp measurable_fst.fst) (flux_comp ma measurable_fst.fst)
        (me.comp measurable_fst.fst) measurable_snd.fst measurable_fst.snd.snd measurable_snd.snd)
      measurable_const
  exact Complex.continuous_re.measurable.comp (partition_measurable _
    (fun z=>K z true) (fun z=>K z false) (k true) (k false) b)

end Model

end UV.OpticalMoment
