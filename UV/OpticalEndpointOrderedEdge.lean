import UV.OpticalEndpointOrderedPhase
import UV.OpticalEndpointOrderedDirected

/-! The ordered space-time kernel with a moving heat lapse. There is no determinism or temporal smoothness condition on the measured phases. -/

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


open scoped Classical

def stepSpace (p:M.Path) (A:Flux) (e:ℝ) (t:ℝ) (x y:Spatial) :=
  if x∈M.cell ∧ y∈M.cell then M.allImages p A e (t,x,y) else 0
def edgeValue (p:M.Path) (A:Flux) (e:ℝ) (i:Bool) (x y:TwoBandPoint) :=
  M.directSlot i x.1 y.1 * M.stepSpace p A e y.1 x.2 y.2

variable {Ω:Type} [MeasurableSpace Ω] {p:Ω→M.Path} {A:Ω→Flux}
def flux_m (A:Ω→Flux) := ∀ k,Measurable (fun x:Ω × Address=>(A x.1).dose x.2 k)
theorem constant_flux (B:Flux) : flux_m (fun _:Ω=>B) :=
  fun k=>(B.m k).comp measurable_snd

theorem flux_comp (m:flux_m A) {Y:Type} [MeasurableSpace Y] {f:Y→Ω} (h:Measurable f) :
    flux_m (fun y=>A (f y)) :=
  fun k=>(m k).comp ((h.comp measurable_fst).prodMk measurable_snd)

theorem images_m {u:Ω→ℝ} {a:Ω→Address} (mp:Measurable p) (ma:flux_m A)
    (me:Measurable u) (h:Measurable a) :
    Measurable (fun x=>M.allImages (p x) (A x) (u x) (a x)) := by
  have b:Measurable (fun x=>M.lapseAt (p x) (a x).1) :=
    measurable_const.mul (M.pulse_cont.measurable.comp (M.eval_m mp (M.clip_m.comp h.fst)))
  have w (k:LiftIndex) : Measurable (fun x=>M.oneImage (p x) (A x) (u x) (a x) k) := by
    have d:Measurable (fun x=>(A x).dose (a x) k):=(ma k).comp (measurable_id.prodMk h)
    unfold oneImage liftedDensity twoBandDisplacementDensity
    fun_prop
  exact measurable_of_tendsto_metrizable' (atTop:Filter (Finset LiftIndex))
    (fun s=>Finset.measurable_sum s (fun k _=>w k))
    (tendsto_pi_nhds.mpr (fun x=>(M.oneImage_sum (p x) (A x) (u x) (a x)).of_norm.hasSum))

theorem edge_m {u:Ω→ℝ} {x y:Ω→TwoBandPoint} (mp:Measurable p) (ma:flux_m A)
    (me:Measurable u) (i:Bool) (a:Measurable x) (b:Measurable y) :
    Measurable (fun z=>M.edgeValue (p z) (A z) (u z) i (x z) (y z)) :=
  (M.timeSlots.bareSlot_m i a.fst b.fst).mul
    (Measurable.ite ((M.cell_m.preimage a.snd).inter (M.cell_m.preimage b.snd))
      (M.images_m mp ma me (b.fst.prodMk (a.snd.prodMk b.snd))) measurable_const)

theorem step_reverse (p:M.Path) (A:Flux) (e t:ℝ) (x y:Spatial) :
    M.stepSpace p A e t y x=conj (M.stepSpace p A e t x y) := by
  unfold stepSpace
  by_cases h:x∈M.cell ∧ y∈M.cell
  · rw [if_pos h,if_pos h.symm,M.images_rev]
  · rw [if_neg h,if_neg (mt And.symm h),map_zero]

end Model

end UV.OpticalMoment
