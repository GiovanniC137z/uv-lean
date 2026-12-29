import UV.OpticalEndpointOrderedCurrent
import UV.OpticalEndpointOrderedBasis

/-! One jointly measurable Maxwell field for the whole slab. Antisymmetrisation enforces exact reversal at every sample and preserves every finite-dimensional law. -/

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


open SlabOrder UV.SlabPhoton
variable {I:Type} [Countable I] (b:HilbertBasis I ℝ NoiseSpace)

theorem gauge_process :
    ∃ G:(M.Path × Address × LiftIndex) × (I→ℝ)→ℝ, Measurable G ∧
      ∀ y:M.Path × Address × LiftIndex,
      (fieldVar b (M.current y.1 y.2.1 y.2.2):(I→ℝ)→ℝ) =ᵐ[white I] (fun ξ=>G (y,ξ)) :=
  measure_process b (fun y:M.Path × Address × LiftIndex=>M.current y.1 y.2.1 y.2.2)
    (fun i=>M.current_m (b i))

def rawGauge := Classical.choose (M.gauge_process b)
def backAddress (a:Address) : Address := (a.1,a.2.2,a.2.1)
def orientedGauge (u:M.Path × (I→ℝ)) (a:Address) (n:LiftIndex) :=
  (M.rawGauge b ((u.1,a,n),u.2)-M.rawGauge b ((u.1,backAddress a,-n),u.2))/2

theorem orientedGauge_m (n:LiftIndex) :
    Measurable (fun z:(M.Path × (I→ℝ)) × Address=>M.orientedGauge b z.1 z.2 n) := by
  have m:Measurable (M.rawGauge b):=(Classical.choose_spec (M.gauge_process b)).1
  have h:Measurable backAddress:=measurable_fst.prodMk (measurable_snd.snd.prodMk measurable_snd.fst)
  exact ((m.comp ((measurable_fst.fst.prodMk
    (measurable_snd.prodMk measurable_const)).prodMk measurable_fst.snd)).sub
    (m.comp ((measurable_fst.fst.prodMk
    ((h.comp measurable_snd).prodMk measurable_const)).prodMk measurable_fst.snd))).div_const _

def gauge (u:M.Path × (I→ℝ)) : Flux where
  dose:=M.orientedGauge b u
  m n:=(M.orientedGauge_m b n).comp (f:=fun a=>(u,a)) (measurable_const.prodMk measurable_id)
  rev t x y n:=by
    simp only [orientedGauge,backAddress,neg_neg]
    ring

theorem gauge_m : flux_m (M.gauge b) := M.orientedGauge_m b

theorem gauge_ae (p:M.Path) (a:Address) (n:LiftIndex) :
    (fun ξ=>(M.gauge b (p,ξ)).dose a n) =ᵐ[white I] (fieldVar b (M.current p a n):(I→ℝ)→ℝ) := by
  rcases a with ⟨t,x,y⟩
  have m:=(Classical.choose_spec (M.gauge_process b)).2
  have u:=m (p,(t,x,y),n)
  have v:=m (p,(t,y,x),-n)
  simp only [M.current_rev,field_minus] at v
  filter_upwards [u,v,Lp.coeFn_neg (fieldVar b (M.current p (t,x,y) n))] with ξ r s l
  simp only [gauge,orientedGauge,rawGauge,backAddress,←r,←s,l,Pi.neg_apply]
  ring

end Model

end UV.OpticalMoment
