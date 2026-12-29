import UV.OpticalEndpointOrderedClose

/-! Expansion into one spatial momentum for each zero-charge trace, with all times in their original slots. -/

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


open SlabKernel SlabOrder
variable (p:M.Path) (hp:M.inside p)
theorem close_integral (P:Bounded TwoBandPoint) :
    HasSum (fun k=>∫ q,M.closeTone p P k q ∂M.boxLaw.prod M.boxLaw)
      (∫ x,∫ y,P.val x y*(M.slabHop p noField 0 hp true).val y x ∂M.boxLaw ∂M.boxLaw) := by
  let K:=M.slabHop p noField 0 hp true
  let G:=fun q:TwoBandPoint × TwoBandPoint=>P.val q.1 q.2*K.val q.2 q.1
  have i:Integrable G (M.boxLaw.prod M.boxLaw):=by
    refine Integrable.of_bound (P.measurable.mul (K.measurable.comp measurable_swap)).aestronglyMeasurable
      (P.bound*K.bound) (ae_of_all _ fun q=>?_ )
    exact (norm_mul_le ..).trans (mul_le_mul (P.bounded ..) (K.bounded ..) (norm_nonneg _) P.nonneg)
  have a:∀ᵐ x ∂M.boxLaw,x.2∈M.cell:=Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem M.cell_m)
  obtain ⟨D,d,b⟩:=M.closeTone_cost p P
  rw [←integral_prod _ i]
  refine integrated_series d (M.closeTone_m p P) b ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae a,Measure.quasiMeasurePreserving_snd.ae a]
    with q h r
  exact M.closeTone_sum p P hp _ _ h r

abbrev durations (n:ℕ) := Measure.pi (fun _:Idx n=>M.slab)
def timedWord (k:Site) (n:ℕ) (v:Idx n→ℝ) :=
  ∏ i:Idx n,(M.band p k (decide (i.val%2=0))).val (v i) (v (i+1))

theorem timed_i (k:Site) (n:ℕ) : Integrable (M.timedWord p k n) (M.durations n) := by
  let K:=M.band p k
  refine Integrable.of_bound (Measurable.aestronglyMeasurable ?_)
    (∏ i:Idx n,(K (decide (i.val%2=0))).bound) (ae_of_all _ fun v=>?_ )
  · exact Finset.measurable_prod _ fun i _=>(K (decide (i.val%2=0))).measurable.comp (f:=fun v:Idx n→ℝ=>(v i,v (i+1)))
      ((measurable_pi_apply i).prodMk (measurable_pi_apply (i+1)))
  · rw [timedWord,norm_prod]
    exact Finset.prod_le_prod (fun _ _=>norm_nonneg _) (fun i _=>(K _).bounded ..)

include hp in
theorem time_trace (n:ℕ) :
    HasSum (fun k=>∫ v,M.timedWord p k n v ∂M.durations n) (M.orderedCycle p noField 0 n) := by
  let K:=M.slabHop p noField 0 hp
  have h:=M.close_integral p hp (oddChain M.boxLaw (K false) (K true) n)
  rw [M.ordered_position p noField 0 hp n] at h
  refine h.congr_fun ?_
  intro k
  rw [M.closeTone_value p (M.odd_transport k p hp n),closed_cycle_vertex_integral]
  refine integral_congr_ae (ae_of_all _ fun v=>Finset.prod_congr rfl fun i _=>?_)
  simp only [cycleSlot,finRotate_succ_apply]
  split <;> simp_all only [decide_true,decide_false]

end Model

end UV.OpticalMoment
