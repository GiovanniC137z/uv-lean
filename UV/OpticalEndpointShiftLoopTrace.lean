import UV.OpticalEndpointShiftResTerm
import UV.OpticalEndpointShiftCycleSum

/-! An absolutely integrable complex trace of all unmarked returns, still depending on the entire lifted angular path. -/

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
variable (M : Model false)
open CircleClock RadialCut ProbabilityTheory
attribute [local instance] RadialCut.lawProb radial_stationary


open Hopping

def loopTrace (l:ℤ) (q:M.History) (u:Cycle) :=
  ∫ y,cycleRoot u*M.movingReturn q l u y ∂M.slab

theorem loopTrace_m (l:ℤ) (q:M.History) : Measurable (M.loopTrace l q) := by
  suffices m:Measurable (fun x:Cycle × ℝ=>cycleRoot x.1*M.movingReturn q l x.1 x.2) from
    (m.stronglyMeasurable.integral_prod_right' (ν:=M.slab)).measurable
  let w:=fun x:Cycle × ℝ=>M.field q.1 (M.shift l q) x.1.2.2.1
  have r:Measurable (Function.uncurry w):=M.field_m (p:=fun _=>q.1) (φ:=fun _=>M.shift l q)
    (k:=fun x:Cycle × ℝ=>x.1.2.2.1) measurable_const measurable_fst.snd.snd.fst
    ((M.shift_c l q).measurable.comp measurable_snd)
  let F:=fun i (x:Cycle × ℝ)=>M.resTerm (w x) i x.1.2.1 x.1.2.2.2 x.2
  have mf (i:Bool) : Measurable (F i) :=
    M.res_m (V:=w) r i measurable_fst.snd.fst measurable_fst.snd.snd.snd measurable_snd
  exact (measurable_from_prod_countable_right (f:=Function.uncurry F) mf).comp
    (f:=fun x:Cycle × ℝ=>(x.1.1,x)) (measurable_fst.fst.prodMk measurable_id)

theorem loopTrace_b (hb:M.E.b=0) (l:ℤ) (q:M.History) (u:Cycle) :
    ‖M.loopTrace l q u‖≤M.loopPrice q.1 u := by
  refine (norm_integral_le_of_norm_le_const (μ:=M.slab) (C:=|M.g| * ‖M.vHop q.1 u.2.2.1 u.2.1‖)
    (ae_of_all _ fun y=>?_)).trans_eq ?_
  · rw [movingReturn,M.actual_return,norm_mul,norm_mul,norm_mul,
      markPhase,norm_prod]
    simp only [M.shift_unit,Finset.prod_const_one,mul_one]
    exact (mul_le_of_le_one_left (by positivity) (cycleRoot_small _)).trans
      (mul_le_mul (M.cycleOut_le hb ..) (M.cycleBack_le hb ..) (norm_nonneg _) (abs_nonneg _))
  · rw [Measure.real,slab,Measure.restrict_apply_univ,Real.volume_Ioc,sub_zero,
      ENNReal.toReal_ofReal M.ht.le,loopPrice]
    ring

theorem loopTrace_i (hb:M.E.b=0) (small:2*|M.g|<M.m) (l:ℤ) (q:M.History) (hp:M.inside q.1) :
    Integrable (M.loopTrace l q) M.cycles := by
  obtain ⟨_,_,c⟩:=M.cycle_integral small
  exact (c q.1 hp).1.mono' (M.loopTrace_m l q).aestronglyMeasurable
    (ae_of_all _ (M.loopTrace_b hb l q))

end Model

end UV.OpticalMoment
