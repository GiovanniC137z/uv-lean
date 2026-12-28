import UV.OpticalEndpointShiftCycle

/-! Measurable unmarked returns and their exact two-end bound. The string measure contains the hopping price for every internal length. -/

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

theorem flip_m {Ω:Type} [MeasurableSpace Ω] {f:Ω→ℂ} (m:Measurable f) (i:Bool) :
    Measurable (fun x=>flipEntry i (f x)) := by
  cases i
  · exact m
  · exact continuous_star.measurable.comp m

theorem cycle_m {Ω:Type} [MeasurableSpace Ω] {p:Ω→M.Path} {q:Ω→Cycle}
    (a:Measurable p) (b:Measurable q) :
    Measurable (Function.uncurry (fun x=>M.cycleOut (p x) (q x))) ∧
    Measurable (Function.uncurry (fun x=>M.cycleBack (p x) (q x))) := by
  have u:=M.vHop_m a b.snd.snd.fst
  have v:Measurable (fun x=>M.vHop (p x) (q x).2.2.1 (q x).2.1):=
    u.comp (f:=fun x:Ω=>(x,(q x).2.1)) (measurable_id.prodMk b.snd.fst)
  have f (i:Bool) : Measurable (fun x:Ω × ℝ=>
      flipEntry i (M.vHop (p x.1) (q x.1).2.2.1 x.2)*M.bareSlot (!i) x.2 (q x.1).2.1) :=
    (flip_m (f:=fun x:Ω × ℝ=>M.vHop (p x.1) (q x.1).2.2.1 x.2) u i).mul (M.bareSlot_m _ measurable_snd (b.snd.fst.comp measurable_fst))
  have w:Measurable (Function.uncurry (fun x:Ω × ℝ=>M.vHop (p x.1) (q x.1).2.2.1)) :=
    u.comp (f:=fun y:(Ω × ℝ) × ℝ=>(y.1.1,y.2)) (measurable_fst.fst.prodMk measurable_snd)
  have g (i:Bool) : Measurable (fun x:Ω × ℝ=>
      flipEntry (!i) (M.vHop (p x.1) (q x.1).2.2.1 (q x.1).2.1)*
      M.paidHops (M.vHop (p x.1) (q x.1).2.2.1) i i (q x.1).2.1 x.2 (q x.1).2.2.2) :=
    ((flip_m v (!i)).comp measurable_fst).mul (M.paid_m (w:=fun x:Ω × ℝ=>M.vHop (p x.1) (q x.1).2.2.1) w i i
      (b.snd.fst.comp measurable_fst) measurable_snd (b.snd.snd.snd.comp measurable_fst))
  have choose {F:Bool→Ω × ℝ→ℂ} (u:∀ i,Measurable (F i)) :
      Measurable (fun x:Ω × ℝ=>F (q x.1).1 x) :=
    (measurable_from_prod_countable_right (f:=Function.uncurry F) u).comp (f:=fun x:Ω × ℝ=>((q x.1).1,x))
      ((b.fst.comp measurable_fst).prodMk measurable_id)
  exact ⟨choose (F:=fun i (x:Ω × ℝ)=>
      flipEntry i (M.vHop (p x.1) (q x.1).2.2.1 x.2)*M.bareSlot (!i) x.2 (q x.1).2.1) f,
    choose (F:=fun i (x:Ω × ℝ)=>
      flipEntry (!i) (M.vHop (p x.1) (q x.1).2.2.1 (q x.1).2.1)*
        M.paidHops (M.vHop (p x.1) (q x.1).2.2.1) i i (q x.1).2.1 x.2 (q x.1).2.2.2) g⟩

def loopPrice (p:M.Path) (q:Cycle) := M.T*|M.g| * ‖M.vHop p q.2.2.1 q.2.1‖
theorem loopPrice_m (p:M.Path) : Measurable (M.loopPrice p) :=
  measurable_const.mul (((M.vHop_m (p:=fun _:Cycle=>p) measurable_const measurable_snd.snd.fst).comp
    (measurable_id.prodMk measurable_snd.fst)).norm)
theorem loopPrice_nn (p:M.Path) (q:Cycle) : 0≤M.loopPrice p q :=
  mul_nonneg (mul_nonneg M.ht.le (abs_nonneg _)) (norm_nonneg _)

theorem cycle_edge (hb:M.E.b=0) (p:M.Path) (u:Cycle) :
    edgePrice M.T (M.cycleOut p u) (M.cycleBack p u) ≤ M.loopPrice p u :=
  (edge_constant M.ht (abs_nonneg _) (norm_nonneg _) (M.cycleOut_le hb p u)
    (M.cycleBack_le hb p u)).trans_eq (mul_assoc ..).symm

end Model

end UV.OpticalMoment
