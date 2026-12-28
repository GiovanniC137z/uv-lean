import UV.OpticalEndpointInfiniteRoute

/-! The density grammar covers all finite traced and open components, independent spatial carriers, bounded multipliers and tensor products with shared history and frequency labels. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.SectorPlane UV.NeutralTipPair

namespace ContinuousLoop

open Product Model

namespace Fiber
variable {X : Type} [MeasurableSpace X] {n : ℕ} (K : Fiber X n)

variable {Y : Type} [MeasurableSpace Y] {l r : List (Fin n)} {ν : Measure Y}

theorem multiplier {F : K.Base × Y→ℂ} [SFinite ν] (h : K.Diagram l r ν F)
    (H : K.cost.Mask (fun q : K.Base × Y=>q.1.1)) :
    K.Diagram l r ν (fun q=>H.value q*F q) := by
  obtain ⟨m,P,b⟩:=h
  have f:=H.m.mul m
  refine ⟨f,H.order.times P,?_⟩
  intro p hp x
  rw [pay_times]
  have a:=b p hp x
  have u : Measurable (fun q : Modes ℝ n × Y=>
      H.value ((p,x,q.1),q.2)*F ((p,x,q.1),q.2)) :=
    f.comp ((measurable_const.prodMk (measurable_const.prodMk measurable_fst)).prodMk measurable_snd)
  refine ⟨u,?_⟩
  have w := (simple_bound (volume : Measure ℝ) (K.cost.pay K.pr p) (K.cost.pay H.order p) n).mul a.2
  refine w.mono u.enorm.lintegral_prod_right' (fun z=>?_) le_rfl
  rw [←lintegral_const_mul' (K.cost.pay H.order p) _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro y
  dsimp only
  rw [enorm_mul]
  exact mul_le_mul' (H.local_bound ((p,x,z),y) hp) le_rfl

inductive Graph :
    List (Fin n)→List (Fin n)→{Y : Type}→ [MeasurableSpace Y]→(ν : Measure Y)→
      [SFinite ν]→(K.Base × Y→ℂ)→Prop where
  | vacuum : Graph [] [] (Measure.dirac ()) (fun _=>1)
  | probes {Y : Type} [MeasurableSpace Y] {ν : Measure Y} [SFinite ν] {l r F}
      (h : K.Route false l r ν F)
      {k : K.Base × Y→Spatial} (p : Measurable k) :
      Graph l r ν (fun q=>F (q.1,q.2,k q))
  | chain {Y : Type} [MeasurableSpace Y] {ν : Measure Y} [SFinite ν] {l r F}
      (h : K.Route true l r ν F) :
      Graph l r (ν.prod (volume : Measure Spatial)) F
  | trace {Y : Type} [MeasurableSpace Y] {ν : Measure Y} [SFinite ν] {l r D}
      (h : K.Route true l r ν D) (F G : K.Half Y) :
      Graph (l++F.ends) (r++G.ends) (ν.prod ((volume : Measure Spatial).prod volume)) (K.loop D F G)
  | factor {Y : Type} [MeasurableSpace Y] {ν : Measure Y} [SFinite ν] {l r F}
      (h : Graph l r ν F) (H : K.cost.Mask (fun q : K.Base × Y=>q.1.1)) :
      Graph l r ν (fun q=>H.value q*F q)
  | product {Y Z : Type} [MeasurableSpace Y] [MeasurableSpace Z]
      {ν : Measure Y} {ρ : Measure Z} [SFinite ν] [SFinite ρ] {l r u v F G}
      (f : Graph l r ν F) (g : Graph u v ρ G) :
      Graph (l++u) (r++v) (ν.prod ρ) (fun q=>F (q.1,q.2.1)*G (q.1,q.2.2))

theorem graph_rule [SFinite ν] {F : K.Base × Y→ℂ} (h : K.Graph l r ν F) :
    K.Diagram l r ν F := by
  induction h with
  | vacuum => exact K.identity_line
  | probes h k => exact K.open_at (K.route_rule h) k
  | chain h => exact K.opened (K.route_rule h)
  | trace h F G => exact K.closed (K.route_rule h) F G
  | factor _ H ih => exact K.multiplier ih H
  | product _ _ ih ik => exact K.combine ih ik

end Fiber

end ContinuousLoop

end UV.OpticalMoment
