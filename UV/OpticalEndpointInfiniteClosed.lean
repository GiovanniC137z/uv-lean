import UV.OpticalEndpointInfiniteHalves
import UV.OpticalEndpointInfiniteUnsplit
import UV.OpticalEndpointInfiniteDiagram

/-! One independent continuous frequency and carrier per closed charged trace. The signed integral gives the unsplit time product by Parseval. -/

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

variable {Y : Type} [MeasurableSpace Y]
    {l r : List (Fin n)} {ν : Measure Y} [SFinite ν]

abbrev TracePoint (Y : Type) := K.Base × Y × Spatial × ℝ

def project (q : K.TracePoint Y) : K.Point Y := (q.1,q.2.1,q.2.2.1)

theorem project_m : Measurable (K.project (X:=X) (Y:=Y) (n:=n)) :=
  measurable_fst.prodMk (measurable_snd.fst.prodMk measurable_snd.snd.fst)

def loop (D : K.Point Y→ℂ) (F G : K.Half Y) (q : K.TracePoint Y) : ℂ :=
  D (K.project q)*port K.M.T (F.value false (K.project q)) (G.value true (K.project q)) q.2.2.2

theorem loop_m {D : K.Point Y→ℂ} (d : Measurable D) (F G : K.Half Y) :
    Measurable (K.loop D F G) := by
  have u (H : K.Half Y) (e : Bool) :
      Measurable (Function.uncurry (fun q : K.TracePoint Y=>H.value e (K.project q))) :=
    by
      let v := fun q : K.TracePoint Y × ℝ=>(K.project q.1,q.2)
      have mv : Measurable v := (K.project_m.comp measurable_fst).prodMk measurable_snd
      change Measurable (Function.uncurry (H.value e) ∘ v)
      exact (H.measurable e).comp mv
  exact (d.comp K.project_m).mul (K.M.port_m (f:=fun q=>F.value false (K.project q))
    (g:=fun q=>G.value true (K.project q)) (u F false) (u G true) measurable_snd.snd.snd)

theorem loop_sewn (D : K.Point Y→ℂ) (F G : K.Half Y) (q : K.Point Y)
    (h : K.M.inside q.1.1) :
    Integrable (fun ξ=>K.loop D F G (q.1,q.2.1,q.2.2,ξ)) ∧
    (∫ ξ,K.loop D F G (q.1,q.2.1,q.2.2,ξ)) =
      D q * ∫ t,F.value false q t*G.value true q t ∂K.M.slab := by
  obtain ⟨i,e⟩:=port_sewn K.M.ht (F.bounded false q h) (G.bounded true q h)
  exact ⟨i.const_mul (D q),(integral_const_mul _ _).trans (congrArg (D q*·) e)⟩

theorem closed {D : K.Point Y→ℂ} (h : K.Block true l r ν D)
    (F G : K.Half Y) :
    K.Diagram (l++F.ends) (r++G.ends) (ν.prod ((volume : Measure Spatial).prod volume)) (K.loop D F G) := by
  obtain ⟨d,P,b⟩:=h
  let R:=F.power.cover G.power
  have m:=K.loop_m d F G
  refine ⟨m,P.times (R.times Power.inc),?_⟩
  intro p hp x
  obtain ⟨W,w,v⟩:=b p hp x
  rw [pay_times]
  refine trace_word (fun z y k=>D ((p,x,z),y,k))
    (fun z y k=>F.value false ((p,x,z),y,k))
    (fun z y k=>G.value true ((p,x,z),y,k))
    K.M.ht w (K.cost.tariff_m R p) (K.cost.tariff_cost R p) (K.side_small false F.ends hp x)
    (K.side_small true G.ends hp x) ?_ ?_
  · exact m.comp ((measurable_const.prodMk (measurable_const.prodMk measurable_fst)).prodMk measurable_snd)
  intro z
  filter_upwards [v z] with y a
  refine ⟨d.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id)),a,ae_of_all _ fun k=>?_⟩
  let q : K.Point Y:=((p,x,z),y,k)
  have h:=K.cost.pay_cover F.power G.power p
  exact ⟨F.bounded false q hp,G.bounded true q hp,F.allocated false q hp h.1,G.allocated true q hp h.2⟩

end Fiber

end ContinuousLoop

end UV.OpticalMoment
