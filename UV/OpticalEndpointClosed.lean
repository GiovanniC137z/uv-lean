import UV.OpticalEndpointDiagram

/-! One independent charged carrier for every closed word. Parseval restores the sewn time exactly on each path before any absolute estimate. -/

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

variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {n : ℕ} {l r : List (Fin n)} {ν : Measure Y} [SFinite ν]

abbrev TracePoint (X Y : Type) (n : ℕ) := M.Base X n × Y × Site × ℝ

def project (q : M.TracePoint X Y n) : M.Point X Y n := (q.1,q.2.1,q.2.2.1)

theorem project_m : Measurable (M.project (X:=X) (Y:=Y) (n:=n)) :=
  measurable_fst.prodMk (measurable_snd.fst.prodMk measurable_snd.snd.fst)

def loop (D : M.Point X Y n→ℂ) (F G : M.Half X Y n) (q : M.TracePoint X Y n) : ℂ :=
  D (M.project q)*port M.T (F.value false (M.project q)) (G.value true (M.project q)) q.2.2.2

theorem loop_m {D : M.Point X Y n→ℂ} (d : Measurable D) (F G : M.Half X Y n) :
    Measurable (M.loop D F G) := by
  have u (H : M.Half X Y n) (e : Bool) :
      Measurable (Function.uncurry (fun q : M.TracePoint X Y n=>H.value e (M.project q))) :=
    by
      let v := fun q : M.TracePoint X Y n × ℝ=>(M.project q.1,q.2)
      have mv : Measurable v := (M.project_m.comp measurable_fst).prodMk measurable_snd
      change Measurable (Function.uncurry (H.value e) ∘ v)
      exact (H.measurable e).comp mv
  exact (d.comp M.project_m).mul (M.port_m (f:=fun q=>F.value false (M.project q))
    (g:=fun q=>G.value true (M.project q)) (u F false) (u G true) measurable_snd.snd.snd)

theorem loop_sewn (D : M.Point X Y n→ℂ) (F G : M.Half X Y n) (q : M.Point X Y n)
    (h : M.inside q.1.1) :
    Integrable (fun ξ=>M.loop D F G (q.1,q.2.1,q.2.2,ξ)) ∧
    (∫ ξ,M.loop D F G (q.1,q.2.1,q.2.2,ξ)) =
      D q * ∫ t,F.value false q t*G.value true q t ∂M.slab := by
  obtain ⟨i,e⟩:=port_sewn M.ht (F.bounded false q h) (G.bounded true q h)
  exact ⟨i.const_mul (D q),(integral_const_mul _ _).trans (congrArg (D q*·) e)⟩

theorem closed {D : M.Point X Y n→ℂ} (h : M.Block true l r ν D)
    (F G : M.Half X Y n) :
    M.Diagram (l++F.ends.ids) (r++G.ends.ids) (ν.prod (Measure.count.prod volume)) (M.loop D F G) := by
  obtain ⟨d,P,b⟩:=h
  let R:=F.power.cover G.power
  have m:=M.loop_m d F G
  refine ⟨m,P.times (R.times Power.inc),?_⟩
  intro p hp x
  obtain ⟨W,w,v⟩:=b p hp x
  rw [pay_times]
  refine trace_word (fun z y k=>D ((p,x,z),y,k))
    (fun z y k=>F.value false ((p,x,z),y,k))
    (fun z y k=>G.value true ((p,x,z),y,k))
    M.ht w (M.tariff_m R p) (M.tariff_cost R p) (M.side_small false F.ends hp)
    (M.side_small true G.ends hp) ?_ ?_
  · exact m.comp ((measurable_const.prodMk (measurable_const.prodMk measurable_fst)).prodMk measurable_snd)
  intro z
  filter_upwards [v z] with y a
  refine ⟨measurable_of_countable _,a,ae_of_all _ fun k=>?_⟩
  let q : M.Point X Y n:=((p,x,z),y,k)
  have h:=M.pay_cover F.power G.power p
  exact ⟨F.bounded false q hp,G.bounded true q hp,F.allocated false q hp h.1,G.allocated true q hp h.2⟩

end Model

end UV.OpticalMoment
