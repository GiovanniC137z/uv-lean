import UV.OpticalEndpointHopFaces

/-! The two time variables remain independent until diagonal inversion. This permits, in particular, all spatial marks of a single heat hop to stay at its own time. -/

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
open Hopping
variable {X Y Z : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    {n : ℕ} {l r j k : List (Fin n)} {ν : Measure Y} {ρ : Measure Z} [SFinite ν] [SFinite ρ]

def Wide (l r : List (Fin n)) (ν : Measure Y) (F : M.Base X n × Y→ℂ) :=
  Measurable F ∧ ∃ P : Power,∀ p : M.Path,M.inside p→Gap.envelope p≠⊤→∀ x : X,
    Chart beamLaw (M.radiation p) l r (M.pay P p) ν (fun z y=>F ((p,x,z),y))

def mixedLoop (D : M.Point X Y n→ℂ) (F G : M.Shore X Y n) (q : M.TracePoint X Y n) : ℂ :=
  D (M.project q)*port M.T (F.value false (M.project q)) (G.value true (M.project q)) q.2.2.2

theorem mixedLoop_m {D : M.Point X Y n→ℂ} (d : Measurable D) (F G : M.Shore X Y n) :
    Measurable (M.mixedLoop D F G) := by
  have u (H : M.Shore X Y n) (e : Bool) :
      Measurable (Function.uncurry (fun q : M.TracePoint X Y n=>H.value e (M.project q))) :=
    by
      let v := fun q : M.TracePoint X Y n × ℝ=>(M.project q.1,q.2)
      have mv : Measurable v := (M.project_m.comp measurable_fst).prodMk measurable_snd
      change Measurable (Function.uncurry (H.value e) ∘ v)
      exact (H.measurable e).comp mv
  exact (d.comp M.project_m).mul (M.port_m (f:=fun q=>F.value false (M.project q))
    (g:=fun q=>G.value true (M.project q)) (u F false) (u G true) measurable_snd.snd.snd)

theorem mixedLoop_sewn (D : M.Point X Y n→ℂ) (F G : M.Shore X Y n) (q : M.Point X Y n)
    (h : M.inside q.1.1) :
    Integrable (fun ξ=>M.mixedLoop D F G (q.1,q.2.1,q.2.2,ξ)) ∧
    (∫ ξ,M.mixedLoop D F G (q.1,q.2.1,q.2.2,ξ)) =
      D q * ∫ t,F.value false q t*G.value true q t ∂M.slab := by
  obtain ⟨i,e⟩:=port_sewn M.ht (F.bounded false q h) (G.bounded true q h)
  exact ⟨i.const_mul (D q),(integral_const_mul _ _).trans (congrArg (D q*·) e)⟩

theorem mixed_closed {D : M.Point X Y n→ℂ} (h : M.Block true l r ν D)
    (F G : M.Shore X Y n) :
    M.Wide (l++(F.main.ends.ids++G.extra.ids)) (r++(G.main.ends.ids++F.extra.ids)) (ν.prod (Measure.count.prod volume)) (M.mixedLoop D F G) := by
  obtain ⟨d,P,b⟩:=h
  let R:=F.main.power.cover G.main.power
  have m:=M.mixedLoop_m d F G
  refine ⟨m,P.times (R.times Power.inc),?_⟩
  intro p hp g x
  obtain ⟨W,w,v⟩:=b p hp x
  rw [pay_times]
  have u := (M.radiation_covers p).2.1
  have w' : Word beamLaw (M.radiation p) l r (M.pay P p) ν W:=⟨w.1,w.2.relax u⟩
  refine trace_mixed (fun z y k=>D ((p,x,z),y,k))
    (fun z y k=>F.value false ((p,x,z),y,k))
    (fun z y k=>G.value true ((p,x,z),y,k))
    M.ht w' (M.tariff_m R p) (M.tariff_cost R p) ((M.side_small false F.main.ends hp).relax u)
    ((M.side_small true G.main.ends hp).relax u)
    (M.static_small G.extra hp g) (M.static_small F.extra hp g) ?_ ?_
  · exact m.comp ((measurable_const.prodMk (measurable_const.prodMk measurable_fst)).prodMk measurable_snd)
  intro z
  filter_upwards [v z] with y a
  refine ⟨measurable_of_countable _,a,ae_of_all _ fun k=>?_⟩
  let q : M.Point X Y n:=((p,x,z),y,k)
  have h:=M.pay_cover F.main.power G.main.power p
  exact ⟨F.bounded false q hp,G.bounded true q hp,F.allocated false q hp g h.1,G.allocated true q hp g h.2⟩

end Model

end UV.OpticalMoment
