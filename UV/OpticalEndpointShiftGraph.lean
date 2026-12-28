import UV.OpticalEndpointShiftEdge
import UV.OpticalEndpointShiftPorts
import UV.OpticalEndpointHopPhysical

/-! A marked charged return retains its spatial sum and both untransformed time ends. Photon momenta are still free variables. -/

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


variable {X Y Z:Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
  {n a b d:ℕ} {l r j k:List (Fin n)} {ν:Measure Y} {ρ:Measure Z} [SFinite ν] [SFinite ρ]

theorem marked_cost {D : M.Point X Y n→ℂ} (h : M.Block true l r ν D)
    (F G : M.Shore X Y n) :
    M.Wide (l++(F.main.ends.ids++G.extra.ids)) (r++(G.main.ends.ids++F.extra.ids)) (ν.prod Measure.count)
      (fun q=>D q*(edgePrice M.T (F.value false q) (G.value true q):ℂ)) := by
  obtain ⟨d,P,b⟩:=h
  let R:=F.main.power.cover G.main.power
  have m:Measurable (fun q=>D q*(edgePrice M.T (F.value false q) (G.value true q):ℂ)) :=
    d.mul (Complex.measurable_ofReal.comp (edge_meas M.T (F.measurable false) (G.measurable true)))
  refine ⟨m,P.times (R.times Power.inc),?_⟩
  intro p hp g x
  obtain ⟨W,w,v⟩:=b p hp x
  rw [pay_times]
  have u := (M.radiation_covers p).2.1
  have w' : Word beamLaw (M.radiation p) l r (M.pay P p) ν W:=⟨w.1,w.2.relax u⟩
  refine trace_edge (fun z y k=>D ((p,x,z),y,k))
    (fun z y k=>F.value false ((p,x,z),y,k))
    (fun z y k=>G.value true ((p,x,z),y,k))
    w' (M.tariff_m R p) (M.tariff_cost R p) ((M.side_small false F.main.ends hp).relax u)
    ((M.side_small true G.main.ends hp).relax u)
    (M.static_small G.extra hp g) (M.static_small F.extra hp g) ?_ ?_
  · exact m.comp ((measurable_const.prodMk (measurable_const.prodMk measurable_fst)).prodMk measurable_snd)
  intro z
  filter_upwards [v z] with y a
  refine ⟨measurable_of_countable _,a,ae_of_all _ fun k=>?_⟩
  let q : M.Point X Y n:=((p,x,z),y,k)
  have h:=M.pay_cover F.main.power G.main.power p
  exact ⟨F.bounded false q hp,G.bounded true q hp,F.allocated false q hp g h.1,G.allocated true q hp g h.2⟩

def Staged (l r:List (Fin n)) (ν:Measure Y)
    (D:M.Base X n × Y→ℂ) (P:M.Base X n × Y→Ports d) :=
  Measurable D ∧ Ports.regular P ∧ (∀ q,M.inside q.1.1→(P q).valid) ∧
  M.Wide l r ν (fun q=>D q*((P q).cost M.T:ℂ))

def unsewn (F G:M.Shore X Y n) (q:M.Point X Y n) : Ports 1 :=
  ⟨fun _=>F.value false q,fun _=>G.value true q⟩

theorem marked_port {D:M.Point X Y n→ℂ} (h:M.Route X n true l r ν D) (F G:M.Shore X Y n) :
    M.Staged (l++(F.main.ends.ids++G.extra.ids)) (r++(G.main.ends.ids++F.extra.ids))
      (ν.prod Measure.count) D (M.unsewn F G) := by
  have b:=M.route_rule h
  refine ⟨b.1,⟨fun _=>F.measurable false,fun _=>G.measurable true⟩,
    fun q hq=>⟨fun _=>F.bounded false q hq,fun _=>G.bounded true q hq⟩,?_⟩
  simpa only [unsewn,Ports.cost,Fintype.prod_unique] using M.marked_cost b F G

end Model

end UV.OpticalMoment
