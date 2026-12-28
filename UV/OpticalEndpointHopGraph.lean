import UV.OpticalEndpointHopClosed
import UV.OpticalEndpointGraphs

/-! All numbers of traces and open lines, including arbitrary products of measured endpoints. Each trace keeps its own spatial lattice and real carrier. -/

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

omit [SFinite ν] in
theorem widen {F : M.Base X n × Y→ℂ} (h : M.Diagram l r ν F) : M.Wide l r ν F := by
  obtain ⟨f,P,a⟩:=h
  refine ⟨f,P,fun p hp _ x=>?_⟩
  have u:=a p hp x
  exact ⟨u.1,u.2.relax (M.radiation_covers p).2.1⟩

theorem wide_product {F : M.Base X n × Y→ℂ} {A : M.Base X n × Z→ℂ}
    (h : M.Wide l r ν F) (g : M.Wide j k ρ A) :
    M.Wide (l++j) (r++k) (ν.prod ρ)
      (fun q : M.Base X n × Y × Z=>F (q.1,q.2.1)*A (q.1,q.2.2)) := by
  obtain ⟨m,P,b⟩:=h
  obtain ⟨e,Q,c⟩:=g
  refine ⟨(m.comp (measurable_fst.prodMk measurable_snd.fst)).mul
    (e.comp (measurable_fst.prodMk measurable_snd.snd)),P.times Q,?_⟩
  intro p hp g₀ x
  rw [pay_times]
  exact (b p hp g₀ x).join (c p hp g₀ x)

theorem wide_factor {F : M.Base X n × Y→ℂ} (h : M.Wide l r ν F)
    (H : M.Mask (fun q : M.Base X n × Y=>q.1.1)) :
    M.Wide l r ν (fun q=>H.value q*F q) := by
  obtain ⟨m,P,b⟩:=h
  have f:=H.m.mul m
  refine ⟨f,H.order.times P,?_⟩
  intro p hp g x
  rw [pay_times]
  have a:=b p hp g x
  have u : Measurable (fun q : Modes4 n × Y=>
      H.value ((p,x,q.1),q.2)*F ((p,x,q.1),q.2)) :=
    f.comp ((measurable_const.prodMk (measurable_const.prodMk measurable_fst)).prodMk measurable_snd)
  refine ⟨u,?_⟩
  have w := (simple_bound beamLaw (M.radiation p) (M.pay H.order p) n).mul a.2
  refine w.mono u.enorm.lintegral_prod_right' (fun z=>?_) le_rfl
  rw [←lintegral_const_mul' (M.pay H.order p) _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro y
  dsimp only
  rw [enorm_mul]
  exact mul_le_mul' (H.local_bound ((p,x,z),y) hp) le_rfl

inductive Bare (X : Type) [MeasurableSpace X] (n : ℕ) :
    List (Fin n)→List (Fin n)→{Y : Type}→ [MeasurableSpace Y]→(ν : Measure Y)→
      [SFinite ν]→(M.Base X n × Y→ℂ)→Prop where
  | ordinary {Y : Type} [MeasurableSpace Y] {ν : Measure Y} [SFinite ν] {l r F}
      (h:M.Graph X n l r ν F) : Bare X n l r ν F
  | original {Y : Type} [MeasurableSpace Y] {ν : Measure Y} [SFinite ν] {l r D}
      (h : M.Route X n true l r ν D) (F G : M.Shore X Y n) :
      Bare X n (l++(F.main.ends.ids++G.extra.ids)) (r++(G.main.ends.ids++F.extra.ids))
        (ν.prod (Measure.count.prod volume)) (M.mixedLoop D F G)
  | factor {Y : Type} [MeasurableSpace Y] {ν : Measure Y} [SFinite ν] {l r F}
      (h : Bare X n l r ν F) (H : M.Mask (fun q : M.Base X n × Y=>q.1.1)) :
      Bare X n l r ν (fun q=>H.value q*F q)
  | product {Y Z : Type} [MeasurableSpace Y] [MeasurableSpace Z]
      {ν : Measure Y} {ρ : Measure Z} [SFinite ν] [SFinite ρ] {l r u v F G}
      (f : Bare X n l r ν F) (g : Bare X n u v ρ G) :
      Bare X n (l++u) (r++v) (ν.prod ρ) (fun q=>F (q.1,q.2.1)*G (q.1,q.2.2))

theorem bare_rule {F : M.Base X n × Y→ℂ} (h : M.Bare X n l r ν F) :
    M.Wide l r ν F := by
  induction h with
  | ordinary a=>exact M.widen (M.graph_rule a)
  | original a F G=>exact M.mixed_closed (M.route_rule a) F G
  | factor _ H ih=>exact M.wide_factor ih H
  | product _ _ ih ik=>exact M.wide_product ih ik

end Model

end UV.OpticalMoment
