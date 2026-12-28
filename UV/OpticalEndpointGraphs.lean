import UV.OpticalEndpointWordRules

/-! Finite Wick graphs before connected subtraction. All factors share a single history and a single tuple of independent photon variables. Spatial conservation and polarization masks may depend on the complete configuration. -/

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
    {n : ℕ} {l r : List (Fin n)} {ν : Measure Y}

theorem evaluate [SFinite ν] {F : M.Point X Y n→ℂ} (h : M.Block false l r ν F) (k : Site) :
    M.Diagram l r ν (fun q=>F (q.1,q.2,k)) := by
  obtain ⟨m,P,b⟩:=h
  have f : Measurable (fun q : M.Base X n × Y=>F (q.1,q.2,k)) :=
    m.comp (measurable_fst.prodMk (measurable_snd.prodMk measurable_const))
  refine ⟨f,P,?_⟩
  intro p hp x
  obtain ⟨W,w,a⟩:=b p hp x
  have d : Measurable (fun q : Modes4 n × Y=>F ((p,x,q.1),q.2,k)) :=
    f.comp ((measurable_const.prodMk (measurable_const.prodMk measurable_fst)).prodMk measurable_snd)
  refine ⟨d,w.2.mono d.enorm.lintegral_prod_right' (fun z=>lintegral_mono_ae ?_) le_rfl⟩
  filter_upwards [a z] with y g
  exact (show ∀ j,‖F ((p,x,z),y,j)‖ₑ≤W y z from g) k

theorem multiplier {F : M.Base X n × Y→ℂ} [SFinite ν] (h : M.Diagram l r ν F)
    (H : M.Mask (fun q : M.Base X n × Y=>q.1.1)) :
    M.Diagram l r ν (fun q=>H.value q*F q) := by
  obtain ⟨m,P,b⟩:=h
  have f:=H.m.mul m
  refine ⟨f,H.order.times P,?_⟩
  intro p hp x
  rw [pay_times]
  have a:=b p hp x
  have u : Measurable (fun q : Modes4 n × Y=>
      H.value ((p,x,q.1),q.2)*F ((p,x,q.1),q.2)) :=
    f.comp ((measurable_const.prodMk (measurable_const.prodMk measurable_fst)).prodMk measurable_snd)
  refine ⟨u,?_⟩
  have w := (simple_bound beamLaw (M.pay M.lineCost p) (M.pay H.order p) n).mul a.2
  refine w.mono u.enorm.lintegral_prod_right' (fun z=>?_) le_rfl
  rw [←lintegral_const_mul' (M.pay H.order p) _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro y
  dsimp only
  rw [enorm_mul]
  exact mul_le_mul' (H.local_bound ((p,x,z),y) hp) le_rfl

inductive Graph (X : Type) [MeasurableSpace X] (n : ℕ) :
    List (Fin n)→List (Fin n)→{Y : Type}→ [MeasurableSpace Y]→(ν : Measure Y)→
      [SFinite ν]→(M.Base X n × Y→ℂ)→Prop where
  | vacuum : Graph X n [] [] (Measure.dirac ()) (fun _=>1)
  | probes {Y : Type} [MeasurableSpace Y] {ν : Measure Y} [SFinite ν] {l r F}
      (h : M.Route X n false l r ν F) (k : Site) :
      Graph X n l r ν (fun q=>F (q.1,q.2,k))
  | chain {Y : Type} [MeasurableSpace Y] {ν : Measure Y} [SFinite ν] {l r F}
      (h : M.Route X n true l r ν F) :
      Graph X n l r (ν.prod Measure.count) F
  | trace {Y : Type} [MeasurableSpace Y] {ν : Measure Y} [SFinite ν] {l r D}
      (h : M.Route X n true l r ν D) (F G : M.Half X Y n) :
      Graph X n (l++F.ends.ids) (r++G.ends.ids) (ν.prod (Measure.count.prod volume)) (M.loop D F G)
  | factor {Y : Type} [MeasurableSpace Y] {ν : Measure Y} [SFinite ν] {l r F}
      (h : Graph X n l r ν F) (H : M.Mask (fun q : M.Base X n × Y=>q.1.1)) :
      Graph X n l r ν (fun q=>H.value q*F q)
  | product {Y Z : Type} [MeasurableSpace Y] [MeasurableSpace Z]
      {ν : Measure Y} {ρ : Measure Z} [SFinite ν] [SFinite ρ] {l r u v F G}
      (f : Graph X n l r ν F) (g : Graph X n u v ρ G) :
      Graph X n (l++u) (r++v) (ν.prod ρ) (fun q=>F (q.1,q.2.1)*G (q.1,q.2.2))

theorem graph_rule [SFinite ν] {F : M.Base X n × Y→ℂ} (h : M.Graph X n l r ν F) :
    M.Diagram l r ν F := by
  induction h with
  | vacuum => exact M.identity_line X n
  | probes h k => exact M.evaluate (M.route_rule h) k
  | chain h => exact M.opened (M.route_rule h)
  | trace h F G => exact M.closed (M.route_rule h) F G
  | factor _ H ih => exact M.multiplier ih H
  | product _ _ ih ik => exact M.combine ih ik

end Model

end UV.OpticalMoment
