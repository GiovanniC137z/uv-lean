import UV.OpticalEndpointCharged

/-! An entire physical visit, including both orientations of all its electromagnetic marks. At one retained vertex the Gaussian controls the trace. At an ordinary visit only the local derivative loss is paid. -/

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

variable {X : Type} [MeasurableSpace X] {n : ℕ}

def unsplit (H : Option (M.Vertex X n)) (A B : Bundle n) (q : M.Point X ℝ n) :=
  M.localValue H q*(M.tips false A q.1.1 q.2.1 q.1.2.2*M.tips true B q.1.1 q.2.1 q.1.2.2)

theorem unsplit_m (H : Option (M.Vertex X n)) (A B : Bundle n) :
    Measurable (M.unsplit H A B) :=
  (M.local_m H).mul ((M.tips_m measurable_fst.fst measurable_snd.fst
    measurable_fst.snd.snd false A).mul
    (M.tips_m measurable_fst.fst measurable_snd.fst measurable_fst.snd.snd true B))

def doublePrice (P : Power) :=
  (Power.const 2 (by norm_num)).times (P.times Power.inc)

theorem doublePay (P : Power) (p : M.Path) :
    M.pay (doublePrice P) p=2*M.pay (P.times Power.inc) p := by
  rw [doublePrice,pay_times,pay_const]
  norm_num

theorem unsplit_cost (a : Bool) (H : Option (M.Vertex X n)) (A B : Bundle n)
    {C : ℝ} (hC : 0≤C)
    (h : ∀ q : M.Base X n,M.inside q.1→∀ t∈Icc (0:ℝ) M.T,
      spend a (fun k=>M.localValue H (q,t,k)) (ENNReal.ofReal (C*M.demand q.1 t))) :
    M.Block a A.ids B.ids M.slab (M.unsplit H A B) := by
  let P := Power.const C hC
  refine ⟨M.unsplit_m H A B,doublePrice P,?_⟩
  intro p hp x
  rw [M.doublePay]
  refine ⟨_,paid_visit (M.side false A p) (M.side true B p) (M.tariff_m P p)
    (M.tariff_cost P p) (M.side_small _ _ hp) (M.side_small _ _ hp),?_⟩
  intro z
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  unfold together tariff
  rw [show M.pay P p=ENNReal.ofReal C from M.pay_const p,←ENNReal.ofReal_mul hC]
  unfold unsplit
  exact spend_const (f:=fun k=>M.localValue H ((p,x,z),t,k))
    (h (p,x,z) hp t (Ioc_subset_Icc_self ht))
    (M.tips false A p t z*M.tips true B p t z) (M.tips_bound A B p t z)

theorem ordinary (H : Option (M.Vertex X n)) (A B : Bundle n) :
    M.Block false A.ids B.ids M.slab (M.unsplit H A B) :=
  M.unsplit_cost false H A B (M.price_pos H) (fun q hp _ ht=>M.local_visit H q hp ht)

theorem anchor (H : M.Vertex X n) (A B : Bundle n) :
    M.Block true A.ids B.ids M.slab (M.unsplit (some H) A B) := by
  obtain ⟨C,n,h⟩:=M.vertex_trace H
  exact M.unsplit_cost true _ A B n h

end Model

end UV.OpticalMoment
