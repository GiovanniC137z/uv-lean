import UV.OpticalEndpointInfiniteVertex

/-! Both orientations may land on the same ordinary visit. Their frequency factors stay distinct until the paired integral. -/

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

def unsplit (H : Option (K.Vertex)) (A B : List (Fin n)) (q : K.Point ℝ) :=
  K.localValue H q*(K.tips false A q.1.1 q.1.2.1 q.2.1 q.1.2.2*K.tips true B q.1.1 q.1.2.1 q.2.1 q.1.2.2)

theorem unsplit_m (H : Option (K.Vertex)) (A B : List (Fin n)) :
    Measurable (K.unsplit H A B) :=
  (K.local_m H).mul ((K.tips_m measurable_fst.fst measurable_fst.snd.fst measurable_snd.fst
    measurable_fst.snd.snd false A).mul
    (K.tips_m measurable_fst.fst measurable_fst.snd.fst measurable_snd.fst measurable_fst.snd.snd true B))

theorem unsplit_cost (a : Bool) (H : Option (K.Vertex)) (A B : List (Fin n))
    {C : ℝ} (hC : 0≤C)
    (h : ∀ q : K.Base,K.M.inside q.1→∀ t∈Icc (0:ℝ) K.M.T,
      spend a (fun k=>K.localValue H (q,t,k)) (ENNReal.ofReal (C*K.cost.demand q.1 t))) :
    K.Block a A B K.M.slab (K.unsplit H A B) := by
  let P := Power.const C hC
  refine ⟨K.unsplit_m H A B,doublePrice P,?_⟩
  intro p hp x
  rw [K.cost.doublePay]
  refine ⟨_,paid_visit (K.side false A p x) (K.side true B p x) (K.cost.tariff_m P p)
    (K.cost.tariff_cost P p) (K.side_small _ _ hp x) (K.side_small _ _ hp x),?_⟩
  intro z
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  unfold together tariff
  rw [show K.cost.pay P p=ENNReal.ofReal C from K.cost.pay_const p,←ENNReal.ofReal_mul hC]
  unfold unsplit
  exact spend_const (f:=fun k=>K.localValue H ((p,x,z),t,k))
    ((K.local_m H).comp (measurable_const.prodMk (measurable_const.prodMk measurable_id)))
    (h (p,x,z) hp t (Ioc_subset_Icc_self ht))
    (K.tips false A p x t z*K.tips true B p x t z) (K.tips_bound A B p x t z)

theorem ordinary (H : Option (K.Vertex)) (A B : List (Fin n)) :
    K.Block false A B K.M.slab (K.unsplit H A B) :=
  K.unsplit_cost false H A B (K.price_pos H) (fun q hp _ ht=>K.local_visit H q hp ht)

theorem anchor (H : K.Vertex) (A B : List (Fin n)) :
    K.Block true A B K.M.slab (K.unsplit (some H) A B) := by
  obtain ⟨C,c,h⟩:=K.vertex_trace H
  exact K.unsplit_cost true _ A B c h

end Fiber

end ContinuousLoop

end UV.OpticalMoment
