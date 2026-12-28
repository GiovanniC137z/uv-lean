import UV.OpticalEndpointInfiniteVertex

/-! A split places a single powered time cost on either side of the Fourier trace. Measurable order constraints are allowed. -/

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

structure Half (Y : Type) [MeasurableSpace Y] where
  hop : Option (K.Vertex)
  ends : List (Fin n)
  edge : K.cost.Mask (fun q : K.Point Y × ℝ=>q.1.1.1)

namespace Half
variable {K} (H : K.Half Y)

def power : Power :=
  (Power.const (K.localPrice H.hop^2) (sq_nonneg _)).times (H.edge.order.raise 2)

def value (e : Bool) (q : K.Point Y) (t : ℝ) :=
  K.localValue H.hop (q.1,K.M.clip t,q.2.2)*H.edge.value (q,K.M.clip t)*
    K.tips e H.ends q.1.1 q.1.2.1 (K.M.clip t) q.1.2.2

theorem measurable (e : Bool) : Measurable (Function.uncurry (H.value e)) := by
  have t : Measurable (fun z : K.Point Y × ℝ=>K.M.clip z.2) :=
    K.M.clip_m.comp measurable_snd
  exact (((K.local_m H.hop).comp (measurable_fst.fst.prodMk
    (t.prodMk measurable_fst.snd.snd))).mul
      (H.edge.m.comp (measurable_fst.prodMk t))).mul
    (K.tips_m measurable_fst.fst.fst measurable_fst.fst.snd.fst t measurable_fst.fst.snd.snd e H.ends)

theorem squared (e : Bool) (q : K.Point Y) (h : K.M.inside q.1.1) (t : ℝ) :
    ‖H.value e q t‖ₑ^2 ≤ K.cost.tariff H.power q.1.1 (K.M.clip t)*
      (K.side e H.ends q.1.1 q.1.2.1).pay (K.M.clip t) q.1.2.2 := by
  rw [value,enorm_mul,mul_pow,K.tips_sq,enorm_mul,mul_pow]
  apply mul_le_mul' _ le_rfl
  have c : ‖H.edge.value (q,K.M.clip t)‖ₑ≤K.cost.pay H.edge.order q.1.1 :=
    H.edge.local_bound _ h
  refine (mul_le_mul' (K.local_square _ q.1 h (K.M.clip_in _) q.2.2)
    (pow_le_pow_left' c 2)).trans_eq ?_
  rw [tariff,power,pay_times,pay_const,pay_raise,ENNReal.ofReal_mul (sq_nonneg _)]
  ac_rfl

theorem bounded (e : Bool) (q : K.Point Y) (h : K.M.inside q.1.1) :
    proper (H.value e q) := by
  refine ⟨(H.measurable e).comp (measurable_prodMk_left (x:=q)),?_⟩
  let f (u : ℝ) := K.cost.price H.power q.1.1*K.cost.demand q.1.1 u*
    ‖K.tips e H.ends q.1.1 q.1.2.1 u q.1.2.2‖^2
  have c : ContinuousOn f (Icc 0 K.M.T) :=
    (continuousOn_const.mul (K.cost.E.rate_c q.1.1)).mul
      (((K.tips_c e H.ends q.1.1 q.1.2.1 q.1.2.2).norm.pow 2).continuousOn)
  obtain ⟨B,b⟩:=isCompact_Icc.exists_bound_of_continuousOn c
  refine ⟨sqrt B,fun t=>?_⟩
  apply le_sqrt_of_sq_le
  refine le_trans (b:=f (K.M.clip t)) ?_ ((le_abs_self _).trans (b _ (K.M.clip_in t)))
  have d:=K.cost.E.rate_nn (q.1.1.val (K.M.clip t))
  refine (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (mul_nonneg (K.cost.price_nn _ _) d)
    (sq_nonneg _))).mp ?_
  rw [ENNReal.ofReal_pow (norm_nonneg _),ofReal_norm_eq_enorm]
  rw [ENNReal.ofReal_mul (mul_nonneg (K.cost.price_nn _ _) d),
    ENNReal.ofReal_mul (K.cost.price_nn _ _),ENNReal.ofReal_pow (norm_nonneg _),
    ofReal_norm_eq_enorm,K.tips_sq]
  exact H.squared e q h t

theorem allocated (e : Bool) (q : K.Point Y) (h : K.M.inside q.1.1) {P : Power}
    (c : K.cost.pay H.power q.1.1≤K.cost.pay P q.1.1) :
    ∀ᵐ t ∂K.M.slab, ‖H.value e q t‖ₑ^2 ≤ K.cost.tariff P q.1.1 t*(K.side e H.ends q.1.1 q.1.2.1).pay t q.1.2.2 := by
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  refine (H.squared e q h t).trans ?_
  rw [K.M.clip_self (Ioc_subset_Icc_self ht)]
  exact mul_le_mul' (mul_le_mul' c le_rfl) le_rfl

end Half

end Fiber

end ContinuousLoop

end UV.OpticalMoment
