import UV.OpticalEndpointUnsplit
import UV.OpticalEndpointChannels

/-! A split charged loop has two independently transformed time ends. The endpoint charges are attached before either transformation. Only one of these halves needs the split vertex. -/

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

variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] {n : ℕ}

structure Half (X Y : Type) [MeasurableSpace X] [MeasurableSpace Y] (n : ℕ) where
  hop : Option (M.Vertex X n)
  ends : Bundle n
  edge : M.Mask (fun q : M.Point X Y n × ℝ=>q.1.1.1)

namespace Half
variable {M} (H : M.Half X Y n)

def power : Power :=
  (Power.const (M.localPrice H.hop^2) (sq_nonneg _)).times (H.edge.order.raise 2)

def value (e : Bool) (q : M.Point X Y n) (t : ℝ) :=
  M.localValue H.hop (q.1,M.clip t,q.2.2)*H.edge.value (q,M.clip t)*
    M.tips e H.ends q.1.1 (M.clip t) q.1.2.2

theorem measurable (e : Bool) : Measurable (Function.uncurry (H.value e)) := by
  have t : Measurable (fun z : M.Point X Y n × ℝ=>M.clip z.2) :=
    M.clip_m.comp measurable_snd
  exact (((M.local_m H.hop).comp (measurable_fst.fst.prodMk
    (t.prodMk measurable_fst.snd.snd))).mul
      (H.edge.m.comp (measurable_fst.prodMk t))).mul
    (M.tips_m measurable_fst.fst.fst t measurable_fst.fst.snd.snd e H.ends)

theorem squared (e : Bool) (q : M.Point X Y n) (h : M.inside q.1.1) (t : ℝ) :
    ‖H.value e q t‖ₑ^2 ≤ M.tariff H.power q.1.1 (M.clip t)*
      (M.side e H.ends q.1.1).pay (M.clip t) q.1.2.2 := by
  rw [value,enorm_mul,mul_pow,M.tips_sq,enorm_mul,mul_pow]
  apply mul_le_mul' _ le_rfl
  have c : ‖H.edge.value (q,M.clip t)‖ₑ≤M.pay H.edge.order q.1.1 :=
    H.edge.local_bound _ h
  refine (mul_le_mul' (M.local_square _ q.1 h (M.clip_in _) q.2.2)
    (pow_le_pow_left' c 2)).trans_eq ?_
  rw [tariff,power,pay_times,pay_const,pay_raise,ENNReal.ofReal_mul (sq_nonneg _)]
  ac_rfl

theorem bounded (e : Bool) (q : M.Point X Y n) (h : M.inside q.1.1) :
    proper (H.value e q) := by
  refine ⟨(H.measurable e).comp (measurable_prodMk_left (x:=q)),?_⟩
  let f (u : ℝ) := M.price H.power q.1.1*M.demand q.1.1 u*
    ‖M.tips e H.ends q.1.1 u q.1.2.2‖^2
  have c : ContinuousOn f (Icc 0 M.T) :=
    (continuousOn_const.mul (M.E.rate_c q.1.1)).mul
      (((M.tips_c e H.ends q.1.1 q.1.2.2).norm.pow 2).continuousOn)
  obtain ⟨B,b⟩:=isCompact_Icc.exists_bound_of_continuousOn c
  refine ⟨sqrt B,fun t=>?_⟩
  apply le_sqrt_of_sq_le
  refine le_trans (b:=f (M.clip t)) ?_ ((le_abs_self _).trans (b _ (M.clip_in t)))
  have d:=M.E.rate_nn (q.1.1.val (M.clip t))
  refine (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (mul_nonneg (M.price_nn _ _) d)
    (sq_nonneg _))).mp ?_
  rw [ENNReal.ofReal_pow (norm_nonneg _),ofReal_norm_eq_enorm]
  rw [ENNReal.ofReal_mul (mul_nonneg (M.price_nn _ _) d),
    ENNReal.ofReal_mul (M.price_nn _ _),ENNReal.ofReal_pow (norm_nonneg _),
    ofReal_norm_eq_enorm,M.tips_sq]
  exact H.squared e q h t

theorem allocated (e : Bool) (q : M.Point X Y n) (h : M.inside q.1.1) {P : Power}
    (c : M.pay H.power q.1.1≤M.pay P q.1.1) :
    ∀ᵐ t ∂M.slab, ‖H.value e q t‖ₑ^2 ≤ M.tariff P q.1.1 t*(M.side e H.ends q.1.1).pay t q.1.2.2 := by
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  refine (H.squared e q h t).trans ?_
  rw [M.clip_self (Ioc_subset_Icc_self ht)]
  exact mul_le_mul' (mul_le_mul' c le_rfl) le_rfl

end Half

end Model

end UV.OpticalMoment
