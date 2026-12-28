import UV.OpticalEndpointOutgoing

/-! The time-inverted and forward columns keep one incoming normalization. Their Wronskian pays for the product of the two fluxes at any ordered pair of times. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open Real

set_option maxHeartbeats 1600000

namespace Flow

variable {m T t s : ℝ} {V : ℝ→ℂ}

theorem cone_product {x y a b : ℂ} (h : ‖x‖≤‖y‖) (k : ‖a‖≤‖b‖) :
    (‖y‖^2-‖x‖^2)*(‖b‖^2-‖a‖^2) ≤ ‖x*a+y*b‖^2 := by
  have n:=sub_nonneg.mpr (mul_le_mul h k (norm_nonneg _) (norm_nonneg _))
  have p : ‖y‖*‖b‖-‖x‖*‖a‖ ≤ ‖x*a+y*b‖ := by
    have u:=norm_sub_norm_le (y*b) (-(x*a))
    rw [norm_neg,sub_neg_eq_add,norm_mul,norm_mul,add_comm] at u
    exact u
  refine le_trans ?_ (pow_le_pow_left₀ n p 2)
  nlinarith only [sq_nonneg (‖x‖*‖b‖-‖y‖*‖a‖)]

theorem separate_flux (hm : 0<m) (v : Continuous V) (hs : 0≤s) (hst : s≤t) (ht : t≤T) :
    flux m V s*flux m (turn T V) (T-t)≤‖y m V T‖^2 := by
  have w:=turn_ct T v
  have e:=flux_mono hm v hst
  have u:=zero_lt_one.trans_le (flux_one hm w (sub_nonneg.mpr ht))
  have h:=separation hm v (hs.trans hst)
  have k:=separation hm w (sub_nonneg.mpr ht)
  rw [←constant_w m T v t]
  exact (mul_le_mul_of_nonneg_right e u.le).trans (cone_product h.le k.le)

theorem incoming_cap (hm : 0<m) (v : Continuous V) (hs : 0≤s) (ht : s≤T) :
    ‖y m V s‖^2≤expense m V T*flux m V s :=
  (y_budget hm v hs).trans (mul_le_mul_of_nonneg_right
    (add_le_add le_rfl (div_le_div_of_nonneg_right (accum_mono v ht) (by positivity)))
    (zero_le_one.trans (flux_one hm v hs)))

theorem outgoing_cap (hm : 0<m) (v : Continuous V) (hs : 0≤s) (ht : s≤T) :
    ‖b m T V s‖^2≤expense m V T*flux m (turn T V) (T-s) := by
  have h := incoming_cap hm (turn_ct T v) (sub_nonneg.mpr ht) (sub_le_self T hs)
  rw [expense,cost_turn] at h
  exact h

theorem entry_limit (hm : 0<m) (v : Continuous V) (hs : 0≤s) (hst : s≤t) (ht : t≤T) :
    ‖y m V s‖ * ‖b m T V t‖ / ‖y m V T‖ ≤ expense m V T := by
  have hT := (hs.trans hst).trans ht
  have p := expense_pos hm V hT
  have h := incoming_cap hm v hs (hst.trans ht)
  have k := outgoing_cap hm v (hs.trans hst) ht
  rw [div_le_iff₀ (norm_pos_iff.mpr (W_ne hm v hT))]
  have a : (‖y m V s‖ * ‖b m T V t‖)^2 ≤ (expense m V T * ‖y m V T‖)^2 := by
    rw [mul_pow,mul_pow]
    refine (mul_le_mul h k (sq_nonneg _) ((sq_nonneg _).trans h)).trans ?_
    rw [mul_mul_mul_comm,←sq]
    exact mul_le_mul_of_nonneg_left (separate_flux hm v hs hst ht) (sq_nonneg _)
  exact le_of_sq_le_sq a (by positivity)

end Flow

end UV.OpticalMoment
