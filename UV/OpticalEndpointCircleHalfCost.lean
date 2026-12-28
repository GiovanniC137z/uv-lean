import UV.OpticalEndpointCircleExpansion
import UV.OpticalEndpointCircleWeight

/-! Occupation costs and the external state factors split at the same geometric point as the charged transfer. -/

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
open CircleClock RadialCut ProbabilityTheory
attribute [local instance] RadialCut.lawProb radial_stationary

theorem good_geo : ∀ᵐ q ∂M.geometry,M.inside q.1 := by
  have h := M.good
  rw [←M.radial_marginal] at h
  exact ae_of_ae_map measurable_fst.aemeasurable h

theorem cut_inside (p : M.Path) (h : M.inside p) (r : Bool) : M.half.inside (M.cut r p) := by
  intro t ht
  rw [M.cut_val r p ht]
  exact h _ (M.toward r ht)

theorem B_halves (p : M.Path) :
    M.half.B (M.cut false p)+M.half.B (M.cut true p)=M.B p := by
  let V:=M.E.rate
  have a : M.half.B (M.cut false p)=∫ s in (0:ℝ)..M.half.T,V (p.val s) := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le M.half.ht.le]
    intro s hs
    change M.E.rate ((M.cut false p).val s)=V (p.val s)
    rw [M.cut_val false p hs,if_neg Bool.false_ne_true]
  have b : M.half.B (M.cut true p)=∫ s in (0:ℝ)..M.half.T,V (p.val (M.T-s)) := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le M.half.ht.le]
    intro s hs
    change M.E.rate ((M.cut true p).val s)=V (p.val (M.T-s))
    rw [M.cut_val true p hs,if_pos rfl]
  have c := M.E.rate_c p
  rw [a,b,intervalIntegral.integral_comp_sub_left (fun s=>V (p.val s)),sub_zero,
    show M.T-M.half.T=M.half.T by change M.T-M.T/2=M.T/2;ring]
  exact intervalIntegral.integral_add_adjacent_intervals
    ((c.mono (Icc_subset_Icc le_rfl M.middle.2)).intervalIntegrable_of_Icc M.middle.1)
    ((c.mono (Icc_subset_Icc M.middle.1 le_rfl)).intervalIntegrable_of_Icc M.middle.2)

theorem edge_left (q : M.History) :
    M.half.endAt 0 (M.segment false q)=M.endAt 0 q := by
  have h := left_mem_Icc.mpr M.half.ht.le
  rw [endAt,location,M.segment_angle _ _ h,M.segment_r _ _ h,if_neg Bool.false_ne_true]
  rfl

theorem edge_right (q : M.History) :
    M.half.endAt 0 (M.segment true q)=M.endAt M.T q := by
  have h := left_mem_Icc.mpr M.half.ht.le
  rw [endAt,location,M.segment_angle _ _ h,M.segment_r _ _ h,if_pos rfl,sub_zero]
  rfl

theorem hold_halves (p:M.Path) :
    M.half.hold (M.cut false p)*M.half.hold (M.cut true p)=M.hold p := by
  rw [hold,hold,hold,←exp_add,←M.timer_sum p]
  change exp (-(M.strength*M.timer p false) + -(M.strength*M.timer p true))=_
  congr 1;ring

def entrance (v : State) (q : M.History) :=
  if cal then conj (v (M.endAt 0 q)) else conj (v (M.endAt 0 q))*(M.hold q.1:ℂ)
theorem entrance_value (v : State) (q : M.History) :
    M.entrance v q=conj (v (M.endAt 0 q))*(M.hold q.1:ℂ) := by
  cases cal <;> simp [entrance,hold,strength]

theorem entrance_m (v : State) : Measurable (M.entrance v) := by
  rw [show M.entrance v=fun q=>conj (v (M.endAt 0 q))*(M.hold q.1:ℂ) from
    funext (M.entrance_value v)]
  exact (continuous_star.measurable.comp ((state_m v).comp (M.end_m _))).mul
    (Complex.measurable_ofReal.comp (M.hold_m.comp measurable_fst))

theorem both_ends (v : State) (q : M.History) :
    M.reflected (M.half.entrance v) q=M.entrance v q*v (M.endAt M.T q) := by
  rw [reflected,M.half.entrance_value,M.half.entrance_value,M.entrance_value,
    M.edge_left,M.edge_right,map_mul,starRingEnd_self_apply,Complex.conj_ofReal,
    ←M.hold_halves q.1,Complex.ofReal_mul]
  change conj (v (M.endAt 0 q))*(M.half.hold (M.cut false q.1):ℂ)*
    (v (M.endAt M.T q)*(M.half.hold (M.cut true q.1):ℂ))=_
  ring

def roof (v w : State) (c : ℝ) (q : M.History) :=
  ‖v (M.endAt 0 q)‖*‖w (M.endAt M.T q)‖*M.allowance c q.1
theorem roof_nn (v w : State) (c : ℝ) (q : M.History) : 0≤M.roof v w c q :=
  mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (M.allowance_pos ..).le

theorem under_roof (v w:State) (c:ℝ) (q:M.History) {y:ℂ} (h:‖y‖≤exp (c*M.B q.1)) :
    ‖M.entrance v q*w (M.endAt M.T q)*y‖≤M.roof v w c q := by
  rw [M.entrance_value,norm_mul,norm_mul,norm_mul,Complex.norm_conj,Complex.norm_real,
    Real.norm_of_nonneg (M.hold_pos _).le,roof,M.hold_factor]
  have a:=M.hold_pos q.1
  exact (mul_le_mul_of_nonneg_left h (by positivity :
    0≤‖v (M.endAt 0 q)‖*M.hold q.1*‖w (M.endAt M.T q)‖)).trans_eq (by ring)

theorem roof_bound (c : ℝ) :
    ∃ D : ℝ,0≤D ∧ ∀ v w : State, Integrable (M.roof v w c) M.geometry ∧
      (∫ q,M.roof v w c q ∂M.geometry)≤‖v‖*(D*‖w‖) := by
  obtain ⟨D,d,b⟩:=M.total_cost Power.unit c
  refine ⟨D,d,fun v w=>?_⟩
  have m : Measurable (M.roof v w c) :=
    (((state_m v).comp (M.end_m _)).norm.mul ((state_m w).comp (M.end_m _)).norm).mul
      ((M.allowance_m c).comp measurable_fst)
  have h (q : M.History) : ‖M.roof v w c q‖ₑ=M.mass v w q*M.toll Power.unit c q.1 := by
    rw [←ofReal_norm,Real.norm_of_nonneg (M.roof_nn ..),roof,mass,toll,M.pay_one,mul_one,
      ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (by positivity),ofReal_norm,ofReal_norm]
  have a : (∫⁻ q,‖M.roof v w c q‖ₑ ∂M.geometry)≤ENNReal.ofReal (‖v‖*(D*‖w‖)) :=
    (lintegral_congr h).le.trans (b v w)
  have i : Integrable (M.roof v w c) M.geometry := ⟨m.aestronglyMeasurable,a.trans_lt ENNReal.ofReal_lt_top⟩
  rw [←ofReal_integral_norm_eq_lintegral_enorm i, ENNReal.ofReal_le_ofReal_iff (by positivity)] at a
  simp only [Real.norm_of_nonneg (M.roof_nn _ _ _ _)] at a
  exact ⟨i,a⟩

end Model

end UV.OpticalMoment
