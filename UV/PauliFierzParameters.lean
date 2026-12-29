import UV.PauliFierzCharge

/-! Continuity in both positive boundary parameters is proved before allowing arbitrary measurable width laws. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.PauliFierz

set_option maxHeartbeats 1300000

open UV.SectorPlane
namespace Charge
variable (B:Charge) (x:Slot) (e:ℝ)

theorem filter_cont (t:ℝ):Continuous (fun y:Slot=>filterF y.1 y.2 t):=by
  unfold filterF;fun_prop

theorem g_cont (i:Fin 3) (k:Mode):Continuous (fun y:Slot=>B.g y i k):=
  (filter_cont (freq k)).mul continuous_const

theorem g_bd (i:Fin 3) (k:Mode):|B.g x i k|≤1:=by
  apply (vector_le B.d x.1 x.2.property.le i k).trans
  exact exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr x.1.property.le) (freq_nn k))

theorem g_exp (i:Fin 3) {b:ℝ} (l:b≤x.1) (k:Mode):
    |B.g x i k|≤1*exp (-b*freq k):=by
  rw [one_mul]
  exact (vector_le B.d x.1 x.2.property.le i k).trans (exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (neg_le_neg l) (freq_nn k)))

theorem nearby : ∀ᶠ y:Slot in 𝓝 x, (x.1:ℝ)/2 ≤ y.1:=by
  have c:Continuous (fun y:Slot=>(y.1:ℝ)):=by fun_prop
  exact (c.continuousAt.eventually (lt_mem_nhds (half_lt_self x.1.property))).mono fun _ h=>h.le

theorem cost_cont : Continuous (fun y:Slot=>vacuumCost y.1 y.2):=by
  apply continuous_iff_continuousAt.mpr
  intro u
  let a:ℝ:=(u.1:ℝ)/2
  have ha:0<a:=half_pos u.1.property
  let f:=fun (y:Slot) (k:Spatial)=>filterF y.1 y.2 ‖k‖^2/‖k‖^2
  let g:=fun k:Spatial=>exp (-(2*a)*‖k‖)/‖k‖^2
  have i:Integrable g:=by
    by_contra n
    have l:=photon_soft ha
    rw [photon_radial (fun t=>exp (-(2*a)*t)/t)] at l
    simp_rw [div_div,←sq] at l
    rw [integral_undef n,mul_zero] at l
    have:=δ_pos
    exact (by positivity:0<2*δ*(2*π/a)).ne l
  apply Tendsto.const_mul
  refine tendsto_integral_filter_of_dominated_convergence (F:=f) g
    (.of_forall fun y=>(show Measurable (f y) from by unfold f filterF;fun_prop).aestronglyMeasurable)
    ?_ i (.of_forall fun k=>(((filter_cont ‖k‖).pow 2).div_const (‖k‖^2)).continuousAt)
  filter_upwards [nearby u] with y h
  exact .of_forall fun k=>by
    rw [Real.norm_of_nonneg (show 0≤f y k from by unfold f;positivity)]
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    apply (filterF_sq y.1 y.2.property.le _).trans
    apply exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_right (neg_le_neg (mul_le_mul_of_nonneg_left h zero_le_two))
      (norm_nonneg _)

end Charge

end UV.PauliFierz
