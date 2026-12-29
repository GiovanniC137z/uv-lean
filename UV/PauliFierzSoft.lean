import UV.PauliFierzDensity

/-! Coulomb cost and infrared-weighted one-photon estimates uniformly over the width. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.PauliFierz

set_option maxHeartbeats 1300000

open UV.SectorPlane
variable (d:Frame) {r s:ℝ} (a:0<r) (h:0≤s)

theorem vacuumCost_nn (r s:ℝ) : 0≤vacuumCost r s :=
  mul_nonneg δ_pos.le (integral_nonneg fun _=>div_nonneg (sq_nonneg _) (sq_nonneg _))

theorem filterF_sq (r:ℝ) {s:ℝ} (h:0≤s) (t:ℝ) :
    filterF r s t^2 ≤ exp (-(2*r)*t) := by
  refine (pow_le_pow_left₀ (filterF_pos ..).le (filterF_le r h _) 2).trans_eq ?_
  rw [sq,←exp_add];congr 1;ring

include a h

theorem vacuumCost_le : vacuumCost r s ≤ δ*(2*π/r) := by
  have t:=photon_soft a
  rw [photon_radial (fun x=>exp (-(2*r)*x)/x)] at t
  have q:=(mul_left_cancel₀ (show (2:ℝ)*δ≠0 from (mul_pos (by norm_num) δ_pos).ne') t)
  simp_rw [div_div,←sq] at q
  have m:Integrable (fun k:Spatial=>exp (-(2*r)*‖k‖)/‖k‖^2) volume:=by
    by_contra n
    rw [integral_undef n] at q
    exact (by positivity:0<2*π/r).ne q
  have b (k:Spatial):filterF r s ‖k‖^2/‖k‖^2≤exp (-(2*r)*‖k‖)/‖k‖^2:=
    div_le_div_of_nonneg_right (filterF_sq r h _) (sq_nonneg _)
  refine mul_le_mul_of_nonneg_left ?_ δ_pos.le
  rw [←q]
  exact integral_mono (m.mono' (by apply Measurable.aestronglyMeasurable; unfold filterF;fun_prop)
    (.of_forall fun k=>by rw [Real.norm_of_nonneg (by positivity)];exact b k)) m b

theorem vector_soft (i:Fin 3):
    Integrable (fun k=>vector d r s i k ^2/freq k) photon := by
  refine (photon_soft_int a).mono'
    (((vector_m ..).pow_const (2:ℕ)).div freq_m).aestronglyMeasurable (.of_forall fun k=>?_ )
  rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) (freq_nn k))]
  refine div_le_div_of_nonneg_right ?_ (freq_nn _)
  rw [←sq_abs]
  refine (pow_le_pow_left₀ (abs_nonneg _) (vector_le d r h i _) 2).trans_eq ?_
  rw [sq,←exp_add];congr 1;ring

end UV.PauliFierz
