import UV.TorBubbleSpin

/-! Absolute lattice summability including all transverse spin entries. -/
noncomputable section
open Real MeasureTheory
namespace UV.SoftMass.Torus
open EuclideanLattice

def tensor (L m e : ℝ) (Q : DiracMomentum) (k : Index 4) (i j : Fin 4) :=
  let y := gridPoint 1 k
  (-e^2)/(2*π)^4 * exp (-2*L*(‖y‖+‖y+Q‖)) * spin m i j y (y+Q)

theorem diagonal (L m e : ℝ) (Q : DiracMomentum) (k : Index 4) (i : Fin 4) :
    tensor L m e Q k i i = term L m e i Q (gridPoint 1 k) := by simp [tensor,spin,term]

theorem spin_resolved {m : ℝ} (hm : 0<m) (i j : Fin 4) (k l : DiracMomentum) :
    |spin m i j k l| ≤ 8*((‖k‖^2+m^2)⁻¹+(‖l‖^2+m^2)⁻¹) := by
  unfold spin
  split
  · exact pair_bound hm _ _ _
  have h (a b : Fin 4) : |k a*l b| ≤ ‖k‖*‖l‖ := by
    rw [abs_mul]
    exact mul_le_mul (by simpa using PiLp.norm_apply_le k a) (by simpa using PiLp.norm_apply_le l b)
      (abs_nonneg _) (norm_nonneg _)
  rw [cross,abs_div,abs_of_pos (by positivity : 0<(‖k‖^2+m^2)*(‖l‖^2+m^2)),abs_mul,
    abs_neg,abs_of_pos (by norm_num : (0:ℝ)<4),div_le_iff₀ (by positivity)]
  calc
    _ ≤ 4*(‖k‖*‖l‖+‖k‖*‖l‖) := mul_le_mul_of_nonneg_left
      ((abs_add_le _ _).trans (add_le_add (h _ _) (h _ _))) (by norm_num)
    _ ≤ 8*((‖k‖^2+m^2)+(‖l‖^2+m^2)) := by
      nlinarith only [sq_nonneg (‖k‖-‖l‖),sq_nonneg m,sq_nonneg ‖k‖,sq_nonneg ‖l‖]
    _ = _ := by field_simp;ring

theorem spin_bound {m : ℝ} (hm : 0<m) (i j : Fin 4) (k l : DiracMomentum) :
    |spin m i j k l| ≤ 8*((m^2)⁻¹+(m^2)⁻¹) := by
  apply (spin_resolved hm i j k l).trans
  gcongr <;> exact le_add_of_nonneg_left (sq_nonneg _)

theorem tensor_summable {m L : ℝ} (hm : 0<m) (hL : 0<L) (e : ℝ)
    (Q : DiracMomentum) (i j : Fin 4) :
    Summable (fun k => tensor L m e Q k i j) := by
  let f := fun y : DiracMomentum =>
    -e^2/(2*π)^4*exp (-2*L*(‖y‖+‖y+Q‖))*spin m i j y (y+Q)
  have hf : Measurable f := by
    unfold f spin
    by_cases h : i=j
    · simp only [if_pos h,pair]
      fun_prop
    simp only [if_neg h,cross]
    fun_prop
  have h : Integrable (fun x => f (cellPoint 1 x)) := by
    refine (mesh_integrable hL 1 m e).mono' (hf.comp (cell_point_measurable _)).aestronglyMeasurable ?_
    filter_upwards with x
    let y := cellPoint 1 x
    have h5 : ‖x‖ ≤ ‖y‖ + 5 := by
      have h := cell_point_distance zero_lt_one x
      norm_num at h
      linarith only [h,norm_le_norm_sub_add x y]
    have hexp : exp (-2*L*(‖y‖+‖y+Q‖)) ≤ exp (10*L*1)*exp (-(2*L)*‖x‖) := by
      rw [←exp_add,exp_le_exp]
      have h : ‖x‖ ≤ ‖y‖+‖y+Q‖+5 := by linarith only [h5,norm_nonneg (y+Q)]
      linarith only [mul_le_mul_of_nonneg_left h hL.le]
    dsimp only [f]
    rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_div,abs_neg,abs_of_nonneg (sq_nonneg _),
      abs_of_pos (by positivity : 0<(2*π)^4),abs_of_pos (exp_pos _)]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left hexp (by positivity)) (spin_bound hm i j y (y+Q))
      (abs_nonneg _) (by positivity)).trans_eq (by unfold meshCover;ring)
  simpa only [one_pow,one_mul] using (grid_integral zero_lt_one f h).summable

end UV.SoftMass.Torus
