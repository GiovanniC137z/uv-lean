import UV.ZeroChargeGrowth
import Mathlib.Analysis.Calculus.MeanValue

/-! Pointwise limits of one-variable vacuum functions with
uniform directional bounds also determine all finite probe jets.
This argument uses the next two real derivatives, without any
complex extension in the background parameter. -/

noncomputable section
open Filter Set UV.ChargeGrowth
open scoped ContDiff Topology
namespace UV.PhysicalShift

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def secant (f : ℝ → E) (x h : ℝ) := h⁻¹ • (f (x+h)-f x)

theorem secant_error (f : ℝ → E) (hf : Differentiable ℝ f)
    (hd : Differentiable ℝ (deriv f)) {C : ℝ} (hc : 0 ≤ C)
    (hb : ∀ x, ‖deriv (deriv f) x‖ ≤ C) (x : ℝ) {h : ℝ} (hh : 0 < h) :
    ‖secant f x h - deriv f x‖ ≤ C*h := by
  let g := fun t => f t - (t-x) • deriv f x
  have hg (t : ℝ) : HasDerivAt g (deriv f t - deriv f x) t := by
    simpa only [one_smul] using
      (hf t).hasDerivAt.sub (((hasDerivAt_id' t).sub_const x).smul_const (deriv f x))
  have hp (t : ℝ) (ht : t ∈ Icc x (x+h)) : ‖deriv g t‖ ≤ C*h := by
    rw [(hg t).deriv]
    refine ((convex_univ : Convex ℝ (Set.univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
      (fun u _ => hd u) (fun u _ => hb u) (mem_univ x) (mem_univ t)).trans ?_
    rw [Real.norm_of_nonneg (sub_nonneg.mpr ht.1)]
    exact mul_le_mul_of_nonneg_left (by linarith [ht.2]) hc
  have hw := (convex_Icc x (x+h)).norm_image_sub_le_of_norm_deriv_le
    (fun t _ => (hg t).differentiableAt) hp (left_mem_Icc.mpr (by linarith))
    (right_mem_Icc.mpr (by linarith))
  have hrel : secant f x h - deriv f x = h⁻¹ • (g (x+h) - g x) := by
    simp only [secant,g,add_sub_cancel_left,sub_self,zero_smul,sub_zero,
      smul_sub,inv_smul_smul₀ hh.ne']
    abel
  rw [hrel,norm_smul,Real.norm_of_nonneg (inv_pos.mpr hh).le]
  rw [add_sub_cancel_left,Real.norm_of_nonneg hh.le] at hw
  exact (mul_le_mul_of_nonneg_left hw (inv_pos.mpr hh).le).trans_eq (by field_simp)

variable {J : Type} {l : Filter J} (f : J → ℝ → E) (g : ℝ → E)

theorem stable_deriv {C : ℝ} (hc : 0 ≤ C)
    (ef : ∀ j x h, 0 < h → ‖secant (f j) x h - deriv (f j) x‖ ≤ C*h)
    (eg : ∀ x h, 0 < h → ‖secant g x h - deriv g x‖ ≤ C*h)
    (ht : ∀ x, Tendsto (fun j => f j x) l (𝓝 (g x))) (x : ℝ) :
    Tendsto (fun j => deriv (f j) x) l (𝓝 (deriv g x)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let h := ε/(4*(C+1))
  have hh : 0 < h := by unfold h; positivity
  have hu : C*h < ε/4 := by
    unfold h
    rw [←mul_div_assoc]
    field_simp
    linarith
  have he : Tendsto (fun j => secant (f j) x h) l (𝓝 (secant g x h)) :=
    ((ht (x+h)).sub (ht x)).const_smul _
  filter_upwards [Metric.tendsto_nhds.mp he (ε/2) (by positivity)] with j hj
  have a := dist_triangle (deriv (f j) x) (secant (f j) x h) (deriv g x)
  have b := dist_triangle (secant (f j) x h) (secant g x h) (deriv g x)
  rw [dist_comm (deriv (f j) x) (secant (f j) x h),dist_eq_norm (secant (f j) x h)
    (deriv (f j) x)] at a
  rw [dist_eq_norm (secant g x h) (deriv g x)] at b
  linarith only [hu,hj,a,b,ef j x h hh,eg x h hh]

end UV.PhysicalShift