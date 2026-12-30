import UV.MagneticJet

/-! Compact-uniform hard-momentum limit of the connected response.
Both hard momenta enter the same characteristic before taking logs. -/
noncomputable section
open Real Set Filter Bornology
open scoped Topology
namespace UV.MagneticReturn

def ridgeValue (y : ℝ) := 4*deriv (deriv (fun x => log (ridge x))) y
def response (k l : ℝ) := deriv (deriv (connected k l)) 0

private theorem H_limit {α : Type*} {l : Filter α} {u v w : α → ℝ} {x y z : ℝ}
    (hu : Tendsto u l (𝓝 x)) (hv : Tendsto v l (𝓝 y)) (hw : Tendsto w l (𝓝 z))
    (hx : 0 < x) :
    Tendsto (fun i => H (u i) (v i) (w i)) l (𝓝 (H x y z)) :=
  ((hw.mul hu).sub (hv.mul hv)).div (hu.pow 2) (pow_ne_zero _ hx.ne')

theorem ridge_cont : Continuous ridgeValue := by
  obtain ⟨h0,h1,h2⟩ := χ_continuous
  apply continuous_iff_continuousAt.mpr
  intro y
  have hR : Continuous ridge := continuous_const.add (continuous_const.mul h0)
  have u := (H_limit (hR.tendsto y) ((h1.tendsto y).const_mul (ρ^2))
    ((h2.tendsto y).const_mul (ρ^2)) (ridge_pos y)).const_mul 4
  unfold ContinuousAt ridgeValue
  simp only [ridge_hessian]
  exact u

variable {α : Type*} {l : Filter α} {k r y : α → ℝ} {a : ℝ}

private theorem single_limit (hk : Tendsto k l (cobounded ℝ)) :
    Tendsto (fun i => H (Z (k i) 0) (single1 (k i) 0) (single2 (k i) 0)) l (𝓝 0) := by
  obtain ⟨h0,h1,h2⟩ := χ_decay
  have t := H_limit (((h0.comp hk).const_mul ρ).const_sub 1)
    ((h1.comp hk).const_mul ρ).neg ((h2.comp hk).const_mul ρ).neg (by simp)
  simpa only [Z,single1,single2,H,Function.comp_apply,add_zero,mul_zero,sub_zero,neg_zero,zero_mul,
    zero_div] using t

theorem limit_joint (hk : Tendsto k l (cobounded ℝ)) (hr : Tendsto r l (cobounded ℝ))
    (hy : Tendsto (fun i => k i+r i) l (𝓝 a)) :
    Tendsto (fun i => response (k i) (r i)) l (𝓝 (ridgeValue a)) := by
  obtain ⟨h0,h1,h2⟩ := χ_decay
  obtain ⟨c0,c1,c2⟩ := χ_continuous
  have e := (((((h0.comp hk).add (h0.comp hr)).const_mul ρ).const_sub 1).add
    (((c0.tendsto a).comp hy).const_mul (ρ^2)))
  have d := ((((h1.comp hk).add (h1.comp hr)).const_mul ρ).neg.add
    ((((c1.tendsto a).comp hy).mul_const 2).const_mul (ρ^2)))
  have u := ((((h2.comp hk).add (h2.comp hr)).const_mul ρ).neg.add
    ((((c2.tendsto a).comp hy).mul_const 4).const_mul (ρ^2)))
  simp only [add_zero,mul_zero,sub_zero,neg_zero,zero_add] at e d u
  have t := ((H_limit e d u (ridge_pos a)).sub (single_limit hk)).sub (single_limit hr)
  rw [sub_zero,sub_zero] at t
  simp only [response,connected_response,ridgeValue,ridge_hessian,joint,both1,both2,add_zero,
    mul_zero,Function.comp_apply] at t ⊢
  convert t using 2
  unfold H ridge
  ring

theorem limit_opposite (hk : Tendsto k l (cobounded ℝ)) (hy : Tendsto y l (𝓝 a)) :
    Tendsto (fun i => response (k i) (-(k i)+y i)) l (𝓝 (ridgeValue a)) := by
  apply limit_joint hk
  · rw [← tendsto_norm_atTop_iff_cobounded] at hk ⊢
    refine tendsto_atTop.mpr (fun b => ?_)
    filter_upwards [hk.eventually (eventually_ge_atTop (b+‖a‖+1)),
      hy.norm.eventually_lt_const (by linarith : ‖a‖ < ‖a‖+1)] with i hi hj
    rw [show -(k i)+y i = -(k i-y i) by ring,norm_neg]
    linarith [norm_sub_norm_le (k i) (y i)]
  simpa only [add_neg_cancel_left] using hy

theorem ridge_value_zero : ridgeValue 0 = -8/153 := by
  rw [ridgeValue,ridge_hessian]
  norm_num [H,ridge,ρ,χ_zero.1,χ_zero.2.1,χ_zero.2.2]

end UV.MagneticReturn
