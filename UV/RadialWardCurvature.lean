import UV.RadialWardContact

/-! The symmetric energy increment has a second-order cancellation.
Rationalization gives a joint limit in radius and direction without
exchanging an angular integral with a Taylor series. -/
noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology Matrix.Norms.Elementwise RealInnerProductSpace
namespace UV.SectorPlane.RadialWard


theorem second_difference (M : ℝ) (P k : DiracMomentum) :
    2*energy M k * (delta M (-P) k + delta M P k) =
      2*‖P‖^2 - delta M (-P) k ^ 2 - delta M P k ^ 2 := by
  have h := energy_sq M (k+P)
  have h' := energy_sq M (k+ -P)
  rw [norm_add_sq_real] at h
  rw [norm_add_sq_real,norm_neg,inner_neg_right] at h'
  unfold delta
  linarith only [h,h',energy_sq M k]

theorem curvature_limit (M : ℝ) {P : DiracMomentum} (hp : P ≠ 0)
    (n : UnitVector DiracMomentum) :
    Tendsto (fun q => q.1 * (delta M (-P) (base q) + delta M P (base q))) (rays n)
      (𝓝 (‖P‖^2-⟪n.val,P⟫^2)) := by
  have h₀ := radial_asymptotics 0 M n
  simp only [add_zero] at h₀
  have h₁ := directional_difference (-P) M n (neg_ne_zero.mpr hp)
  have h₂ := directional_difference P M n hp
  rw [inner_neg_right] at h₁
  have h := (((tendsto_const_nhds (x := 2*‖P‖^2)).sub (h₁.pow 2)).sub (h₂.pow 2)).div
    (h₀.const_mul 2) (by norm_num)
  rw [show (2*‖P‖^2 - (-⟪n.val,P⟫)^2 - ⟪n.val,P⟫^2)/(2*1) = ‖P‖^2 - ⟪n.val,P⟫^2 by ring] at h
  refine h.congr' ?_
  filter_upwards [h₀.eventually (Ioi_mem_nhds zero_lt_one)] with q hq
  change (2*‖P‖^2 - delta M (-P) (base q)^2 - delta M P (base q)^2) /
    (2*(energy M (base q)/q.1)) = _
  have hb : 0 < energy M (base q)/q.1 := hq
  rw [←second_difference,div_eq_iff (by positivity)]
  have hr : q.1 ≠ 0 := by intro ht; simp [ht] at hb
  field_simp

theorem drift_limit (m : ℝ) (P Q : DiracMomentum) (n : UnitVector DiracMomentum) :
    Tendsto (fun q => q.1 * drift m P (base q+Q)) (rays n) (𝓝 ⟪n.val,P⟫) := by
  have hv : Tendsto (fun q : Ray => q.2) (rays n) (𝓝 n.val) := tendsto_snd
  have hi : Tendsto (fun q : Ray => q.1⁻¹) (rays n) (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_fst
  have ht := hv.inner (𝕜 := ℝ) (tendsto_const_nhds (x := P))
  have h := (ht.add (hi.const_mul ⟪Q,P⟫)).div ((radial_asymptotics Q m n).pow 2) (by norm_num)
  simp only [mul_zero,add_zero,one_pow,div_one] at h
  refine h.congr' ?_
  filter_upwards [tendsto_fst.eventually (eventually_gt_atTop (0:ℝ))] with q hq
  change (⟪q.2,P⟫+⟪Q,P⟫*q.1⁻¹)/(energy m (base q + Q)/q.1)^2 = _
  rw [drift,inner_add_left,base,real_inner_smul_left,div_pow,div_div_eq_mul_div]
  rw [←mul_div_assoc]
  congr 1
  field_simp

end UV.SectorPlane.RadialWard
