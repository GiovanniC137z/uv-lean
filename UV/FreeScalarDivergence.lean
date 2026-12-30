import UV.FreeScalarMass

/-! The radial UV tail of the ordinary vacuum source remains divergent
after differentiating in the physical mass squared. -/
noncomputable section
open Real MeasureTheory Set Filter
namespace UV.FreeScalarMass

theorem positive {s a : ℝ} (hs : 0<s) (ha : 0<a) (M r : ℝ) :
    0 < 1/(r^2+s) ∧ 0 < a/(2*√(r^2+s+M^2)) ∧ 0 < slope a M s r := by
  unfold slope weight
  exact ⟨by positivity,by positivity,by positivity⟩

theorem divergent {s a : ℝ} (hs : 0<s) (ha : 0<a) (M : ℝ) :
    ¬Integrable (fun k : Space => slope a M s ‖k‖) := by
  intro h
  have hr := (integrable_fun_norm_addHaar (E:=Space) volume (f:=slope a M s)).mp h
  simp only [Space,finrank_euclideanSpace_fin,Nat.reduceSub,smul_eq_mul] at hr
  have hw : 0<weight := by unfold weight; positivity
  have ht : 0<s+1 := by linarith
  suffices hc : IntegrableOn (fun r : ℝ => r^(0:ℝ)) (Ioi (s+1)) by
    have := (integrableOn_Ioi_rpow_iff ht).mp hc
    linarith
  refine ((hr.mono_set (Ioi_subset_Ioi ht.le)).const_mul (2/weight)).mono'
    (by simp only [Real.rpow_zero];exact aestronglyMeasurable_const) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr'
  have ht' : s+1<r := hr'
  have hp : 0<r := by linarith
  rw [Real.rpow_zero,norm_one]
  have hle : 1 ≤ 2*r^3 * (1/(r^2+s)) := by
    rw [← mul_div_assoc,mul_one,le_div_iff₀ (by positivity)]
    nlinarith [mul_nonneg (sq_nonneg r) (show 0≤r-1 by linarith)]
  refine hle.trans ((mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right (positive hs ha M r).2.1.le) (by positivity : 0≤2*r^3)).trans_eq ?_)
  unfold slope
  field_simp

end UV.FreeScalarMass
