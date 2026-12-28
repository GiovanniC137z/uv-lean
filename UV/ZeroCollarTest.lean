import UV.ZeroCollarBessel

/-! A mode at positive angular mass can test every smaller potential and either endpoint in an interior convex combination. This is used only in the direction where the energy is finite. -/

noncomputable section
open Real Set Filter MeasureTheory UV.CollarEigenmode
open UV.ContinueCollarHSIdentity (radialMeasure radial_measure_eq_open)
open scoped NNReal Topology InnerProductSpace
namespace UV.QuarticTrace

set_option maxHeartbeats 1200000

variable {x y E : ℝ} {f : RealRadialL2} (U : Solution x E f)

theorem quad_nn {x : ℝ} (hx : 0≤x) (u g : ℝ → ℝ) (r : ℝ) : 0≤quad x u g r :=
  add_nonneg (sq_nonneg _) (mul_nonneg (wall_nn hx _) (sq_nonneg _))

theorem Solution.test {a : ℝ} (ha : 0<a) (ha' : a≤1) (hy : 0≤y) (he : a*y≤x) :
    Trial y U.u U.g f := by
  constructor
  · apply (U.quad_integrable.const_mul a⁻¹).mono_fun'
    · have hc := U.cont.measurable
      have hg := U.slope.measurable
      unfold quad wall
      exact ((hg.pow_const 2).add (((measurable_const.div (measurable_id.pow_const 2)).add
        (measurable_const.div (measurable_id.pow_const 8))).mul (hc.pow_const 2))).aestronglyMeasurable
    filter_upwards with r
    rw [Real.norm_of_nonneg (quad_nn hy _ _ _)]
    apply (le_inv_mul_iff₀ ha).mpr
    simp only [quad,wall,add_mul,mul_add,←mul_assoc,←mul_div_assoc]
    exact add_le_add (mul_le_of_le_one_left (sq_nonneg _) ha')
      (add_le_add (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
        (mul_le_of_le_one_left (by norm_num) ha') (sq_nonneg _)) (sq_nonneg _))
        (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right he (by positivity))
          (sq_nonneg _)))
  intro E w W
  exact ⟨W.cross_integrable U.cont U.slope,
    by rw [W.weak le_rfl zero_le_one le_rfl U.cont U.slope U.first U.left U.right,
      radial_inner W.rep U.rep]⟩

theorem test_average {x y a b : ℝ} {v g : ℝ → ℝ} (hab : a+b=1)
    (h : Trial x v g f) (k : Trial y v g f) :
    a*(∫ r in (0:ℝ)..1,quad x v g r)+b*(∫ r in (0:ℝ)..1,quad y v g r)=
      ∫ r in (0:ℝ)..1,quad (a*x+b*y) v g r := by
  rw [←intervalIntegral.integral_const_mul,←intervalIntegral.integral_const_mul,
    ←intervalIntegral.integral_add (h.integrable.const_mul _) (k.integrable.const_mul _)]
  congr 1
  ext r
  unfold quad wall
  linear_combination (g r^2+2/r^2*v r^2)*hab

theorem test_lower (hx : 0≤x) (hy : x≤y) {E : ℝ} (W : Solution y E f) (hf : ‖f‖=1) :
    (∫ r in (0:ℝ)..1,quad x W.u W.g r)+(y-x)≤E := by
  have hi := W.test zero_lt_one le_rfl hx (by simpa using hy)
  have hu : (∫ r in (0:ℝ)..1,W.u r^2)=1 := by
    simp only [sq]
    rw [radial_inner W.rep W.rep,real_inner_self_eq_norm_sq,hf,one_pow]
  conv_lhs => rhs;rw [←mul_one (y-x),←hu]
  rw [←intervalIntegral.integral_const_mul,
    ←intervalIntegral.integral_add hi.integrable (((W.cont.pow 2).intervalIntegrable 0 1).const_mul _)]
  apply le_trans _ (W.own hf).le
  apply intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one
    (hi.integrable.add (((W.cont.pow 2).intervalIntegrable 0 1).const_mul _)) W.quad_integrable
  intro r hr
  have h₁ := hr.1
  have h₂ : y-x≤(y-x)/r^8 := (le_div_iff₀ (by positivity : 0<r^8)).mpr
    (mul_le_of_le_one_right (sub_nonneg.mpr hy) (pow_le_one₀ h₁.le hr.2.le))
  rw [sub_div] at h₂
  unfold quad wall
  linarith only [mul_le_mul_of_nonneg_right h₂ (sq_nonneg (W.u r))]

end UV.QuarticTrace