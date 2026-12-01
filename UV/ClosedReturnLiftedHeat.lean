import UV.ClosedReturnRadialObstruction

/-! Spatial heat weights in the separated-time return. The early lift is
rescaled in three spatial dimensions; the reverse lift has positive depth. -/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
open UV.SectorPlane
namespace UV.ClosedReturn

/-- The three-dimensional Jacobian removes the early short-time Gaussian
prefactor exactly, including the normalization and the diffusion constant. -/
theorem rescaled_lift_density {κ r : ℝ} (hκ : 0<κ) (hr : 0<r) (y : Spatial) :
    (sqrt r)^3 * twoBandDisplacementDensity (sqrt (κ*r)) (sqrt r • y) =
      twoBandDisplacementDensity (sqrt κ) y := by
  unfold twoBandDisplacementDensity
  rw [sq_sqrt (mul_nonneg hκ.le hr.le),sq_sqrt hκ.le,norm_smul,Real.norm_eq_abs,
    abs_of_nonneg (sqrt_nonneg _),mul_pow,sq_sqrt hr.le,
    ←mul_assoc (4*π) κ r,Real.mul_rpow (by positivity) hr.le,Real.rpow_div_two_eq_sqrt 3 hr.le]
  have arg : (4*(κ*r))⁻¹*(r*‖y‖^2)=(4*κ)⁻¹*‖y‖^2 := by field_simp
  rw [show (sqrt r)^(3:ℝ)=(sqrt r)^3 from Real.rpow_natCast _ 3,arg,mul_inv_rev,←mul_assoc,←mul_assoc, mul_inv_cancel₀ (pow_ne_zero 3 (sqrt_pos.mpr hr).ne'),one_mul]

/-- On a bounded set of heat displacements, the positive reverse lift is
uniformly bounded below for every late readout depth in [u₀,1]. -/
theorem reverse_lift_density_lower {κ u₀ : ℝ} (hκ : 0<κ) (hu : 0<u₀) (M : ℝ) :
    ∃ c > 0, ∀ u ∈ Icc u₀ 1, ∀ r ∈ Ioc (0:ℝ) 1, ∀ y : Spatial, ‖y‖ ≤ M →
      c ≤ twoBandDisplacementDensity (sqrt (κ*u)) (-(sqrt r • y)) := by
  let c := ((4*π*κ)^(3/2:ℝ))⁻¹ * exp (-((4*(κ*u₀))⁻¹ * M^2))
  refine ⟨c,by dsimp [c]; positivity,?_⟩
  intro u h r hr y hy
  have uPos := hu.trans_le h.1
  unfold twoBandDisplacementDensity
  rw [sq_sqrt (mul_nonneg hκ.le (hu.trans_le h.1).le),norm_neg,norm_smul,Real.norm_eq_abs,
    abs_of_nonneg (sqrt_nonneg _),mul_pow,sq_sqrt hr.1.le]
  apply mul_le_mul _ _ (exp_pos _).le (by positivity)
  · apply inv_anti₀ (Real.rpow_pos_of_pos (by positivity) _)
    apply Real.rpow_le_rpow (by positivity) _ (by norm_num)
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hκ.le h.2) (by positivity)
  · apply exp_le_exp.mpr; apply neg_le_neg
    exact mul_le_mul (inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left h.1 hκ.le) (by norm_num)))
      ((mul_le_of_le_one_left (sq_nonneg _) hr.2).trans (pow_le_pow_left₀ (norm_nonneg _) hy 2))
      (mul_nonneg hr.1.le (sq_nonneg _)) (by positivity)

/-- Both actual heat densities, with the early spatial Jacobian, provide
a uniform positive lower weight on the bounded displacement window. -/
theorem two_lifts_lower {κ u₀ : ℝ} (hκ : 0<κ) (hu : 0<u₀) (M : ℝ) :
    ∃ c > 0, ∀ u ∈ Icc u₀ 1, ∀ r ∈ Ioc (0:ℝ) 1, ∀ y : Spatial, ‖y‖ ≤ M →
      c ≤ (sqrt r)^3 * twoBandDisplacementDensity (sqrt (κ*r)) (sqrt r • y) *
        twoBandDisplacementDensity (sqrt (κ*u)) (-(sqrt r • y)) := by
  obtain ⟨a,ha,hA⟩ := reverse_lift_density_lower hκ hu M
  obtain ⟨b,hb,hB⟩ := reverse_lift_density_lower hκ (show (0:ℝ)<1 by norm_num) M
  refine ⟨b*a,mul_pos hb ha,?_⟩
  intro u hu' r hr y hy
  rw [rescaled_lift_density hκ hr.1]
  have early : b ≤ twoBandDisplacementDensity (sqrt κ) y := by
    simpa using hB 1 ⟨le_rfl,le_rfl⟩ 1 ⟨zero_lt_one,le_rfl⟩ (-y) (by simpa using hy)
  exact mul_le_mul early (hA u hu' r hr y hy) ha.le (hb.le.trans early)

end UV.ClosedReturn
