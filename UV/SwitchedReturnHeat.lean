import UV.ClosedReturnLiftedHeat

/-! Absolute polynomial moments of the product of the two heat densities
on a contractible return. Spatial volume is three-dimensional. -/
noncomputable section
namespace UV.ClosedReturn
open MeasureTheory Real UV.SectorPlane

private theorem density_cap {κ b u : ℝ} (hk : 0<κ) (hb : 0<b) (hu : b≤u) (z : Spatial) :
    twoBandDisplacementDensity (sqrt (κ*u)) z ≤
      ((4*π*κ)^(3/2:ℝ))⁻¹*b^(-(3/2):ℝ) := by
  have pos := hb.trans_le hu
  unfold twoBandDisplacementDensity
  rw [sq_sqrt (mul_nonneg hk.le pos.le)]
  apply (mul_le_of_le_one_right (by positivity) (exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))).trans
  rw [←mul_assoc,Real.mul_rpow (by positivity) pos.le,mul_inv_rev,mul_comm,Real.rpow_neg hb.le]
  gcongr

/-- Uniform comparison at both depths in the short-time window. Every
factor of the squared chord supplies one power of the smaller depth. -/
theorem reverse_heat_moments {κ : ℝ} (hk : 0<κ) (n : ℕ) :
    ∃ C>0, ∀ {b r u : ℝ}, 0<b → 0<r → r≤2*b → b≤u →
    let f := fun z : Spatial => ‖z‖^(2*n)*twoBandDisplacementDensity (sqrt (κ*r)) z*
                                  twoBandDisplacementDensity (sqrt (κ*u)) (-z)
    Integrable f ∧ (∫ z, f z) ≤ C*b^n*b^(-(3/2):ℝ) := by
  let J := fun z : Spatial => ‖z‖^(2*n)*twoBandDisplacementDensity (sqrt κ) z
  let K := ((4*π*κ)^(3/2:ℝ))⁻¹
  have ik : 0<K := by dsimp [K]; positivity
  have jpos (z) : 0≤J z := by dsimp [J,twoBandDisplacementDensity]; positivity
  have absDensity (y : Spatial) : |twoBandDisplacementDensity (sqrt κ) y| = twoBandDisplacementDensity (sqrt κ) y := abs_of_nonneg (by unfold twoBandDisplacementDensity; positivity)
  have ij : Integrable J := by
    simpa only [Complex.ofReal_one,one_mul,Complex.norm_real,Real.norm_eq_abs,
      absDensity,J]
      using twoBand_displacement_density_moment 1 (sqrt_pos.mpr hk) (2*n)
  have mass : 0≤∫ z,J z := integral_nonneg jpos
  refine ⟨(1+∫ z,J z)*K*2^n,by positivity,?_⟩
  intro b r u hb hr cap late f
  let jac := (sqrt r)^3
  have hj : 0<jac := by dsimp [jac]; positivity
  let D := r^n*(K*b^(-(3/2):ℝ))
  have hD : 0≤D := by dsimp [D]; positivity
  have nn (z) : 0≤f z := by dsimp [f,twoBandDisplacementDensity]; positivity
  have point (y : Spatial) : jac*f (sqrt r • y) ≤ D*J y := by
    have eq := rescaled_lift_density hk hr y
    have cap' := density_cap hk hb late (-(sqrt r • y))
    change jac*(_*_*_) ≤ _
    rw [norm_smul,Real.norm_of_nonneg (sqrt_nonneg _),mul_pow,pow_mul,sq_sqrt hr.le]
    dsimp only [D,J,K,jac]
    calc
      _ = r^n*(‖y‖^(2*n)*twoBandDisplacementDensity (sqrt κ) y)*
          twoBandDisplacementDensity (sqrt (κ*u)) (-(sqrt r • y)) := by rw [←eq]; ring
      _ ≤ (r^n*J y)*(K*b^(-(3/2):ℝ)) := mul_le_mul_of_nonneg_left cap' (mul_nonneg (pow_nonneg hr.le _) (jpos y))
      _ = _ := by dsimp [K,J]; ring
  have inner : Integrable (fun y : Spatial => jac*f (sqrt r • y)) := by
    apply (ij.const_mul D).mono' (by dsimp [f,twoBandDisplacementDensity]; fun_prop)
    exact ae_of_all _ fun y => (Real.norm_of_nonneg (mul_nonneg hj.le (nn _))).le.trans (point y)
  have scaled : Integrable (fun y : Spatial => f (sqrt r • y)) := by
    simpa only [←mul_assoc,inv_mul_cancel₀ hj.ne',one_mul] using inner.const_mul jac⁻¹
  refine ⟨(integrable_comp_smul_iff _ _ (sqrt_pos.mpr hr).ne').mp scaled,?_⟩
  have area := Measure.integral_comp_smul_of_nonneg (volume : Measure Spatial) f (sqrt r) (hR:= (sqrt_nonneg _))
  simp only [finrank_euclideanSpace_fin,smul_eq_mul] at area
  have bd := integral_mono inner (ij.const_mul D) point
  rw [integral_const_mul,area,integral_const_mul] at bd
  change jac*(jac⁻¹*_) ≤ _ at bd
  rw [←mul_assoc,mul_inv_cancel₀ hj.ne',one_mul] at bd
  refine bd.trans ?_
  have pw := pow_le_pow_left₀ hr.le cap n
  rw [mul_pow] at pw
  dsimp only [D]
  have t := mul_le_mul_of_nonneg_right pw (show 0≤K*b^(-(3/2):ℝ)*(∫ z,J z) by positivity)
  nlinarith only [t, mul_nonneg (mul_nonneg ik.le (pow_nonneg (by norm_num : 0≤(2:ℝ)) n))
    (mul_nonneg (pow_nonneg hb.le n) (Real.rpow_nonneg hb.le (-(3/2):ℝ)))]

end UV.ClosedReturn
