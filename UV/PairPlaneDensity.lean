import UV.PairPlaneDisk

noncomputable section
namespace UV.PairPlane
open MeasureTheory MeasureTheory.Measure Set Metric Real Filter
open scoped RealInnerProductSpace ENNReal Topology ComplexConjugate
variable {d : ℕ} {L t x : ℝ}

def read (L : ℝ) (y : Y d) : P := L • proj y
def height (d : ℕ) (L : ℝ) := dim d/(2*π*L^2)
def density (d : ℕ) (L : ℝ) (z : P) := height d L*shape d (L⁻¹ • z)
def mass (d : ℕ) (L : ℝ) := dim d^2/((dim d-1)*L^2)

theorem read_cont (d : ℕ) (L : ℝ) : Continuous (read (d:=d) L) :=
  continuous_const.smul (proj_cont d)
theorem density_cont (d : ℕ) (L : ℝ) : Continuous (density d L) := by
  unfold density shape rad
  fun_prop
theorem height_pos (d : ℕ) (hL : 0 < L) : 0 < height d L := by unfold height dim; positivity
theorem density_bounds (d : ℕ) (hL : 0 < L) (z : P) :
    0 ≤ density d L z ∧ density d L z ≤ height d L := by
  have ha (p : P) : rad p ≤ 1 :=
    Real.sqrt_le_one.mpr (by linarith [sq_nonneg ‖p‖])
  have hv (p : P) : 0 ≤ rad p := sqrt_nonneg _
  exact ⟨mul_nonneg (height_pos d hL).le (pow_nonneg (hv _) _),
    mul_le_of_le_one_right (height_pos d hL).le (pow_le_one₀ (hv _) (ha _))⟩

theorem density_formula (d : ℕ) (hL : 0 < L) (z : P) :
    density d L z = if ‖z‖ < L then
      dim d/(2*π*L^2)*(1-‖z‖^2/L^2)^((dim d-2)/2) else 0 := by
  have he : ‖L⁻¹ • z‖^2 = ‖z‖^2/L^2 := by
    rw [norm_smul,Real.norm_of_nonneg (by positivity)]
    ring
  unfold density shape rad
  rw [he]
  split_ifs with h
  · have hq : 0 ≤ 1-‖z‖^2/L^2 := sub_nonneg.mpr ((div_le_one (by positivity)).mpr
      (pow_le_pow_left₀ (norm_nonneg _) h.le _))
    rw [sqrt_eq_rpow,← Real.rpow_mul_natCast hq,height,dim]
    push_cast
    ring_nf
  have hq : 1-‖z‖^2/L^2 ≤ 0 := sub_nonpos.mpr ((one_le_div (by positivity)).mpr
    (pow_le_pow_left₀ hL.le (le_of_not_gt h) _))
  simp [sqrt_eq_zero_of_nonpos hq]

theorem density_law (d : ℕ) (hL : 0 < L) {f : P → ℝ} (hf : Continuous f) :
    (∫ y, f (read L y) ∂law d) = ∫ z, density d L z*f z := by
  have h := Measure.integral_comp_smul_of_nonneg volume (fun z => density d L z*f z) L (hR:=hL.le)
  simp only [density,finrank_euclideanSpace_fin,inv_smul_smul₀ hL.ne',smul_eq_mul,mul_assoc] at h
  rw [integral_const_mul] at h
  unfold read
  rw [projection d (f:=fun z => f (L • z)) (by fun_prop),ratio]
  unfold density height
  unfold height at h
  simp only [mul_assoc]
  field_simp at h ⊢
  linarith

theorem density_sq (d : ℕ) (hL : 0 < L) :
    4*π*(∫ z, density d L z^2) = mass d L := by
  have h := Measure.integral_comp_smul_of_nonneg volume (fun z => density d L z^2) L (hR:=hL.le)
  simp only [density,finrank_euclideanSpace_fin,inv_smul_smul₀ hL.ne',smul_eq_mul,mul_pow] at h
  rw [integral_const_mul,shape_sq] at h
  unfold height at h
  unfold mass density height
  have hd : 0 < dim d - 1 := by unfold dim; linarith [Nat.cast_nonneg (α:=ℝ) d]
  field_simp at h ⊢
  linarith

end UV.PairPlane
