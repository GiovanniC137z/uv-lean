import UV.MarginalGaussian

/-! A single positive score handles arbitrary nonintegral m. -/
noncomputable section
open Real Set MeasureTheory
namespace UV.Marginal

def radCap (n : ℕ) (m R x : ℝ) :=
  L R^n * (radial m R x + (3/R)^n * radial (m+n) R x)
def upper (n : ℕ) (m : ℝ) := G m + 3^n * G (m+n)

theorem upper_pos (n : ℕ) {m : ℝ} (hm : 0 < m) : 0 < upper n m :=
  add_pos (G_pos hm) (mul_pos (by positivity) (G_pos (by positivity)))

theorem L_mono {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) : L x ≤ L y := by
  rw [L,L,abs_of_nonneg hx,abs_of_nonneg (hx.trans h)]
  exact log_le_log (by positivity) (by linarith)

theorem L_power {R x : ℝ} (hr : 0 < R) (hx : 0 < x) (n : ℕ) :
    L x^n ≤ L R^n * (1+(3/R)^n*x^n) := by
  have h := log_pos R
  rcases le_total x R with a|a
  · exact (pow_le_pow_left₀ (log_pos _).le (L_mono hx.le a) n).trans
      (le_mul_of_one_le_right (by positivity) (by exact le_add_of_nonneg_right (by positivity)))
  have e : 2+x ≤ (2+R)*(x/R) := by field_simp; linarith
  have p := log_le_log (by positivity : 0 < 2+x) e
  rw [log_mul (by positivity) (by positivity)] at p
  have q := (one_le_div hr).mpr a
  have z : L x ≤ L R * (3/R*x) := by
    rw [L,abs_of_pos hx,show 3/R*x=3*(x/R) by ring]
    have b : log (2+R) = L R := by rw [L,abs_of_pos hr]
    rw [b] at p
    nlinarith [log_ge R,log_le_self (by positivity : 0 ≤ x/R)]
  refine (pow_le_pow_left₀ (log_pos _).le z n).trans ?_
  rw [mul_pow,mul_pow]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (by positivity)

theorem radial_add {x : ℝ} (hx : 0 < x) (m R : ℝ) (n : ℕ) :
    radial (m+n) R x = x^n * radial m R x := by
  unfold radial
  rw [show m+n-1=(n:ℝ)+(m-1) by ring,rpow_add hx,rpow_natCast,mul_assoc]

theorem cap_point {R x : ℝ} (hr : 0 < R) (hx : 0 < x) (m : ℝ) (n : ℕ) :
    weighted n m R x ≤ radCap n m R x := by
  have h : 0 ≤ radial m R x := by unfold radial; positivity
  refine (weight_radial hx m n).trans ((mul_le_mul_of_nonneg_right (L_power hr hx n) h).trans_eq ?_)
  rw [radCap,radial_add hx]; ring

theorem cap_mass {m R : ℝ} (hm : 0 < m) (hr : 0 < R) (n : ℕ) :
    IntegrableOn (radCap n m R) (Ioi 0) ∧
    (∫ x in Ioi (0:ℝ), radCap n m R x) = upper n m * (R^m * L R^n) := by
  have i := radial_int hm hr
  have j := (radial_int (by positivity : 0 < m+n) hr).const_mul ((3/R)^n)
  refine ⟨(i.add j).const_mul _,?_⟩
  unfold radCap
  rw [integral_const_mul,integral_add i j,integral_const_mul,
    radial_integral _ hr,radial_integral _ hr,rpow_add hr,rpow_natCast,div_pow,upper]
  field_simp

theorem weighted_meas (n : ℕ) (m R : ℝ) : Measurable (weighted n m R) := by
  unfold weighted profile size L; fun_prop

theorem positive_upper {m R : ℝ} (hm : 0 < m) (hr : 0 < R) (n : ℕ) :
    IntegrableOn (weighted n m R) (Ioi 0) ∧
    (∫ x in Ioi (0:ℝ), weighted n m R x) ≤ upper n m*(R^m * L R^n) := by
  obtain ⟨i,e⟩ := cap_mass hm hr n
  have b : ∀ᵐ x ∂volume.restrict (Ioi (0:ℝ)), weighted n m R x ≤ radCap n m R x :=
    (ae_restrict_mem measurableSet_Ioi).mono fun _ hx => cap_point hr hx m n
  have j := i.mono' (weighted_meas _ _ _).aestronglyMeasurable (show
      ∀ᵐ x ∂volume.restrict (Ioi (0:ℝ)), ‖weighted n m R x‖ ≤ radCap n m R x from by
    filter_upwards [b,ae_restrict_mem measurableSet_Ioi] with x h hx
    rwa [norm_of_nonneg (weighted_pos _ _ _ hx).le])
  exact ⟨j,(integral_mono_ae j i b).trans_eq e⟩

end UV.Marginal
