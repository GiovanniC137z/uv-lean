import UV.ShellTailTestDecay
import UV.ShellTailTestRotation

/-! The relative rotation and the Gaussian hemisphere example.
In the rotation plane take θ relative to the signed reference axis σ e,
towards σ n. The radius is unchanged by the rotation, and its projected
length factor has been absorbed into the normalized law ν. This angular
chart includes K=2 (ν the point mass at 1).
In the transverse ball chart v is the norm of the transverse coordinate,
with normalized radial element (n+1) v^n dv for K=n+2. -/
noncomputable section
namespace UV.ShellTailTest
open MeasureTheory Real Set Filter
open scoped Topology

def profile (ν : Measure ℝ) (φ : ℝ → ℝ) (θ : ℝ) :=
  ∫ r, φ (r*cos θ) ∂ν

theorem profile_continuous (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hs : ∀ᵐ r ∂ν, r ∈ Icc (0:ℝ) 1) {φ : ℝ → ℝ} (hp : Continuous φ) :
    Continuous (profile ν φ) := by
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (-1:ℝ) 1) hp.continuousOn
  unfold profile
  apply continuous_of_dominated (bound := fun _ => C)
  · intro θ; fun_prop
  · intro θ
    filter_upwards [hs] with r hr
    exact hC _ (abs_le.mp (by
      rw [abs_mul,abs_of_nonneg hr.1]
      exact (mul_le_of_le_one_right hr.1 (abs_cos_le_one θ)).trans hr.2))
  · exact integrable_const _
  exact .of_forall fun _ => by fun_prop

/-- The function I at every angle is a positive-part hemisphere integral in
the e,n rotation plane. At each equatorial endpoint the insertion is φ(0). -/
theorem relative_contact (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hs : ∀ᵐ r ∂ν, r ∈ Icc (0:ℝ) 1) {φ : ℝ → ℝ} (hp : Continuous φ) :
    let I := response (profile ν φ)
    deriv (deriv I) 0 = φ 0 - I 0 := by
  intro I
  have h := contact (profile_continuous ν hs hp)
  have he : profile ν φ (π/2) = φ 0 := by simp [profile]
  have hn : profile ν φ (-(π/2)) = φ 0 := by simp [profile]
  rw [he,hn,add_self_div_two] at h
  exact h

/-- Unrotated Gaussian average in normalized transverse ball coordinates. -/
def gaussian (n : ℕ) (L Q : ℝ) :=
  ((n:ℝ)+1) * ∫ v in Ioo (0:ℝ) 1,radial n (L^2*Q^2) v

theorem gaussian_slice (n : ℕ) (L Q : ℝ) :
    gaussian n L Q = ((n:ℝ)+1) * ∫ x in Ioo (0:ℝ) 1,
      x*(1-x^2)^(((n:ℝ)-1)/2) * exp (-(L^2*Q^2*x^2)) := by
  rw [gaussian,←(sliced _ _).2]
  rfl

theorem gaussian_scaled (n : ℕ) {L : ℝ} (hL : 0 < L) :
    Tendsto (fun Q => (L^2*Q^2) * gaussian n L Q) atTop (𝓝 (((n:ℝ)+1)/2)) := by
  have ht : Tendsto (fun Q : ℝ => L^2*Q^2) atTop atTop :=
    (tendsto_pow_atTop (by norm_num : (2:ℕ) ≠ 0)).const_mul_atTop (by positivity)
  have h := ((decay n).comp ht).const_mul ((n:ℝ)+1)
  rw [←mul_div_assoc,mul_one] at h
  apply h.congr
  intro Q
  simp only [Function.comp_def,(sliced _ _).2,gaussian]
  ring

theorem gaussian_ratio (n : ℕ) {L : ℝ} (hL : 0 < L) :
    Tendsto (fun Q => gaussian n L Q / (((n:ℝ)+1)/(2*L^2*Q^2))) atTop (𝓝 1) := by
  have h := (gaussian_scaled n hL).div_const (((n:ℝ)+1)/2)
  rw [div_self (by positivity)] at h
  apply h.congr
  intro Q
  rw [div_div_eq_mul_div,div_div_eq_mul_div]
  ring

theorem gaussian_limit (n : ℕ) {L : ℝ} (hL : 0 < L) :
    Tendsto (gaussian n L) atTop (𝓝 0) := by
  have ht : Tendsto (fun Q : ℝ => L^2*Q^2) atTop atTop :=
    (tendsto_pow_atTop (by norm_num : (2:ℕ) ≠ 0)).const_mul_atTop (by positivity)
  apply ((gaussian_scaled n hL).div_atTop ht).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with Q hQ
  exact mul_div_cancel_left₀ _ (by positivity)

end UV.ShellTailTest
