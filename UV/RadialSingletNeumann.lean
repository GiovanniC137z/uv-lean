import UV.RadialSingletAngle
import UV.RadialSingletProperTime

/-! Transfer the two-sided spatial Gaussian bounds to the polar average
before integrating the curvature weight and summing the base momenta.
The analytic bounds on the Neumann kernel are input to this statement. -/

noncomputable section
open Real MeasureTheory Set
open scoped ENNReal
namespace UV.RadialSinglet

/-- A Gaussian in the squared chord at equal radii. Constants such as four
from the diameter convention can be absorbed in the positive rate. -/
def chordGaussian (k t r θ : ℝ) : ℝ :=
  (t ^ 124)⁻¹ * exp (-(k * (r^2/t)) * ((1-cos θ)/2))

def polarAverage (K : ℝ → ℝ → ℝ → ℝ) (t r : ℝ) : ℝ :=
  ∫ θ in (0:ℝ)..π, sin θ ^ 246 * K t r θ

theorem polarAverage_gaussian (k t r : ℝ) :
    polarAverage (chordGaussian k) t r = (t^124)⁻¹ * angularGaussian (k*(r^2/t)) := by
  unfold polarAverage chordGaussian angularGaussian
  rw [←intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro θ _
  ring

private theorem scaled_angular_bounds {k : ℝ} (hk : 0 < k) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ z ≥ 0,
      a * (1+z)^(-(247/2:ℝ)) ≤ angularGaussian (k*z) ∧
      angularGaussian (k*z) ≤ b * (1+z)^(-(247/2:ℝ)) := by
  obtain ⟨l,u,hl,hu,h⟩ := angularGaussian_bounds
  let p : ℝ := -(247/2)
  let m := min 1 k
  let M := max 1 k
  have hm : 0 < m := lt_min zero_lt_one hk
  have hM : 0 < M := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨l*M^p,u*m^p,mul_pos hl (rpow_pos_of_pos hM _),mul_pos hu (rpow_pos_of_pos hm _),?_⟩
  intro z hz
  obtain ⟨h₁,h₂⟩ := h _ (mul_nonneg hk.le hz)
  have hz' : 0 < 1+z := by linarith
  have hkz : 0 < 1+k*z := by positivity
  have hlo : m*(1+z) ≤ 1+k*z := by
    rw [mul_add,mul_one]
    exact add_le_add (min_le_left _ _) (mul_le_mul_of_nonneg_right (min_le_right _ _) hz)
  have hhi : 1+k*z ≤ M*(1+z) := by
    rw [mul_add,mul_one]
    exact add_le_add (le_max_left _ _) (mul_le_mul_of_nonneg_right (le_max_right _ _) hz)
  have hpn : p ≤ 0 := by norm_num [p]
  have hL := rpow_le_rpow_of_nonpos hkz hhi hpn
  have hU := rpow_le_rpow_of_nonpos (mul_pos hm hz') hlo hpn
  rw [mul_rpow hM.le hz'.le] at hL
  rw [mul_rpow hm.le hz'.le] at hU
  rw [mul_assoc,mul_assoc]
  exact ⟨(mul_le_mul_of_nonneg_left hL hl.le).trans h₁,h₂.trans (mul_le_mul_of_nonneg_left hU hu.le)⟩

/-- Uniform Gaussian comparison for the surface integral of an equal-radius
kernel. Its angle-independent normalization is allowed in the two constants. -/
theorem polarAverage_diagonal_bounds {K : ℝ → ℝ → ℝ → ℝ} {l u k₁ k₂ : ℝ}
    (hl : 0 < l) (hu : 0 < u) (hk₁ : 0 < k₁) (hk₂ : 0 < k₂)
    (hm : ∀ t ∈ Ioc (0:ℝ) 1,
      AEStronglyMeasurable (polarAverage K t) (volume.restrict (Ioc 0 1)))
    (hcont : ∀ t ∈ Ioc (0:ℝ) 1, ∀ r ∈ Ioc (0:ℝ) 1, ContinuousOn (K t r) (Icc 0 π))
    (hK : ∀ t ∈ Ioc (0:ℝ) 1, ∀ r ∈ Ioc (0:ℝ) 1, ∀ θ ∈ Icc 0 π,
      l * chordGaussian k₁ t r θ ≤ K t r θ ∧ K t r θ ≤ u * chordGaussian k₂ t r θ) :
    DiagonalBounds (polarAverage K) radialProfile := by
  obtain ⟨a,_,ha,_,h₁⟩ := scaled_angular_bounds hk₁
  obtain ⟨_,b,_,hb,h₂⟩ := scaled_angular_bounds hk₂
  refine ⟨l*a,u*b,mul_pos hl ha,mul_pos hu hb,?_⟩
  intro t ht
  refine ⟨hm _ ht,?_⟩
  intro r hr
  let w := fun θ : ℝ => sin θ ^ 246
  have hw : Continuous w := continuous_sin.pow _
  have hI : IntervalIntegrable (fun θ => w θ * K t r θ) volume 0 π :=
    (hw.continuousOn.mul (hcont t ht r hr)).intervalIntegrable_of_Icc pi_pos.le
  have hIg (k C : ℝ) : IntervalIntegrable (fun θ => C * (w θ * chordGaussian k t r θ)) volume 0 π := by
    apply Continuous.intervalIntegrable
    dsimp [w,chordGaussian]
    fun_prop
  have low := intervalIntegral.integral_mono_on pi_pos.le (hIg k₁ l) hI (fun θ hθ => by
    have hwθ : 0 ≤ w θ := pow_nonneg (sin_nonneg_of_mem_Icc hθ) _
    simpa only [mul_left_comm l] using mul_le_mul_of_nonneg_left (hK t ht r hr θ hθ).1 hwθ)
  have high := intervalIntegral.integral_mono_on pi_pos.le hI (hIg k₂ u) (fun θ hθ => by
    have hwθ : 0 ≤ w θ := pow_nonneg (sin_nonneg_of_mem_Icc hθ) _
    simpa only [mul_left_comm u] using mul_le_mul_of_nonneg_left (hK t ht r hr θ hθ).2 hwθ)
  rw [intervalIntegral.integral_const_mul] at low high
  change l * polarAverage (chordGaussian k₁) t r ≤ polarAverage K t r at low
  change polarAverage K t r ≤ u * polarAverage (chordGaussian k₂) t r at high
  rw [polarAverage_gaussian] at low high
  have hz : 0 ≤ r^2/t := div_nonneg (sq_nonneg _) ht.1.le
  have hp : radialProfile t r = (t^124)⁻¹ * (1+r^2/t)^(-(247/2:ℝ)) := by
    rw [radialProfile,mul_inv,rpow_neg (by positivity : 0 ≤ 1+r^2/t)]
  rw [hp]
  have hwpos : 0 ≤ (t^124)⁻¹ := inv_nonneg.mpr (pow_nonneg ht.1.le _)
  constructor
  · apply le_trans _ low
    calc
      _ = l * ((t^124)⁻¹ * (a * (1+r^2/t)^(-(247/2:ℝ)))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h₁ _ hz).1 hwpos) hl.le
  · apply high.trans
    calc
      _ ≤ u * ((t^124)⁻¹ * (b * (1+r^2/t)^(-(247/2:ℝ)))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h₂ _ hz).2 hwpos) hu.le
      _ = _ := by ring

end UV.RadialSinglet
