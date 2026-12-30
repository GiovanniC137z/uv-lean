import UV.MagneticDuration

/-! Characteristic of the sum of two independent duration-averaged
pinned magnetic areas and its first two derivatives. -/
noncomputable section
open Real Filter Set Bornology
open scoped Topology
namespace UV.MagneticReturn

def χ (x : ℝ) := F x ^ 2
def χ1 (x : ℝ) := 2*F x*F1 x
def χ2 (x : ℝ) := 2*(F1 x^2+F x*F2 x)

theorem χ_jet (x : ℝ) : HasDerivAt χ (χ1 x) x ∧ HasDerivAt χ1 (χ2 x) x := by
  have d := F_jet x
  constructor
  · convert d.1.pow 2 using 1
    norm_num [χ1]
  convert (d.1.const_mul 2).fun_mul d.2 using 1
  unfold χ2
  ring

theorem χ_zero : χ 0 = 1 ∧ χ1 0 = 0 ∧ χ2 0 = -2/9 := by
  norm_num [χ,χ1,χ2,F_zero.1,F_zero.2.1,F_zero.2.2]

theorem χ_bound (x : ℝ) : χ x ∈ Icc (0:ℝ) 1 := by
  have h := pow_le_pow_left₀ (abs_nonneg _) (F_bound x) 2
  rw [sq_abs,one_pow] at h
  exact ⟨sq_nonneg _,h⟩

theorem χ_continuous : Continuous χ ∧ Continuous χ1 ∧ Continuous χ2 := by
  obtain ⟨h0,h1,h2⟩ := F_continuity
  unfold χ χ1 χ2
  constructor
  · fun_prop
  exact ⟨by fun_prop,by fun_prop⟩

theorem χ_decay :
    Tendsto χ (cobounded ℝ) (𝓝 0) ∧ Tendsto χ1 (cobounded ℝ) (𝓝 0) ∧
      Tendsto χ2 (cobounded ℝ) (𝓝 0) := by
  obtain ⟨h0,h1,h2⟩ := F_decay
  refine ⟨?_,?_,?_⟩
  · simpa only [zero_pow (by decide : (2:ℕ) ≠ 0)] using h0.pow 2
  · simpa only [mul_zero] using (h0.const_mul 2).mul h1
  simpa only [zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,add_zero] using
    ((h1.pow 2).add (h0.mul h2)).const_mul 2

end UV.MagneticReturn
