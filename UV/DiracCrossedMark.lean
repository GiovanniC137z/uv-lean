import UV.ContinueFiveBallPoisson
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! The light-shell mark on the two physical invariant rays. It is the
real characteristic of the actual normalized 248-dimensional A4 ball. -/
noncomputable section
namespace UV.DiracTransfer
open Real Filter
open scoped Topology

def ballMark (y : ℝ) : ℝ := (normalShellCharacteristic
  (EuclideanSpace.single (0:Fin 248) y)).re

def lightMark (L m X : ℝ) : ℝ := ballMark (L*sqrt (X*(1+X/(4*m^2))))

theorem crossed_mark {m : ℝ} (hm : 0<m) (L : ℝ) {η : ℝ} (hη : 0≤η) :
    let t := cosh η-1
    lightMark L m (2*m^2*t)=ballMark (L*m*sinh η) ∧
    lightMark L m (-2*m^2*(t+2))=ballMark (L*m*sinh η) := by
  intro t
  have hs : 0≤m*sinh η := mul_nonneg hm.le (sinh_nonneg_iff.mpr hη)
  have a : 2*m^2*t*(1+2*m^2*t/(4*m^2))=(m*sinh η)^2 := by
    dsimp [t]; field_simp; nlinarith only [cosh_sq_sub_sinh_sq η]
  have b : -2*m^2*(t+2)*(1+ -2*m^2*(t+2)/(4*m^2))=(m*sinh η)^2 := by
    dsimp [t]; field_simp; nlinarith only [cosh_sq_sub_sinh_sq η]
  unfold lightMark
  rw [a,b,sqrt_sq hs,mul_assoc]
  exact ⟨rfl,rfl⟩

theorem ballMark_zero : ballMark 0=1 := by
  rw [ballMark, EuclideanSpace.single_eq_zero_iff.mpr rfl, (normal_shell_poisson_formula (Fin 248) (by rw [Fintype.card_fin]; decide)).1]
  rfl

theorem ballMark_vanishes : Tendsto ballMark atTop (𝓝 0) := by
  obtain ⟨C,hC,h⟩ := normal_shell_characteristic_decay (Fin 248) (by rw [Fintype.card_fin]; decide)
  have inv : Tendsto (fun y:ℝ => (1+y)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left _ _ tendsto_id)
  apply squeeze_zero_norm' _ (show Tendsto (fun y:ℝ => C*((1+y)⁻¹)^2) atTop (𝓝 0) from by simpa using (inv.pow 2).const_mul C)
  filter_upwards [eventually_ge_atTop (0:ℝ)] with y hy
  have le := h (EuclideanSpace.single (0:Fin 248) y)
  simp only [EuclideanSpace.norm_single,Real.norm_of_nonneg hy] at le
  exact (Complex.abs_re_le_norm _).trans (by simpa [div_eq_mul_inv] using le)

end UV.DiracTransfer
