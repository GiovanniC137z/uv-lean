import UV.AxialHeatCalculus
import UV.AxialInverseAsymptotic

/-! A uniform second-order error bound for the heat functional on the inverse spectrum. -/

noncomputable section
open Real Set Filter MeasureTheory
open scoped ENNReal Topology InnerProductSpace
namespace UV.AxialGreen

open UV.CollarEigenmode UV.ExpandedNeutralRadial UV.RoughCurvature UV.QuarticTrace
open UV.ContinueCollarHSIdentity (radialMeasure radial_measure_eq_open)
local notation "μ" => radialMeasure
local notation "J" => Ioc (0:ℝ) 1
local instance : IsFiniteMeasure radialMeasure := ⟨by simp [radialMeasure,volume_Ioc]⟩
variable {r s d b z w t v : ℝ}

variable {α β : Type} {a : ℝ}


theorem bend_nn (ht : 0<t) : 0≤bendBudget t := by unfold bendBudget;positivity

theorem slope_lip (ht : 0<t) (hr : 0<r) (hs : 0<s) :
    |slope t s-slope t r|≤bendBudget t* |s-r| := by
  simp only [←Real.norm_eq_abs]
  exact Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x hx => (slope_deriv t hx).hasDerivWithinAt) (fun x hx => bend_le ht hx)
    (convex_Ioi (0:ℝ)) hr hs

theorem heat_taylor (ht : 0<t) (hr : 0<r) (hs : 0<s) :
    |psi t s-psi t r-slope t r*(s-r)|≤bendBudget t*(s-r)^2 := by
  let f := fun x => psi t x-slope t r*x
  let g := fun x => slope t x-slope t r
  have hp (x) (hx : x∈uIcc r s) : 0<x := (lt_min hr hs).trans_le hx.1
  have hd (x) (hx : x∈uIcc r s) : HasDerivWithinAt f (g x) (uIcc r s) x := by
    simpa only [f,g,mul_one] using ((psi_deriv t (hp x hx)).sub
      ((hasDerivAt_id' x).const_mul (slope t r))).hasDerivWithinAt (s:=uIcc r s)
  have hb (x) (hx : x∈uIcc r s) : ‖g x‖≤bendBudget t* |s-r| := by
    rw [Real.norm_eq_abs]
    exact (slope_lip ht hr (hp x hx)).trans (mul_le_mul_of_nonneg_left
      (abs_sub_left_of_mem_uIcc hx) (bend_nn ht))
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd hb (convex_Icc _ _)
    (left_mem_uIcc) (right_mem_uIcc)
  rw [Real.norm_eq_abs,Real.norm_eq_abs,mul_assoc,←sq,sq_abs] at h
  convert h using 2
  unfold f
  ring

def H (t b : ℝ) := heat radialFamily t (b^2)

theorem heat_sum (B : Channel b) (ht : 0<t) :
    HasSum (fun i => psi t (B.eigenvalue i)) (H t b) :=
  (channel_trace radialFamily B ht).congr_fun fun i => (heat_entry B ht.le i).symm

theorem eigen_pos (B : Channel b) (i : B.index) : 0<B.eigenvalue i :=
  inv_pos.mp (channel_rate_pos B i)

theorem slope_mass (B : Channel b) (ht : 0<t) :
    Summable (fun i => slope t (B.eigenvalue i)) ∧
    (∑' i,slope t (B.eigenvalue i)) ≤ slopeBudget t*(1/10) := by
  have he (i) := slope_le ht (eigen_pos B i)
  have hm := (spectrum B).mul_left (slopeBudget t)
  have hs := hm.summable.of_nonneg_of_le (fun i => (slope_pos ht (eigen_pos B i)).le) he
  exact ⟨hs,(hasSum_le he hs.hasSum hm).trans
    (mul_le_mul_of_nonneg_left (F_le _) (by unfold slopeBudget;positivity))⟩

end UV.AxialGreen
