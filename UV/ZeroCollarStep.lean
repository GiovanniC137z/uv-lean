import UV.ZeroCollarSlope

/-! Bound both displaced angular increments between the same adjacent secants. The leading drops telescope and the remaining errors are summable. -/

noncomputable section
open Real Set Filter MeasureTheory UV.CollarEigenmode
open UV.ContinueCollarHSIdentity (radialMeasure radial_measure_eq_open)
open scoped NNReal Topology InnerProductSpace
namespace UV.QuarticTrace

set_option maxHeartbeats 1200000

variable {F : ℝ → ℝ} {u v w p q y a j : ℝ}

theorem Bend.right_step (h : Bend F) (hu : 0≤u) (hv : u<v) (hw : v<w)
    (hp : F u-F v=(v-u)*p) (hq : F v-F w=(w-v)*q)
    (hy : v≤y) (hy' : y≤w) :
    (y-v)*q ≤ F v-F y ∧ F v-F y ≤ (y-v)*p := by
  constructor
  · have he := Bend.secants h (hu.trans hv.le) hy hy'
    apply le_of_mul_le_mul_left _ (sub_pos.mpr hw)
    linear_combination he - (y-v)*hq
  have he := Bend.secants h hu hv.le hy
  rw [hp] at he
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hv)
  exact he.trans_eq (by ring)

theorem Bend.left_step (h : Bend F) (hu : 0≤u) (hv : u<v) (hw : v<w)
    (hp : F u-F v=(v-u)*p) (hq : F v-F w=(w-v)*q)
    (hy : u≤y) (hy' : y≤v) :
    (v-y)*q ≤ F y-F v ∧ F y-F v ≤ (v-y)*p := by
  constructor
  · have he := Bend.secants h (hu.trans hy) hy' hw.le
    rw [hq] at he
    apply le_of_mul_le_mul_left _ (sub_pos.mpr hw)
    exact le_trans (le_of_eq (by ring)) he
  have he := Bend.secants h hu hy hy'
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hv)
  linear_combination he + (v-y)*hp

def paired (F : ℝ → ℝ) (a j : ℝ) :=
  (F (j^2)-F ((j+a)^2))-(F ((j-a)^2)-F (j^2))

theorem pair_bound (h : Control F) (ha : 0≤a) (hb : a≤1) (hj : 1≤j) :
    |paired F a j| ≤ a*gap F (j-1)-a*gap F j+2*(slope F (j-1)+slope F j) := by
  have hj' : 0≤j-1 := by linarith
  have hj₀ : 0≤j := by linarith
  have hp := slope_nn h hj'
  have hq := slope_nn h hj₀
  have h₁ : (j-1)^2<j^2 := by nlinarith
  have h₂ : j^2<(j+1)^2 := by nlinarith
  have h₃ : F ((j-1)^2)-F (j^2)=(j^2-(j-1)^2)*slope F (j-1) := by
    rw [show j^2-(j-1)^2=2*(j-1)+1 by ring,slope_id F hj',gap,sub_add_cancel]
  have h₄ : F (j^2)-F ((j+1)^2)=((j+1)^2-j^2)*slope F j := by
    rw [show (j+1)^2-j^2=2*j+1 by ring,slope_id F hj₀,gap]
  obtain ⟨hr,hR⟩ := Bend.right_step h.bend (sq_nonneg _) h₁ h₂ h₃ h₄
    (y:=(j+a)^2) (by gcongr <;> linarith) (by gcongr <;> linarith)
  obtain ⟨hl,hL⟩ := Bend.left_step h.bend (sq_nonneg _) h₁ h₂ h₃ h₄
    (y:=(j-a)^2) (by gcongr <;> linarith) (by gcongr <;> linarith)
  rw [←slope_id F hj',←slope_id F hj₀,paired,abs_le]
  have hA : 0≤2-a^2-a := by nlinarith
  have hB : 0≤2+a^2-a := by nlinarith
  constructor
  · linarith only [hr,hL,mul_nonneg hB hp,mul_nonneg hB hq]
  linarith only [hl,hR,mul_nonneg hA hp,mul_nonneg hA hq]

end UV.QuarticTrace