import UV.ZeroCollarModes

/-! An elementary comparison on the squared angular axis. Uniform estimates on individual shifts cannot be summed over all angular modes. The secants retain the cancellation between opposite shifts. -/

noncomputable section
open Real Set Filter MeasureTheory UV.CollarEigenmode
open UV.ContinueCollarHSIdentity (radialMeasure radial_measure_eq_open)
open scoped NNReal Topology InnerProductSpace
namespace UV.QuarticTrace

set_option maxHeartbeats 1200000

def Bend (F : ℝ → ℝ) :=
  ∀ {x y a b : ℝ},0≤x → 0≤y → 0<a → 0<b → a+b=1 → F (a*x+b*y) ≤ a*F x+b*F y

structure Control (F : ℝ → ℝ) : Prop where
  decrease : ∀ {x y},0≤x → x≤y → F y≤F x
  bend : Bend F
  deficit : ∀ j : ℝ,1≤j → F 0-F (j^2)≤20*√j

variable {F : ℝ → ℝ} {u v w : ℝ}

theorem Bend.secants (h : Bend F) (hu : 0≤u) (hv : u≤v) (hw : v≤w) :
    (v-u)*(F v-F w)≤(w-v)*(F u-F v) := by
  rcases hv.eq_or_lt with rfl|h₁
  · simp
  rcases hw.eq_or_lt with rfl|h₂
  · simp
  have hp : 0<w-u := sub_pos.mpr (h₁.trans h₂)
  have ha : 0<(w-v)/(w-u) := div_pos (sub_pos.mpr h₂) hp
  have hb : 0<(v-u)/(w-u) := div_pos (sub_pos.mpr h₁) hp
  have he := h hu (hu.trans (hv.trans hw)) ha hb (by field_simp;ring)
  rw [show (w-v)/(w-u)*u+(v-u)/(w-u)*w=v by field_simp;ring] at he
  have hm := mul_le_mul_of_nonneg_left he hp.le
  rw [mul_add,←mul_assoc,←mul_assoc (w-u),mul_div_cancel₀ _ hp.ne',
    mul_div_cancel₀ _ hp.ne'] at hm
  linarith only [hm]

def gap (F : ℝ → ℝ) (j : ℝ) := F (j^2)-F ((j+1)^2)
def slope (F : ℝ → ℝ) (j : ℝ) := gap F j/(2*j+1)

theorem gap_nn (h : Control F) {j : ℝ} (hj : 0≤j) : 0≤gap F j :=
  sub_nonneg.mpr (h.decrease (sq_nonneg _) (by nlinarith))

theorem slope_nn (h : Control F) {j : ℝ} (hj : 0≤j) : 0≤slope F j :=
  div_nonneg (gap_nn h hj) (by linarith)

theorem slope_id (F : ℝ → ℝ) {j : ℝ} (hj : 0≤j) :
    (2*j+1)*slope F j=gap F j := by
  unfold slope
  field_simp

theorem slope_major (h : Control F) {j : ℝ} (hj : 1≤j) :
    j^2*slope F j ≤ 20*√j := by
  have hp : 0<j := zero_lt_one.trans_le hj
  have he := Bend.secants h.bend (u:=0) le_rfl (v:=j^2) (w:=(j+1)^2) (sq_nonneg _) (by nlinarith)
  rw [sub_zero,show (j+1)^2-j^2=2*j+1 by ring] at he
  apply le_trans _ (h.deficit j hj)
  unfold slope gap
  rw [←mul_div_assoc,div_le_iff₀ (by positivity : 0<2*j+1),mul_comm _ (2*j+1)]
  exact he

end UV.QuarticTrace