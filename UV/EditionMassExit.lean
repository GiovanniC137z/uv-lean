import UV.EditionMass
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import UV.HarmonicExitResolvent

/-! Rank-two exit on the four-dimensional uniform direction.
Use two complementary orthonormal coordinate pairs. Draw the direction
by radially projecting four-dimensional Lebesgue measure in the unit ball. -/
noncomputable section
namespace UV.EditionMass
open MeasureTheory MeasureTheory.Measure Set Real Metric
open scoped ENNReal

abbrev Plane := Carrier 2

def four : Set (Plane × Plane) := {z | ‖z.1‖^2 + ‖z.2‖^2 < 1}

def cone (p : ℝ) : Set (Plane × Plane) :=
  {z | z ∈ four ∧ ‖z.1‖^2 < p*(‖z.1‖^2 + ‖z.2‖^2)}

def law := (volume : Measure Plane).prod (volume : Measure Plane)

private theorem four_finite : law four < ∞ := by
  have hs : four ⊆ (ball 0 1 ×ˢ ball 0 1) := by
    intro z hz
    change ‖z.1‖^2 + ‖z.2‖^2 < 1 at hz
    simp only [mem_prod,mem_ball,dist_zero_right]
    constructor <;> nlinarith [sq_nonneg ‖z.1‖,sq_nonneg ‖z.2‖]
  refine (measure_mono hs).trans_lt ?_
  rw [law,prod_prod]
  exact ENNReal.mul_lt_top measure_ball_lt_top measure_ball_lt_top

private theorem four_pos : 0 < law.real four := by
  apply ENNReal.toReal_pos _ four_finite.ne
  have hs : (ball 0 (1/2) ×ˢ ball 0 (1/2)) ⊆ four := by
    intro z h
    simp only [mem_prod,mem_ball,dist_zero_right] at h
    change ‖z.1‖^2 + ‖z.2‖^2 < 1
    nlinarith [norm_nonneg z.1,norm_nonneg z.2,h.1,h.2]
  have hp := measure_ball_pos (volume : Measure Plane) 0 (by norm_num : (0:ℝ)<1/2)
  exact (lt_of_lt_of_le (by rw [law,prod_prod]; exact ENNReal.mul_pos hp.ne' hp.ne') (measure_mono hs)).ne'

private theorem slices {S : Set (Plane × Plane)} (hs : MeasurableSet S) (hf : S ⊆ four) :
    law.real S = ∫ x : Plane, volume.real {y : Plane | (x,y) ∈ S} := by
  have hi : Integrable (S.indicator (1 : Plane × Plane → ℝ)) law :=
    (integrable_indicator_iff hs).mpr (integrableOn_const (measure_mono hf |>.trans_lt four_finite).ne)
  rw [← integral_indicator_one hs]
  refine (integral_prod _ hi).trans ?_
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  have hm : MeasurableSet {y : Plane | (x,y) ∈ S} := hs.preimage (measurable_const.prodMk measurable_id)
  dsimp only
  rw [← integral_indicator_one hm]
  rfl

private def area (x : Plane) := (1 - ‖x‖^2)⁺ * volume.real (ball (0:Plane) 1)

private theorem disk (r : ℝ) :
    volume.real {y : Plane | ‖y‖^2 < r} = r⁺ * volume.real (ball (0:Plane) 1) := by
  rw [show {y : Plane | ‖y‖^2 < r} = ball 0 (√r) by
    ext y; simp [Real.lt_sqrt (norm_nonneg y)]]
  rw [← volume.addHaar_real_closedBall_eq_addHaar_real_ball,
    volume.addHaar_real_closedBall _ (sqrt_nonneg _),show Module.finrank ℝ Plane = 2 by
      simp [Plane,Carrier]]
  rcases le_total 0 r with h|h
  · rw [sq_sqrt h,posPart_eq_self.mpr h]
  · rw [sqrt_eq_zero_of_nonpos h,posPart_eq_zero.mpr h]; simp

private theorem whole : law.real four = ∫ x, area x := by
  rw [slices (S:=four) (by unfold four; apply measurableSet_lt <;> fun_prop) (Subset.refl _)]
  apply integral_congr_ae
  filter_upwards with x
  rw [show {y : Plane | (x,y) ∈ four} = {y : Plane | ‖y‖^2 < 1 - ‖x‖^2} by
    ext y; simp only [mem_setOf_eq,four]; constructor <;> intro h <;> linarith,disk]
  rfl

private theorem section_cone {p : ℝ} (hp : 0<p) (hp' : p≤1) (x : Plane) :
    volume.real {y : Plane | (x,y) ∈ cone p} = area ((√p)⁻¹ • x) := by
  let t := ‖x‖^2 / p - ‖x‖^2
  have hn : 0 ≤ t := sub_nonneg.mpr (le_div_iff₀ hp |>.mpr (mul_le_of_le_one_right (sq_nonneg _) hp'))
  have hs : {y : Plane | (x,y) ∈ cone p} =
      {y : Plane | ‖y‖^2 < 1 - ‖x‖^2} \ closedBall 0 (√t) := by
    ext y
    simp only [cone,four,mem_setOf_eq,mem_diff,mem_closedBall,dist_zero_right,
      not_le,Real.sqrt_lt hn (norm_nonneg y)]
    unfold t
    rw [sub_lt_iff_lt_add,div_lt_iff₀ hp]
    constructor <;> rintro ⟨h,k⟩ <;> constructor <;> linarith
  rw [hs]
  unfold area
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),mul_pow,inv_pow,sq_sqrt hp.le,
    ← div_eq_inv_mul]
  by_cases h : t < 1 - ‖x‖^2
  · have hr := hn.trans h.le
    rw [measureReal_diff ?_ measurableSet_closedBall ?_, disk,posPart_eq_self.mpr hr,
      volume.addHaar_real_closedBall _ (sqrt_nonneg _),show Module.finrank ℝ Plane = 2 by
        simp [Plane,Carrier],sq_sqrt hn,posPart_eq_self.mpr (by unfold t at h; linarith)]
    · unfold t; ring
    · intro y hy
      simp only [mem_closedBall,dist_zero_right] at hy
      exact lt_of_le_of_lt (by nlinarith [norm_nonneg y,sq_sqrt hn] : ‖y‖^2 ≤ t) h
    · rw [show {y : Plane | ‖y‖^2 < 1 - ‖x‖^2} = ball 0 (√(1-‖x‖^2)) by
        ext y; simp [Real.lt_sqrt (norm_nonneg y)]]
      exact measure_ball_lt_top.ne
  · have hs' : {y : Plane | ‖y‖^2 < 1 - ‖x‖^2} ⊆ closedBall 0 (√t) := by
      intro y hy
      rw [mem_closedBall,dist_zero_right]
      exact ((Real.lt_sqrt (norm_nonneg y)).mpr (lt_of_lt_of_le hy (not_lt.mp h))).le
    rw [diff_eq_empty.mpr hs',posPart_eq_zero.mpr (by unfold t at h; linarith)]
    simp

theorem cone_probability {p : ℝ} (hp : 0<p) (hp' : p≤1) :
    law.real (cone p) = p * law.real four := by
  have hm : MeasurableSet (cone p) := by
    change MeasurableSet (four ∩ {z | ‖z.1‖^2 < p*(‖z.1‖^2 + ‖z.2‖^2)})
    apply MeasurableSet.inter
    · unfold four; apply measurableSet_lt <;> fun_prop
    · apply measurableSet_lt <;> fun_prop
  rw [slices hm (fun _ h => h.1),whole]
  simp_rw [section_cone hp hp']
  rw [Measure.integral_comp_inv_smul_of_nonneg volume area (sqrt_nonneg p),
    show Module.finrank ℝ Plane = 2 by simp [Plane,Carrier],sq_sqrt hp.le,smul_eq_mul]

/-- The disk is still open at ray parameter v exactly when
v² |P₂ω|² < a² for the radially normalized direction ω.
The origin contributes zero volume. -/
def openRay (a v : ℝ) : Set (Plane × Plane) :=
  {z | z ∈ four ∧ v^2 * (‖z.1‖^2 / (‖z.1‖^2 + ‖z.2‖^2)) < a^2}

private theorem origin_ae : ∀ᵐ z ∂law, 0 < ‖z.1‖^2 + ‖z.2‖^2 := by
  have hh : ∀ᵐ z ∂law, z ≠ 0 := by
    rw [ae_iff]
    rw [show {z : Plane × Plane | ¬ z ≠ 0} = {0} by ext; simp]
    unfold law; exact measure_singleton _
  filter_upwards [hh] with z hz
  by_cases h : z.1 = 0
  · have h' : z.2 ≠ 0 := fun hh => hz (Prod.ext h hh)
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) (by positivity)
  · exact add_pos_of_pos_of_nonneg (by positivity) (sq_nonneg _)

theorem exit_probability {a v : ℝ} (ha : 0<a) (hv : 0≤v) :
    law.real (openRay a v) / law.real four = HarmonicExit.weight a v := by
  unfold HarmonicExit.weight
  split
  next h =>
    have he : openRay a v =ᵐ[law] cone 1 := by
      have hd : ∀ᵐ z ∂law, z.2 ≠ 0 := by
        rw [ae_iff]
        change law {z | ¬ z.2 ≠ 0} = 0
        rw [show {z : Plane × Plane | ¬ z.2 ≠ 0} = (univ ×ˢ ({0} : Set Plane)) by ext; simp,
          law,prod_prod,measure_singleton,mul_zero]
      filter_upwards [origin_ae,hd] with z hz hd'
      apply propext

      have hk : ‖z.1‖^2 < ‖z.1‖^2 + ‖z.2‖^2 := lt_add_of_pos_right _ (by positivity)
      have hl : v^2 * (‖z.1‖^2 / (‖z.1‖^2 + ‖z.2‖^2)) < a^2 :=
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hv h 2) (div_nonneg (sq_nonneg _) hz.le)).trans_lt
          (mul_lt_of_lt_one_right (by positivity) ((div_lt_one hz).mpr hk))
      apply and_congr_right
      intro _
      rw [one_mul]
      exact iff_of_true hl hk
    rw [measureReal_congr he,cone_probability zero_lt_one le_rfl,one_mul,div_self four_pos.ne']
  next h =>
    have hp := ha.trans (lt_of_not_ge h)
    have he : openRay a v =ᵐ[law] cone (a^2/v^2) := by
      filter_upwards [origin_ae] with z hz

      apply propext
      apply and_congr_right
      intro _
      field_simp
    rw [measureReal_congr he,cone_probability (by positivity) ((div_le_one (by positivity)).mpr
      (pow_le_pow_left₀ ha.le (lt_of_not_ge h).le 2)),mul_div_cancel_right₀ _ four_pos.ne']
end UV.EditionMass
