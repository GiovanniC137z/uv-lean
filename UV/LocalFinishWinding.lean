import UV.LocalFinishLaws
import UV.Subordination

/-! The endpoint tail of a nonzero winding. We start from the printed
proper-time integral. The variable w is the absolute winding number. -/
noncomputable section
namespace UV.LocalLaws
open MeasureTheory Set Real Filter
open scoped ENNReal Topology

def wound (m L w X : ℝ) :=
  L/(2*π^2*√(4*π))*∫ u in (0:ℝ)..1, u*(1-u)*
    ∫ t in Ioi (0:ℝ),t^(-(3:ℝ)/2)*exp (-(t*(m^2+u*(1-u)*X))-L^2*w^2/(4*t))

theorem wound_time {D A : ℝ} (hd : 0<D) (ha : 0≤A) :
    (∫ t in Ioi (0:ℝ),t^(-(3:ℝ)/2)*exp (-(t*A)-D^2/(4*t))) =
      2*√π/D*exp (-(D*√A)) := by
  let f := fun t : ℝ => t^(-(3:ℝ)/2)*exp (-(t*A)-D^2/(4*t))
  have h : (∫ t in Ioi (0:ℝ), f (D^2*t)) = ∫ t in Ioi (0:ℝ), (D^3)⁻¹ *
      oqedDensityCore (D*√A) t := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    have ht' : 0<t := ht
    dsimp only [f,oqedDensityCore]
    rw [mul_rpow (by positivity) ht'.le,←Real.rpow_natCast_mul hd.le,
      show ((2:ℕ):ℝ)*(-(3:ℝ)/2)= -3 by norm_num]
    norm_num
    rw [mul_pow,Real.sq_sqrt ha,mul_assoc]
    congr 2
    field_simp
  rw [integral_comp_mul_left_Ioi _ _ (by positivity),mul_zero,smul_eq_mul,
    integral_const_mul, oqedDensityCore_integral (by positivity)] at h
  apply mul_left_cancel₀ (show (D^2)⁻¹≠0 by positivity)
  rw [show (∫ t in Ioi (0:ℝ),t^(-(3:ℝ)/2)*exp (-(t*A)-D^2/(4*t))) = ∫ t in Ioi (0:ℝ),f t from rfl,h]
  field_simp

def woundLine (m d X u : ℝ) := u*(1-u)*exp (-(d*√(m^2+u*(1-u)*X)))

theorem wound_fraction (m : ℝ) {L w X : ℝ} (hl : 0<L) (hw : 0<w) (hx : 0<X) :
    wound m L w X = 1/(π^2*w)*(∫ u in (0:ℝ)..(1/2:ℝ), woundLine m (L*w) X u) := by
  let f := woundLine m (L*w) X
  have cf : Continuous f := by unfold f woundLine; fun_prop
  have he : (∫ u in (1/2:ℝ)..1,f u) = ∫ u in (0:ℝ)..(1/2:ℝ),f u := by
    have h := intervalIntegral.integral_comp_sub_left (a:=0) (b:=1/2) f 1
    rw [sub_zero,show (1:ℝ)-1/2=1/2 by norm_num] at h
    rw [←h]
    apply intervalIntegral.integral_congr
    intro u _
    unfold f woundLine
    simp only [sub_sub_cancel]
    ring_nf
  have frac : (∫ u in (0:ℝ)..1,f u) = 2*∫ u in (0:ℝ)..(1/2:ℝ),f u := by
    rw [←intervalIntegral.integral_add_adjacent_intervals (b:=1/2)
      (cf.intervalIntegrable _ _) (cf.intervalIntegrable _ _),he,two_mul]
  unfold wound
  trans L/(2*π^2*√(4*π)) * ∫ u in (0:ℝ)..1, 2*√π/(L*w)*f u
  · congr 1
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le zero_le_one] at hu
    have h := mul_nonneg (mul_nonneg hu.1 (sub_nonneg.mpr hu.2)) hx.le
    dsimp only [f,woundLine]
    rw [←mul_pow,wound_time (mul_pos hl hw) (add_nonneg (sq_nonneg _) h)]
    ring
  rw [intervalIntegral.integral_const_mul,frac,sqrt_mul (by norm_num : (0:ℝ)≤4)]
  norm_num
  field_simp
  rfl

def edgeWeight (m d X y : ℝ) :=
  (Ioc (0:ℝ) (X/2)).indicator
    (fun y => y*(1-y/X)*exp (-(d*√(m^2+y*(1-y/X))))) y
def edgeLimit (m d y : ℝ) := y*exp (-(d*√(m^2+y)))

theorem wound_scaled (m : ℝ) {L w X : ℝ} (hl : 0<L) (hw : 0<w) (hx : 0<X) :
    X^2*wound m L w X=1/(π^2*w)*∫ y in Ioi (0:ℝ),edgeWeight m (L*w) X y := by
  rw [wound_fraction m hl hw hx]
  unfold edgeWeight
  rw [integral_indicator measurableSet_Ioc,Measure.restrict_restrict measurableSet_Ioc,
    inter_eq_left.mpr Ioc_subset_Ioi_self,←intervalIntegral.integral_of_le (by positivity)]
  have h := intervalIntegral.integral_comp_div (a:=0) (b:=X/2) (woundLine m (L*w) X) hx.ne'
  rw [zero_div,show X/2/X=1/2 by field_simp,smul_eq_mul] at h
  have e : (fun y => y*(1-y/X)*exp (-(L*w*√(m^2+y*(1-y/X))))) =
      fun y => X*woundLine m (L*w) X (y/X) := by
    funext y
    unfold woundLine
    rw [show y/X*(1-y/X)*X=y*(1-y/X) by field_simp]
    ring_nf
    field_simp
  rw [e,intervalIntegral.integral_const_mul,h]
  ring

private theorem major (d : ℝ) (hd : 0<d) :
    IntegrableOn (fun y : ℝ => y*exp (-(d/2*√y))) (Ioi 0) := by
  by_contra h
  have e := integral_rpow_mul_exp_neg_mul_rpow (p:=1/2) (q:=1) (b:=d/2)
    (by norm_num) (by norm_num) (by positivity)
  rw [show (1+1)/(1/2:ℝ)=4 by norm_num] at e
  have hg := Gamma_pos_of_pos (by norm_num : (0:ℝ)<4)
  simp only [Real.rpow_one,←sqrt_eq_rpow,neg_mul,integral_undef h] at e
  exact (show 0<(d/2)^(-((1:ℝ)+1)/(1/2)) * (1/(1/2:ℝ)) * Gamma 4 by positivity).ne e

private theorem edge_scalar (m d y b : ℝ) (hd : 0<d) (hy : 0<y) (hb : b ∈ Icc (1/2:ℝ) 1) :
    ‖y*b*exp (-(d*√(m^2+y*b)))‖ ≤ y*exp (-(d/2*√y)) := by
  have h0 : 0≤b := by linarith [hb.1]
  rw [norm_of_nonneg (by positivity)]
  refine mul_le_mul (mul_le_of_le_one_right hy.le hb.2) (exp_le_exp.mpr ?_)
    (exp_pos _).le hy.le
  have h1 : √y/2 ≤ √(m^2+y*b) := by
    rw [le_sqrt (by positivity) (by positivity)]
    rw [div_pow,sq_sqrt hy.le]
    nlinarith [hb.1]
  nlinarith [mul_le_mul_of_nonneg_left h1 hd.le]

/-- Both endpoint layers contribute to the inverse-square tail. -/
theorem wound_tail (m : ℝ) {L w : ℝ} (hl : 0<L) (hw : 0<w) :
    let c := 1/(π^2*w)*∫ y in Ioi (0:ℝ),edgeLimit m (L*w) y
    0<c ∧ Tendsto (fun X => X^2*wound m L w X) atTop (𝓝 c) := by
  intro c
  let d := L*w
  have hd := mul_pos hl hw
  have hi := major d hd
  have hp : ∀ᵐ y ∂volume.restrict (Ioi (0:ℝ)), 0<edgeLimit m d y := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    exact mul_pos hy (exp_pos _)
  have hint : IntegrableOn (edgeLimit m d) (Ioi 0) := by
    apply hi.mono' (by unfold edgeLimit; fun_prop)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    simpa [edgeLimit] using edge_scalar m d y 1 hd hy (by constructor <;> norm_num)
  constructor
  · apply mul_pos (by positivity)
    apply (integral_pos_iff_support_of_nonneg_ae (hp.mono (fun _ h => h.le)) hint).mpr
    rw [Measure.restrict_apply' measurableSet_Ioi]
    apply lt_of_lt_of_le (show 0<volume (Ioc (0:ℝ) 1) by simp)
    apply measure_mono
    exact fun y h => ⟨(mul_pos h.1 (exp_pos _)).ne',h.1⟩
  have ht : Tendsto (fun X => ∫ y in Ioi (0:ℝ),edgeWeight m d X y) atTop
      (𝓝 (∫ y in Ioi (0:ℝ),edgeLimit m d y)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun y => y*exp (-(d/2*√y)))
      _ _ hi
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
      have h0 : Tendsto (fun X : ℝ => 1-y/X) atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds (x:=(1:ℝ))).sub
          ((tendsto_const_nhds (x:=y)).div_atTop tendsto_id)
      have h1 : Continuous (fun b : ℝ => y*b*exp (-(d*√(m^2+y*b)))) := by fun_prop
      have h2 := (h1.tendsto 1).comp h0
      simp only [mul_one] at h2
      apply h2.congr'
      filter_upwards [eventually_ge_atTop (2*y)] with X hx
      rw [edgeWeight,indicator_of_mem (show y∈Ioc (0:ℝ) (X/2) from ⟨hy,by linarith⟩)]
      rfl
    · exact .of_forall fun X => Measurable.aestronglyMeasurable
        (Measurable.indicator (by fun_prop) measurableSet_Ioc)
    filter_upwards [eventually_gt_atTop (0:ℝ)] with X hx
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    have hy' : 0<y := hy
    unfold edgeWeight
    by_cases hb : y∈Ioc (0:ℝ) (X/2)
    · rw [indicator_of_mem hb]
      apply edge_scalar m d y _ hd hy
      exact ⟨by linarith [(div_le_iff₀ hx).2 (show y≤1/2*X by linarith [hb.2])],
        sub_le_self _ (by positivity)⟩
    rw [indicator_of_notMem hb,norm_zero]
    positivity
  apply (ht.const_mul (1/(π^2*w))).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with X hx
  exact (wound_scaled m hl hw hx).symm

end UV.LocalLaws
