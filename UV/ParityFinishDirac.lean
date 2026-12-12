import UV.ParityFinishHeat

/-! Evaluate the Feynman-parameter cut of a single Dirac phase step
directly. The endpoints are included in the zero-density convention. -/

noncomputable section
open Set Real Filter MeasureTheory MeasureTheory.Measure
open scoped Topology
namespace UV.ParityFinish
variable {m S : ℝ}

def step (m v : ℝ) := if m^2 < v then (1:ℝ) else 0

theorem step_measurable (m : ℝ) : Measurable (step m) :=
  Measurable.ite measurableSet_Ioi measurable_const measurable_const

theorem step_bounds (m v : ℝ) : 0 ≤ step m v ∧ step m v ≤ 1 := by
  unfold step
  split <;> norm_num

theorem step_cut_low (hS : 0 < S) (h : S ≤ 4*m^2) : parityPhaseCut (step m) S = 0 := by
  apply integral_eq_zero_of_ae
  apply ae_of_all
  intro u
  have hu : parityFeynman u * S ≤ m^2 := by
    unfold parityFeynman
    nlinarith [mul_nonneg hS.le (sq_nonneg (2*u-1))]
  simp [step,not_lt.mpr hu]

private theorem window (hS : 0 < S) (h : 4*m^2 ≤ S) :
    let β := √(1-4*m^2/S)
    ∀ u, m^2 < parityFeynman u*S ↔ u ∈ Ioo ((1-β)/2) ((1+β)/2) := by
  intro β u
  have hβ : β^2 = 1-4*m^2/S := sq_sqrt (sub_nonneg.mpr ((div_le_one hS).mpr h))
  have hp : 0 ≤ β := sqrt_nonneg _
  have he : m^2 < parityFeynman u*S ↔ (2*u-1)^2 < β^2 := by
    rw [hβ, lt_sub_comm, div_lt_iff₀ hS]
    unfold parityFeynman
    constructor <;> intro hh <;> linarith
  rw [he,sq_lt_sq,abs_of_nonneg hp,abs_lt,mem_Ioo]
  constructor <;> intro hh <;> constructor <;> linarith [hh.1,hh.2]

theorem feynman_interval (a b : ℝ) (h : a ≤ b) :
    (∫ u in Ioo a b, parityFeynman u) = b^2/2-b^3/3-(a^2/2-a^3/3) := by
  have hd (x : ℝ) : HasDerivAt (fun t : ℝ => t^2/2-t^3/3) (parityFeynman x) x := by
    convert (((hasDerivAt_pow 2 x).div_const 2).sub ((hasDerivAt_pow 3 x).div_const 3)) using 1
    unfold parityFeynman
    norm_num
    ring
  have hc : Continuous parityFeynman := by unfold parityFeynman; fun_prop
  rw [←integral_Ioc_eq_integral_Ioo,←intervalIntegral.integral_of_le h,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x) (hc.intervalIntegrable ..)]

theorem step_cut (m : ℝ) (hS : 0 < S) :
    parityPhaseCut (step m) S = openingWeight (4*m^2/S)/6 := by
  rcases le_total S (4*m^2) with h|h
  · rw [step_cut_low hS h,openingWeight_eq_zero ((one_le_div hS).mpr h),zero_div]
  let β := √(1-4*m^2/S)
  let a := (1-β)/2
  let b := (1+β)/2
  have hb : β ≤ 1 := sqrt_le_one.mpr (sub_le_self _ (by positivity))
  have hp : 0 ≤ β := sqrt_nonneg _
  have he : (fun u => parityFeynman u * step m (parityFeynman u*S)) =
      (Ioo a b).indicator parityFeynman := by
    ext u
    have hi : m^2 < parityFeynman u*S ↔ u ∈ Ioo a b := window hS h u
    by_cases h' : m^2 < parityFeynman u*S
    · simp [step,h',hi.mp h']
    · simp [step,h',mt hi.mpr h']
  have hsub : Ioo a b ⊆ Ioo (0:ℝ) 1 :=
    Ioo_subset_Ioo (by unfold a; linarith) (by unfold b; linarith)
  unfold parityPhaseCut
  rw [he,setIntegral_indicator measurableSet_Ioo,inter_eq_right.mpr hsub,
    feynman_interval a b (by unfold a b;linarith),openingWeight_eq_of_nonneg (by positivity)]
  have hβ : β^2 = 1-4*m^2/S := sq_sqrt (sub_nonneg.mpr ((div_le_one hS).mpr h))
  change b^2/2-b^3/3-(a^2/2-a^3/3) = β*(1+4*m^2/S/2)/6
  unfold a b
  linear_combination (-β/12)*hβ

theorem cut_int (S : ℝ) {f : ℝ → ℝ} (hf : Measurable f) {F : ℝ} (hF : ∀ v, |f v| ≤ F) :
      IntegrableOn (fun u => parityFeynman u * f (parityFeynman u*S)) (Ioo 0 1) := by
    have hm : Measurable (fun u => parityFeynman u * f (parityFeynman u*S)) := by
      unfold parityFeynman
      fun_prop
    apply (integrable_const F (μ:=volume.restrict (Ioo (0:ℝ) 1))).mono'
      hm.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    obtain ⟨h₁,h₂⟩ := parity_feynman_bounds hu
    rw [norm_mul,Real.norm_of_nonneg h₁.le,Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (abs_nonneg _) h₂).trans (hF _)

theorem cut_linear {b c : ℝ → ℝ} (hb : Measurable b) (hc : Measurable c)
    {B C : ℝ} (hB : ∀ v, |b v| ≤ B) (hC : ∀ v, |c v| ≤ C) (d : ℝ) (S : ℝ) :
    parityPhaseCut (fun v => d*b v-c v) S = d * parityPhaseCut b S-parityPhaseCut c S := by
  unfold parityPhaseCut
  rw [←integral_const_mul,←integral_sub ((cut_int S hb hB).const_mul _) (cut_int S hc hC)]
  apply integral_congr_ae
  apply ae_of_all
  intro u
  ring

end UV.ParityFinish
