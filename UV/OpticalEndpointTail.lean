import UV.OpticalEndpointEnergy

/-! A general nonnegative radial potential. Integrability against r dr makes its tip contribution arbitrarily small in the energy norm. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

structure Cost where
  V : ℝ→ℝ
  measurable : Measurable V
  nn : ∀ r,0≤V r
  cont : ContinuousOn V (Ioi 0)
  small : Integrable (fun r => r*V r) radialMeasure

variable (P : Cost)

def tail (K r : ℝ) := r*max (P.V r-K) 0
theorem radial_in : ∀ᵐ r ∂radialMeasure,r∈Ioo (0:ℝ) 1 :=
  radial_measure_eq_open ▸ ae_restrict_mem measurableSet_Ioo

theorem tail_int {K : ℝ} (p : 0≤K) : Integrable (tail P K) radialMeasure := by
  refine P.small.mono' ((measurable_id.mul
    ((P.measurable.sub measurable_const).max measurable_const)).aestronglyMeasurable) ?_
  filter_upwards [radial_in] with r hr
  rw [tail,Real.norm_of_nonneg (mul_nonneg hr.1.le (le_max_right _ _))]
  exact mul_le_mul_of_nonneg_left (max_le (sub_le_self _ p) (P.nn _)) hr.1.le

theorem cut_tail : ∃ K : ℝ,0≤K ∧ 4*exp 1*(∫ r,tail P K r ∂radialMeasure) ≤ 1 := by
  have h : Tendsto (fun n : ℕ => ∫ r,tail P n r ∂radialMeasure) atTop
      (𝓝 (∫ _ : ℝ,(0:ℝ) ∂radialMeasure)) := by
    apply tendsto_integral_of_dominated_convergence (fun r => r*P.V r)
    · exact fun n => (tail_int P (Nat.cast_nonneg n)).aestronglyMeasurable
    · exact P.small
    · intro n
      filter_upwards [radial_in] with r hr
      rw [tail,Real.norm_of_nonneg (mul_nonneg hr.1.le (le_max_right _ _))]
      exact mul_le_mul_of_nonneg_left (max_le (sub_le_self _ (Nat.cast_nonneg _)) (P.nn _)) hr.1.le
    · apply ae_of_all
      intro r
      apply tendsto_const_nhds.congr'
      filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (P.V r))] with n hn
      rw [tail,max_eq_right (sub_nonpos.mpr hn),mul_zero]
  rw [integral_zero] at h
  obtain ⟨n,hn⟩ := ((h.const_mul (4*exp 1)).eventually
    (gt_mem_nhds (show 4*exp 1*0<1 by simp))).exists
  exact ⟨n,Nat.cast_nonneg _,le_of_lt hn⟩

def clipped (N : ℕ) (r : ℝ) := min (P.V r) (N:ℝ)
theorem clip_m (N : ℕ) : Measurable (clipped P N) := P.measurable.min measurable_const
theorem clip_nn (N : ℕ) (r : ℝ) : 0≤clipped P N r := le_min (P.nn _) (by positivity)

theorem exp_step {t x : ℝ} (ht : 0<t) (px : 0≤x) (h : 2*t*x≤1) :
    exp (t*x)^2 ≤ 1+2*t*x*exp 1 := by
  let y := 2*t*x
  have p : 0≤y := by unfold y; positivity
  have e : exp (-y)*exp y=1 := by rw [←exp_add,neg_add_cancel,exp_zero]
  have a := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-y)) (exp_pos y).le
  have b := mul_le_mul_of_nonneg_left (exp_le_exp.mpr h) p
  rw [sq,←exp_add,show t*x+t*x=y by unfold y;ring]
  change exp y ≤ 1+y*exp 1
  change y*exp y≤_ at b
  linarith only [a,e,b]

end UV.OpticalMoment
