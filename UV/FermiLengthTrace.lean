import UV.FermiLengthBound

/-! The uncut mode sum equals the heat integral. Absolute summability
of the original logarithm is proved before separating the windings. -/
noncomputable section
open Set Real MeasureTheory Filter
open scoped Topology
namespace UV.Length

def logTrace (h l m θ : ℝ) := ∑' n, logTerm (l*√(m^2+momSq h θ n))

def heat (h l m θ t : ℝ) := density l t * exp (-m^2*t) * trace h t θ

private lemma base_mul (b p t g e : ℝ) :
    b*p*g*e/t^2 = b*(p/t^2*e*g) := by ring

theorem zero_int {l : ℝ} (hl : 0 < l) (m : ℝ) : IntegrableOn (zeroWinding l m) (Ioi 0) := by
  have hp := (heat_log_integrable hl m).aestronglyMeasurable
  have ht2 : Measurable (fun t : ℝ => (t^2)⁻¹) := (measurable_id.pow_const 2).inv
  have hm : AEStronglyMeasurable (zeroWinding l m) (volume.restrict (Ioi 0)) := by
    rw [show zeroWinding l m = fun t => (density l t * exp (-m^2*t))*(t^2)⁻¹ by
      funext t; exact div_eq_mul_inv _ _]
    exact hp.mul ht2.aestronglyMeasurable
  have h : IntegrableOn (fun t => l/(2*√π)*weight (l^2) m t) (Ioi 0) :=
    (weight_int (sq_pos_of_pos hl) m).const_mul (l/(2*√π))
  refine Integrable.mono' h hm ?_
  filter_upwards [ae_restrict_mem (s:=Ioi (0:ℝ)) measurableSet_Ioi] with t ht
  change 0 < t at ht
  obtain ⟨p,q⟩ := density_bound hl ht
  change ‖density l t*exp (-m^2*t)/t^2‖ ≤ l/(2*√π)*weight (l^2) m t
  rw [norm_of_nonneg (div_nonneg (mul_nonneg p (exp_pos (-m^2*t)).le) (sq_nonneg t)),weight_identity ht]
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right q (exp_pos (-m^2*t)).le)
    (sq_nonneg t)).trans_eq ?_
  exact base_mul (l/(2*√π)) (t^(-(3/2):ℝ)) t (gaussian l t) (exp (-m^2*t))

theorem remainder_int {h l : ℝ} (hh : 0 < h) (hl : 0 < l) (m θ : ℝ) :
    IntegrableOn (remainder h l m θ) (Ioi 0) := by
  have hT : AEStronglyMeasurable (trace h · θ) (volume.restrict (Ioi (0:ℝ))) := by
    refine aestronglyMeasurable_of_tendsto_ae (atTop : Filter (Finset Grid))
      (f:=fun s t => ∑ n ∈ s, exp (-t*momSq h θ n)) (fun _ => ?_) ?_
    · apply Measurable.aestronglyMeasurable
      fun_prop
    filter_upwards [ae_restrict_mem (s:=Ioi (0:ℝ)) measurableSet_Ioi] with t ht
    exact (heat_modes hh ht θ).summable.hasSum
  exact ((error_int hh).const_mul l).mono'
    ((heat_log_integrable hl m).aestronglyMeasurable.mul
      (hT.sub (show Measurable (fun t : ℝ => volumeFactor h/t^2) by fun_prop).aestronglyMeasurable))
    ((ae_restrict_mem measurableSet_Ioi).mono fun _ ht => remainder_bound hh hl ht m θ)

theorem heat_split (h l m θ : ℝ) :
    heat h l m θ = (fun t => volumeFactor h*zeroWinding l m t) + remainder h l m θ := by
  funext t
  simp only [heat,zeroWinding,remainder, Pi.add_apply]
  ring

theorem heat_integrable {h l : ℝ} (hh : 0 < h) (hl : 0 < l) (m θ : ℝ) :
    IntegrableOn (heat h l m θ) (Ioi 0) := by
  rw [heat_split]
  exact ((zero_int hl m).const_mul _).add (remainder_int hh hl m θ)

theorem mom_nonneg (h θ : ℝ) (n : Grid) : 0 ≤ momSq h θ n :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem spectral_trace {h l : ℝ} (hh : 0 < h) (hl : 0 < l) (m θ : ℝ) :
    HasSum (fun n => logTerm (l*√(m^2+momSq h θ n)))
      (∫ t in Ioi (0:ℝ), heat h l m θ t) := by
  let F := fun n t => density l t * exp (-m^2*t) * exp (-t*momSq h θ n)
  have eq (n : Grid) (t : ℝ) :
      F n t = density l t * exp (-(√(m^2+momSq h θ n))^2*t) := by
    dsimp only [F]
    rw [mul_assoc,← exp_add,sq_sqrt (add_nonneg (sq_nonneg _) (mom_nonneg ..))]
    ring_nf
  have HI (n : Grid) : IntegrableOn (F n) (Ioi 0) := by
    simp_rw [funext (eq n)]
    exact heat_log_integrable hl _
  have HE (n : Grid) : (∫ t in Ioi (0:ℝ), F n t) =
      logTerm (l*√(m^2+momSq h θ n)) := by
    simp_rw [eq]
    exact heat_log hl (sqrt_nonneg _)
  have HT := heat_integrable hh hl m θ
  have HS : Summable (fun n => ∫ t in Ioi (0:ℝ), ‖F n t‖) := by
    refine summable_of_sum_le (fun _ => integral_nonneg fun _ => norm_nonneg _)
      (c:=∫ t in Ioi (0:ℝ), heat h l m θ t) (fun s => ?_)
    rw [← integral_finset_sum _ (fun n _ => (HI n).norm)]
    refine integral_mono_ae (integrable_finset_sum s (fun n _ => (HI n).norm)) HT ?_
    filter_upwards [ae_restrict_mem (s:=Ioi (0:ℝ)) measurableSet_Ioi] with t ht
    have h0 := (density_bound hl ht).1
    have hn (n : Grid) : 0 ≤ F n t := by dsimp [F]; positivity
    simp_rw [fun n => norm_of_nonneg (hn n)]
    unfold F heat trace
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left ((heat_modes hh ht θ).summable.sum_le_tsum s
      (fun _ _ => (exp_pos _).le)) (by positivity)
  have H := hasSum_integral_of_summable_integral_norm HI HS
  have e (t : ℝ) : (∑' n, F n t) = heat h l m θ t := by
    unfold F heat trace
    rw [tsum_mul_left]
  simp_rw [e,HE] at H
  exact H

end UV.Length
