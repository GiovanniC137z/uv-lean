import UV.MovingUniform

/-! Control the true weighted curvature action using one integrable majorant across all three regions. -/

noncomputable section
open Real Set Filter MeasureTheory
open scoped ENNReal Topology RealInnerProductSpace
open UV.WeightedRadial UV.WeightedRadialSource UV.FreeSlopeTip
open UV.WeightedRadialCurvatureSource (SourceFiniteCurvatureProfile)
open UV.CollarEigenmode (RealRadialL2)
open UV.ContinueCollarHSIdentity (radialMeasure)
namespace UV.MovingCollar
variable {f F g ψ η : ℝ → ℝ} {h q E M K c b x r : ℝ}


variable {u χ : ℝ → ℝ} {d : ℝ}


def budget (M c : ℝ) := 4*(144+M^2/c)

theorem action_majorant (D : Switch d u χ) (hh : 0<h) (hd : 2*h<d) (hc : 0<c)
    (h2 : ∀ y∈Ioc (0:ℝ) 1, |deriv (deriv (metric u χ h)) y|≤M)
    (hl : ∀ y∈Icc h 1, c*y^2≤metric u χ h y)
    (hr : r∈Ioc (0:ℝ) 1) :
    deriv (deriv (metric u χ h)) r ^ 2 / metric u χ h r ≤ budget M c / (r+h)^2 := by
  have hr0 := hr.1
  have hc' : 0≤M^2/c := by positivity
  unfold budget
  rcases lt_or_ge r h with hrh|hrh
  · rw [core_cost D hh hd ⟨hr.1,hrh⟩,div_le_div_iff₀ (by positivity) (by positivity)]
    have hsq := pow_le_pow_left₀ (by positivity : 0≤r+h) (show r+h≤2*h by linarith) 2
    linarith only [hsq,mul_nonneg hc' (sq_nonneg h)]
  have h3 := pow_le_pow_left₀ (abs_nonneg _) (h2 r hr) 2
  rw [sq_abs] at h3
  refine le_trans (div_le_div₀ (sq_nonneg M) h3 (show 0<c*r^2 by positivity)
    (hl r ⟨hrh,hr.2⟩)) ?_
  rw [←div_div,div_le_div_iff₀ (by positivity) (by positivity)]
  have hs := pow_le_pow_left₀ (by positivity : 0≤r+h) (show r+h≤2*r by linarith) 2
  linarith only [mul_le_mul_of_nonneg_left hs hc', sq_nonneg r]

theorem action_le (D : Switch d u χ) (hh : 0<h) (hd : 2*h<d) (hc : 0<c)
    (h2 : ∀ y∈Ioc (0:ℝ) 1, |deriv (deriv (metric u χ h)) y|≤M)
    (hl : ∀ y∈Icc h 1, c*y^2≤metric u χ h y) :
    let f := metric u χ h
    IntegrableOn (fun y => deriv (deriv f) y ^ 2 / f y) (Icc (0:ℝ) 1) ∧
    action f (deriv f) ≤ budget M c / h := by
  intro f
  have h0 : 0≤budget M c := by unfold budget; positivity
  obtain ⟨hi,hle⟩ := inverse_area zero_le_one (show (0:ℝ)<0+h by simpa using hh) h0
  rw [intervalIntegral.integral_of_le zero_le_one,zero_add] at hle
  have H : IntegrableOn (fun y => budget M c/(y+h)^2) (Ioc (0:ℝ) 1) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp hi
  have hC := (metric_smooth D h)
  have ha : IntegrableOn (fun y => deriv (deriv f) y ^ 2 / f y) (Ioc (0:ℝ) 1) := by
    refine H.mono' ((((smooth_deriv hC).continuous_deriv le_rfl).pow 2).measurable.div
      hC.continuous.measurable).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) (metric_pos D hh hy).le)]
    exact action_majorant D hh hd hc h2 hl hy
  unfold action UV.WeightedRadialCurvature.curvatureAction IntegrableOn
  rw [Measure.restrict_congr_set Ioc_ae_eq_Icc.symm]
  exact ⟨ha,(setIntegral_mono_on ha H measurableSet_Ioc
    (fun _ => action_majorant D hh hd hc h2 hl)).trans hle⟩

end UV.MovingCollar
