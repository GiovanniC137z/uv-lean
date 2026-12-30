import UV.MovingCost
import UV.MovingMaximum

/-! Mass in the moving shell from two flux comparisons and normalization, uniformly for all positive energies below the outer trial bound. -/

noncomputable section
open Real Set Filter MeasureTheory
open scoped ENNReal Topology RealInnerProductSpace
open UV.WeightedRadial UV.WeightedRadialSource UV.FreeSlopeTip
open UV.WeightedRadialCurvatureSource (SourceFiniteCurvatureProfile)
open UV.CollarEigenmode (RealRadialL2)
open UV.ContinueCollarHSIdentity (radialMeasure)
namespace UV.MovingCollar
variable {f F g ψ η : ℝ → ℝ} {h q E M K c b x r : ℝ}


theorem shell_mass (hf : Continuous F) (fp : ∀ y : ℝ,0<y→0<F y)
    (hq : 0<q) (hE : 0≤E)
    (hs : Continuous ψ) (hz : ψ 0=0) (ho : ψ 1=0) (hp : ∀ y∈Ioo (0:ℝ) 1,0<ψ y)
    (hn : (∫ y,F y*ψ y^2 ∂radialMeasure)=1)
    (dψ : ∀ y∈Ioo (0:ℝ) 1,HasDerivAt ψ ((F y)⁻¹*η y) y)
    (dη : ∀ y∈Ioo (0:ℝ) 1,HasDerivAt η ((q^2*(F y)⁻¹-E*F y)*ψ y) y)
    (tip : Tendsto (leftSolution F q) (𝓝[>] (0:ℝ)) (𝓝 0))
    (hh : 0<h) (hh1 : 2*h<1) (hm : 0<M) (hc : 0<c)
    (hu : ∀ y∈Ioc (0:ℝ) 1,F y≤M) (hl : ∀ y∈Icc h 1,c*y^2 ≤ F y)
    (hsml : ∀ y∈Ioo (0:ℝ) (2*h), E*(F y)^2<q^2) :
    c/M*h^3*exp (-(2*q/c)/h) ≤ ∫ y in Icc h (2*h), F y * ψ y^2 := by
  have hx : 2*h∈Ioo (0:ℝ) 1 := ⟨by positivity,hh1⟩
  have cmp (y) (hy : y∈Icc (0:ℝ) (2*h)) := tip_max fp hs hz hp dψ dη hx hsml hy
  obtain ⟨p,hp',hmax⟩ := normalized_peak hf hm hu hs ho hp hn hx cmp
  have hp0 : p∈Ioo (0:ℝ) 1 := ⟨hx.1.trans_le hp'.1,hp'.2⟩
  have hsub (y : ℝ) (hy : y∈Icc h (2*h)) :
      c*h^2*(M⁻¹*exp (-(2*q/c)/h)) ≤ F y*ψ y^2 := by
    have hy1 : y∈Icc h 1 := ⟨hy.1,hy.2.trans hh1.le⟩
    have ha := lower_barrier hf fp hq hE hs hz hp dψ dη tip hp0
      (show y∈Ioc (0:ℝ) p from ⟨hh.trans_le hy.1,hy.2.trans hp'.1⟩)
    refine mul_le_mul ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hh.le hy.1 2)
      hc.le).trans (hl _ hy1)) ?_ (by positivity) (fp y (hh.trans_le hy.1)).le
    refine le_trans ?_ (pow_le_pow_left₀ (mul_nonneg (hp p hp0).le (exp_pos _).le) ha 2)
    rw [mul_pow,←exp_nat_mul]
    apply mul_le_mul hmax _ (exp_pos _).le (sq_nonneg _)
    rw [exp_le_exp]
    norm_num
    have H := mul_le_mul_of_nonneg_left (clock_le hf fp hc hh hy1 hl) hq.le
    rw [show -(2*q/c)/h = -2*(q*(c⁻¹/h)) by ring]
    linarith only [H]
  have hcmp := setIntegral_mono_on (μ:=volume) (s:=Icc h (2*h)) (integrableOn_const measure_Icc_lt_top.ne)
    (hf.mul (hs.pow 2)).continuousOn.integrableOn_Icc measurableSet_Icc hsub
  rw [setIntegral_const,Real.volume_real_Icc_of_le (by linarith),smul_eq_mul] at hcmp
  exact le_trans (by apply le_of_eq;ring) hcmp

end UV.MovingCollar
