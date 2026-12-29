import UV.PauliFierzPush

/-! Measurability of probability fields tested on bounded continuous inverse-energy multipliers. Closed rays generate the full Borel sigma algebra. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.PauliFierz

set_option maxHeartbeats 1300000

namespace Spectral

def ramp (a:ℝ) (n:ℕ) (x:ℝ) := max 0 (min 1 (1+n*(a-x)))
theorem ramp_cont (a:ℝ) (n:ℕ):Continuous (ramp a n):=by unfold ramp;fun_prop
theorem ramp_le (a:ℝ) (n:ℕ) (x:ℝ):‖ramp a n x‖≤1:=by
  rw [ramp,Real.norm_of_nonneg (le_max_left ..)]
  exact max_le zero_le_one (min_le_left ..)

theorem ramp_lim (a x:ℝ): Tendsto (fun n=>ramp a n x) atTop
    (𝓝 ((Iic a).indicator (fun _:ℝ=>(1:ℝ)) x)):=by
  by_cases h:x≤a
  · rw [indicator_of_mem (mem_Iic.mpr h)]
    refine tendsto_const_nhds.congr ?_
    intro n
    rw [ramp,min_eq_left (le_add_of_nonneg_right
      (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr h))),max_eq_right zero_le_one]
  rw [indicator_of_notMem (show x∉Iic a from h)]
  have l:0<x-a:=sub_pos.mpr (lt_of_not_ge h)
  apply tendsto_const_nhds.congr'
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (1/(x-a)))] with n hn
  have b:1≤n*(x-a):=(div_le_iff₀ l).mp hn
  rw [ramp,max_eq_left ((min_le_right ..).trans (by linarith))]

theorem ramp_int (a:ℝ) (μ:Measure ℝ) [IsProbabilityMeasure μ]:
    Tendsto (fun n=>∫ q,ramp a n q ∂μ) atTop (𝓝 (μ.real (Iic a))):=by
  have p:=tendsto_integral_of_dominated_convergence (μ:=μ)
    (F:=ramp a) (f:=(Iic a).indicator (fun _:ℝ=>(1:ℝ)))
    (fun _=>1) (fun n=>(ramp_cont a n).aestronglyMeasurable) (integrable_const _)
    (fun n=>.of_forall (ramp_le a n)) (.of_forall (ramp_lim a))
  rwa [integral_indicator measurableSet_Iic,setIntegral_const,smul_eq_mul,mul_one] at p

theorem rays_m {Ω:Type} [MeasurableSpace Ω] (μ:Ω→Measure ℝ) [∀ i,IsProbabilityMeasure (μ i)]
    (h:∀ a n, Measurable fun i=>∫ q,ramp a n q ∂μ i):Measurable μ:=by
  apply Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
    ((borel_eq_generateFrom_Iic ℝ): (inferInstance:MeasurableSpace ℝ)=_) isPiSystem_Iic
  rintro _ ⟨a,rfl⟩
  have b:Measurable fun i=>(μ i).real (Iic a):=measurable_of_tendsto_metrizable
    (h a) (tendsto_pi_nhds.mpr fun i=>ramp_int a (μ i))
  simpa only [measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)] using b.ennreal_ofReal

end Spectral

end UV.PauliFierz
