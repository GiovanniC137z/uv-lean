import UV.PhotonLimitRealTime

/-! Laplace representation including the endpoint at time zero. Continuity forces any lost mass at the lower end of the unit interval to vanish. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology RealInnerProductSpace ComplexConjugate ENNReal
namespace UV.PhotonLimit

set_option maxHeartbeats 1300000

open ProbabilityTheory
namespace Spectral
variable {F:ℝ→ℝ} {a:ℝ} (h:Hankel F) (p:0≤a)

def lap (μ:Measure ℝ) (t:ℝ):=∫ E,exp (-E*t) ∂μ
def rate (x:UnitRay):= -log (x:ℝ)
def interior: Set UnitRay:={x:UnitRay|0<(x:ℝ)}
theorem open_interior:MeasurableSet interior:=measurableSet_lt measurable_const (by fun_prop)
theorem rate_meas:Measurable rate:=by unfold rate;fun_prop

def rates (ν:Measure UnitRay):=(ν.restrict interior).map rate

theorem rates_pos (ν:Measure UnitRay):∀ᵐ E ∂rates ν,0≤E:=by
  apply ae_map_iff rate_meas.aemeasurable measurableSet_Ici |>.mpr
  filter_upwards with x
  exact neg_nonneg.mpr (Real.log_nonpos x.property.1 x.property.2)

theorem lap_rates (ν:Measure UnitRay) {t:ℝ} (p:0<t):lap (rates ν) t=profile ν t:=by
  rw [lap,rates,integral_map rate_meas.aemeasurable
    (by fun_prop : AEStronglyMeasurable (fun E:ℝ=>exp (-E*t)) _),←integral_indicator open_interior]
  apply integral_congr_ae
  filter_upwards with x
  by_cases e:x∈interior
  · rw [indicator_of_mem e,rate,neg_neg,Real.rpow_def_of_pos e]
  have z:(x:ℝ)=0:=le_antisymm (le_of_not_gt e) x.property.1
  rw [indicator_of_notMem e,z,Real.zero_rpow p.ne']

theorem lap_zero (μ:Measure ℝ) [IsFiniteMeasure μ] (b:∀ᵐ E ∂μ,0≤E):
    Tendsto (fun n=>lap μ (gap n)) atTop (𝓝 (lap μ 0)):=by
  apply tendsto_integral_of_dominated_convergence (fun _=>1)
  · intro n;fun_prop
  · exact integrable_const _
  · intro n
    filter_upwards [b] with E l
    rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr l) (gap_pos n).le
  filter_upwards with E
  exact (gaps.const_mul (-E)).rexp

include h
theorem represent (b:0<F 0) (c:Continuous F):
    ∃ μ:Measure ℝ,IsFiniteMeasure μ ∧ (∀ᵐ E ∂μ,0≤E) ∧ ∀ t:ℝ,0≤t→lap μ t=F t:=by
  obtain ⟨ν,l,_,q⟩:=all_times h b c
  haveI i:IsFiniteMeasure (rates ν):=by unfold rates;infer_instance
  have z (t:ℝ) (p:0<t):lap (rates ν) t=F t:=(lap_rates ν p).trans (q _ p.le)
  refine ⟨_,i,rates_pos ν,fun t d=>?_⟩
  rcases d.eq_or_lt with rfl|p
  · exact tendsto_nhds_unique (lap_zero _ (rates_pos ν))
      (((c.tendsto 0).comp gaps).congr (fun n=>(z _ (gap_pos n)).symm))
  exact z _ p

end Spectral
end UV.PhotonLimit
