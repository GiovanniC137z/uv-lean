import UV.PhotonLimitPascal
import UV.PhotonLimitInterval
import UV.PhotonLimitFactorial

/-! Positive representing measure for each discrete sampling of a bounded reflection-positive time kernel. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology RealInnerProductSpace ComplexConjugate ENNReal
namespace UV.PhotonLimit

set_option maxHeartbeats 1300000

open ProbabilityTheory
namespace Spectral
variable {F:ℝ→ℝ} {a:ℝ} (h:Hankel F) (p:0≤a)

def sample (F:ℝ→ℝ) (a:ℝ) (n:ℕ):=(coins a n F).map (grid n)

instance finite_sample (F:ℝ→ℝ) (a:ℝ) (n:ℕ):IsFiniteMeasure (sample F a n):=by
  unfold sample
  infer_instance

include h p
theorem moments (r:ℕ):
    Tendsto (fun n=>∫ x,(x:ℝ)^r ∂sample F a n) atTop (𝓝 (F (r*a))):=by
  have d:=(diagonal r).mul_const (F (r*a))
  rw [one_mul] at d
  have w:=(small r).mul_const (F 0)
  rw [zero_mul] at w
  refine Metric.tendsto_nhds.mpr fun ε e=>?_
  filter_upwards [eventually_gt_atTop 0,Metric.tendsto_nhds.mp d (ε/2) (by linarith),
    w.eventually (gt_mem_nhds (show 0<ε/2 by linarith))] with n l r₁ r₂
  have z:=norm_integral_le_of_norm_le_const (μ:=coins a n F)
    (f:=fun i=>(grid n i:ℝ)^r-(i.descFactorial r:ℝ)/(n:ℝ)^r)
    (C:=(r:ℝ)^2/n) ((support n).mono fun i b=>by
      rw [←dist_eq_norm,grid_apply l b]
      exact estimate r l b)
  rw [integral_sub (int_coins ..) (int_coins ..),integral_div,descending h p,
    mass_coins h p,←dist_eq_norm,mul_div_right_comm] at z
  rw [sample,integral_map (measurable_of_countable _).aemeasurable
    (by fun_prop : AEStronglyMeasurable (fun x:UnitRay=>(x:ℝ)^r) _)]
  exact (dist_triangle ..).trans_lt ((add_lt_add (z.trans_lt r₂) r₁).trans_le (by linarith))

theorem lattice (b:0<F 0):
    ∃ μ:Measure UnitRay,IsFiniteMeasure μ ∧ μ.real univ=F 0 ∧
      ∀ r:ℕ,(∫ x,(x:ℝ)^r ∂μ)=F (r*a):=by
  obtain ⟨s,v,μ,k,u,t⟩:=on_ray (sample F a) (F 0) b (fun n=>by
    simpa [sample,Measure.real_def,Measure.map_apply (measurable_of_countable _) MeasurableSet.univ]
      using mass_coins h p n)
  exact ⟨μ,k,u,fun r=>tendsto_nhds_unique
    (t ⟨fun x=>(x:ℝ)^r,by fun_prop⟩) ((moments h p r).comp v.tendsto_atTop)⟩

end Spectral
end UV.PhotonLimit
