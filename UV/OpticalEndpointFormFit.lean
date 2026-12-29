import UV.OpticalEndpointFormChart

/-! Two-sided comparison with r⁴ is derived from the tip asymptote and smooth positivity up to the outer endpoint. Values outside the radial interval play no role. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.WilsonForm

set_option maxHeartbeats 1300000

namespace Lowest


variable {f:ℝ→ℝ} {a:ℝ} (c:ContDiffOn ℝ ∞ f (Ioc 0 1))
  (p:∀ r∈Ioc (0:ℝ) 1,0<f r) (o:0<a) (l:Tendsto (fun r=>f r/r^4) (𝓝[>] (0:ℝ)) (𝓝 a))
include c p o l
theorem comparable:∃ A B:ℝ,0<A ∧ 0<B ∧ ∀ r∈interval,A*r^4≤f r ∧ f r≤B*r^4:=by
  obtain ⟨δ,d,k⟩:=Metric.tendsto_nhdsWithin_nhds.mp l (a/2) (half_pos o)
  let t:=min δ 1
  have t₀:0<t:=lt_min d zero_lt_one
  have s:Icc t 1⊆Ioc (0:ℝ) 1:=fun _ h=>⟨t₀.trans_le h.1,h.2⟩
  have h:ContinuousOn (fun r=>f r/r^4) (Icc t 1):=
    (c.continuousOn.mono s).div (continuousOn_id.pow _) (fun _ u=>(pow_pos (s u).1 _).ne')
  have m:(Icc t 1).Nonempty:=nonempty_Icc.mpr (min_le_right ..)
  obtain ⟨x,hx,j⟩:=isCompact_Icc.exists_isMinOn m h
  obtain ⟨y,hy,b⟩:=isCompact_Icc.exists_isMaxOn m h
  refine ⟨min (a/2) (f x/x^4),max (2*a) (f y/y^4),lt_min (half_pos o)
    (div_pos (p x (s hx)) (pow_pos (s hx).1 _)),lt_max_of_lt_left (by positivity),?_⟩
  intro r hr
  rw [←le_div_iff₀ (pow_pos hr.1 _),←div_le_iff₀ (pow_pos hr.1 _)]
  rcases lt_or_ge r t with w|w
  · have v:=k (show r∈Ioi (0:ℝ) from hr.1)
      (by rw [Real.dist_eq,sub_zero,abs_of_pos hr.1];exact w.trans_le (min_le_left ..))
    rw [Real.dist_eq,abs_lt] at v
    exact ⟨(min_le_left ..).trans (by linarith),(show f r/r^4≤2*a by linarith).trans (le_max_left ..)⟩
  exact ⟨(min_le_right ..).trans (j (show r∈Icc t 1 from ⟨w,hr.2.le⟩)),
    (b (show r∈Icc t 1 from ⟨w,hr.2.le⟩)).trans (le_max_right ..)⟩

theorem chart_of_profile:∃ d:Chart,EqOn d.f f interval ∧
    Tendsto (fun r=>d.f r/r^4) (𝓝[>] (0:ℝ)) (𝓝 a):=by
  classical
  obtain ⟨A,B,u,v,b⟩:=comparable c p o l
  let g:=interval.piecewise f (fun _=>0)
  have h:EqOn g f interval:=fun _ hr=>piecewise_eq_of_mem _ _ _ hr
  have q:=c.mono (show interval⊆Ioc (0:ℝ) 1 from Ioo_subset_Ioc_self)
  have m:Measurable g:=q.continuousOn.measurable_piecewise continuousOn_const measurableSet_Ioo
  refine ⟨⟨g,m,q.congr (fun _ hr=>h hr),A,B,u,v,fun r hr=>(b r hr).1.trans_eq (h hr).symm,
    fun r hr=>(h hr).le.trans (b r hr).2⟩,h,l.congr' ?_⟩
  exact (eventually_mem_set.mpr (Ioo_mem_nhdsGT zero_lt_one)).mono fun _ hr=>congrArg (·/_) (h hr).symm

end Lowest

end UV.WilsonForm
