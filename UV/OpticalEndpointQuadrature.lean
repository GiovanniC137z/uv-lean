import UV.OpticalEndpointClock

/-! Convergence of every sample sum on a continuous surviving path. No independence or random time regularity is assumed. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

variable {T δ ε : ℝ} {f : ℝ→ℝ}

theorem cell_error (ht : 0<T) (cf : ContinuousOn f (Icc 0 T))
    {n i : ℕ} (hi : i<2^n) (hn : tick T n<δ)
    (u : ∀ x∈Icc 0 T,∀ y∈Icc 0 T,dist x y<δ → dist (f x) (f y)<ε) :
    ‖tick T n*f (instant T n (i+1)) -
      ∫ v in instant T n (i+1)..instant T n i,f v‖ ≤ ε*tick T n := by
  obtain ⟨a,b⟩ := cell ht n hi
  let x := instant T n (i+1)
  let y := instant T n i
  have e : y-x=tick T n := spacing ..
  have c : (∫ _ in x..y,f x)=tick T n*f x := by rw [intervalIntegral.integral_const,e,smul_eq_mul]
  rw [←c,←intervalIntegral.integral_sub (intervalIntegrable_const)
    ((cf.mono b).intervalIntegrable_of_Icc a)]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const ?_).trans_eq
    (congrArg (ε * ·) ((abs_of_nonneg (sub_nonneg.mpr a)).trans e))
  intro v hv
  rw [uIoc_of_le a] at hv
  have d : dist x v<δ := by
    rw [dist_comm,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hv.1.le)]
    exact (sub_le_sub hv.2 (le_refl x)).trans_lt (e.trans_lt hn)
  rw [←dist_eq_norm]
  exact (u _ (b (left_mem_Icc.mpr a)) _ (b (Ioc_subset_Icc_self hv)) d).le

theorem quad_limit (ht : 0<T) (cf : ContinuousOn f (Icc 0 T)) :
    Tendsto (evaluate T f) atTop (𝓝 (∫ v in (0:ℝ)..T,f v)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let c := ε/(2*T)
  have pc : 0<c := by unfold c; positivity
  obtain ⟨δ,hδ,u⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous cf) c pc
  filter_upwards [(tick_zero T).eventually (gt_mem_nhds hδ)] with n hn
  rw [dist_eq_norm,split_integral ht cf n,evaluate,←Finset.sum_sub_distrib]
  apply lt_of_le_of_lt (norm_sum_le ..)
  refine lt_of_le_of_lt (Finset.sum_le_sum (fun i hi =>
    cell_error ht cf (Finset.mem_range.mp hi) hn (fun x hx y hy => u x hx y hy))) ?_
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  have e : ((2^n:ℕ):ℝ)*(c*tick T n)=ε/2 := by
    dsimp only [c,tick]
    push_cast
    field_simp
  rw [e]
  exact half_lt_self hε

end UV.OpticalMoment
