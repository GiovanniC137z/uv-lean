import UV.FreeRadius

/-! The normalized inverse and the positive speed on the whole proper interval. -/

noncomputable section
open Real Set Filter MeasureTheory
open scoped ENNReal Topology RealInnerProductSpace
namespace UV.FreeSlope
open UV.FreeSlopeTip WeightedRadialCurvatureSource WeightedRadialCurvature AbsoluteContinuity

variable {C r t u : ℝ}

theorem radius_range (H : normal C) (hr : r ∈ Ioc (0:ℝ) 1) :
    ∃ u,0 ≤ u ∧ radius C u=r := by
  have hl := (length_cont H.1).integral_hasStrictDerivAt 0 0
  have hv : Tendsto (depth C) (𝓝[>] 0) (𝓝 0) := by
    simpa [depth] using (hl.continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)) (a:=0)))
  obtain ⟨t,ht,hh⟩ := ((show ∀ᶠ t in 𝓝[>] (0:ℝ), 0<t from self_mem_nhdsWithin).and (hv.eventually (gt_mem_nhds hr.1))).exists
  have ht' : 0<t := ht
  have he : r ∈ Icc (radius C (1/t^2)) (radius C 0) := by
    rw [radius_depth H ht',radius_zero]
    exact ⟨hh.le,hr.2⟩
  obtain ⟨u,hu,e⟩ := intermediate_value_Icc' (by positivity)
    (radius_cont H.1).continuousOn he
  exact ⟨u,hu.1,e⟩

theorem w_nonneg (H : normal C) (hr : r∈Ioc (0:ℝ) 1) : 0 ≤ w C r := by
  obtain ⟨u,hu,rfl⟩ := radius_range H hr
  rwa [w_radius H.1]

theorem g_pos (H : normal C) (hr : r∈Ioc (0:ℝ) 1) : 0 < g C r :=
  Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (by have := w_nonneg H hr;positivity) H.1)

theorem g_sq (H : normal C) (hr : r∈Ioc (0:ℝ) 1) : g C r^2=w C r^3/3+C :=
  Real.sq_sqrt (add_nonneg (by have := w_nonneg H hr;positivity) H.1.le)

theorem dw (H : normal C) (hr : r∈Ioc (0:ℝ) 1) : HasDerivAt (w C) (-g C r) r := by
  obtain ⟨u,hu,rfl⟩ := radius_range H hr
  exact w_at H.1 hu

theorem dg (H : normal C) (hr : r∈Ioc (0:ℝ) 1) :
    HasDerivAt (g C) (-(w C r)^2/2) r := by
  have hp := g_pos H hr
  have e : (w C r)^3/3+C ≠ 0 := by rw [←g_sq H hr];positivity
  refine ((((dw H hr).pow 3).div_const 3).add_const C).sqrt e |>.congr_deriv ?_
  change _/(2*g C r)=_
  push_cast
  field_simp

theorem endpoints (H : normal C) : w C 1=0 ∧ g C 1=√C := by
  have he : w C 1=0 := by simpa only [radius_zero] using w_radius H.1 0
  exact ⟨he,by simp [g,he]⟩

theorem at_depth (H : normal C) (ht : 0<t) :
    w C (depth C t)=1/t^2 ∧ g C (depth C t)=speed C t/t^3 := by
  rw [← radius_depth H ht,g,w_radius H.1,speed_in_quadrature _ _ ht]
  exact ⟨rfl,rfl⟩

end UV.FreeSlope
