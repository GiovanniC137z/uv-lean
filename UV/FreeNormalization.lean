import UV.FreeUnique

/-! Identify the normalization and inverse used by the proofs with the manuscript's improper quadrature. -/

noncomputable section
open Real Set Filter MeasureTheory
open scoped ENNReal Topology RealInnerProductSpace
namespace UV.FreeSlope
open UV.FreeSlopeTip WeightedRadialCurvatureSource WeightedRadialCurvature AbsoluteContinuity

variable {C r t u : ℝ}

def reciprocal (C z : ℝ) := 1 / √(z^3/3+C)
def fixed (C : ℝ) := 0<C ∧ IntegrableOn (reciprocal C) (Ioi 0) ∧
  (∫ z in Ioi (0:ℝ),reciprocal C z)=1

theorem density_same : EqOn (density C) (reciprocal C) (Ioi 0) := by
  intro z hz
  rw [density,reciprocal,max_eq_left (le_of_lt hz)]

theorem first_limit (H : normal C) :
    Tendsto (fun t : ℝ => ∫ z in (0:ℝ)..t^2,density C z) atTop (𝓝 1) := by
  have ht : Tendsto (depth C) (𝓝 0) (𝓝 0) := by
    have h : Continuous (depth C) :=
      (intervalIntegral.differentiable_integral_of_continuous (length_cont H.1)).continuous
    simpa [show depth C 0=0 by simp [depth]] using h.tendsto 0
  have hh := (ht.comp tendsto_inv_atTop_zero).const_sub 1
  rw [sub_zero] at hh
  refine hh.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with s hs
  rw [Function.comp_apply,←radius_depth H (inv_pos.mpr hs),radius]
  simp

theorem fixed_of_normal (H : normal C) : fixed C := by
  have ht : Tendsto (fun t : ℝ => t^2) atTop atTop := tendsto_pow_atTop (by norm_num)
  have hl := first_limit H
  have hi : IntegrableOn (density C) (Ioi 0) volume := by
    refine integrableOn_Ioi_of_intervalIntegral_norm_bounded 2 0
      (fun i => ((density_cont H.1).intervalIntegrable 0 (i^2)).1) ht ?_
    filter_upwards [hl.eventually (gt_mem_nhds one_lt_two)] with t he
    simp_rw [Real.norm_eq_abs,abs_of_pos (density_pos H.1 _)]
    exact le_of_lt he
  refine ⟨H.1,hi.congr_fun density_same measurableSet_Ioi,?_⟩
  rw [←setIntegral_congr_fun measurableSet_Ioi density_same]
  exact tendsto_nhds_unique (intervalIntegral_tendsto_integral_Ioi _ hi ht) hl

theorem fixed_unique {D : ℝ} (hc : fixed C) (hd : fixed D) : C=D := by
  suffices ∀ {a b : ℝ}, fixed a → fixed b → ¬a<b by
    exact le_antisymm (not_lt.mp (this hd hc)) (not_lt.mp (this hc hd))
  intro a b ha hb hab
  have hpos (z : ℝ) (hz : z∈Ioi (0:ℝ)) : 0<reciprocal a z-reciprocal b z := by
    have hp := ha.1
    have hz' : 0<z := hz
    exact sub_pos.mpr (one_div_lt_one_div_of_lt (by positivity)
      (Real.sqrt_lt_sqrt (by positivity) (by linarith)))
  have h : 0 < ∫ z in Ioi (0:ℝ),reciprocal a z-reciprocal b z := by
    apply (integral_pos_iff_support_of_nonneg_ae _ (ha.2.1.sub hb.2.1)).mpr
    · refine lt_of_lt_of_le ?_ (measure_mono
        (show Ioi (0:ℝ) ⊆ Function.support (reciprocal a - reciprocal b) from
          fun s hs => (hpos s hs).ne'))
      simp
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
    exact (hpos z hz).le
  rw [integral_sub ha.2.1 hb.2.1,ha.2.2,hb.2.2] at h
  linarith

theorem normalization : ∃! C,fixed C := by
  obtain ⟨a,ha,_⟩ := normalized
  exact ⟨a,fixed_of_normal ha,fun _ h => fixed_unique h (fixed_of_normal ha)⟩

theorem normal_of_fixed (h : fixed C) : normal C := by
  obtain ⟨a,ha,_⟩ := normalized
  rwa [fixed_unique h (fixed_of_normal ha)]

theorem w_quadrature (H : normal C) (hr : r∈Ioc (0:ℝ) 1) :
    (∫ z in Ioi (w C r),reciprocal C z)=r := by
  obtain ⟨u,hu,rfl⟩ := radius_range H hr
  rw [w_radius H.1]
  have hc := fixed_of_normal H
  have hi := hc.2.1
  have he := hc.2.2
  have hi' := hi.mono_set (Ioi_subset_Ioi hu)
  have hsub : Ioc (0:ℝ) u ⊆ Ioi 0 := fun _ h => h.1
  have hh := hi.mono_set hsub
  rw [←Ioc_union_Ioi_eq_Ioi hu,setIntegral_union (show Disjoint (Ioc (0:ℝ) u) (Ioi u) from disjoint_left.mpr fun _ h h' => (not_lt.mpr h.2) h') measurableSet_Ioi hh hi'] at he
  rw [radius,intervalIntegral.integral_of_le hu,
    setIntegral_congr_fun measurableSet_Ioc (density_same.mono hsub)]
  exact eq_sub_of_add_eq' he

end UV.FreeSlope
