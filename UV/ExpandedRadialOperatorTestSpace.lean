import UV.ExpandedRadialOperatorComplexKernel

/-! The actual smooth functions supported in the open radial interval
form a dense subspace of real L²; their complex combinations are dense
in complex L². No density premise is assumed. -/

noncomputable section

open Set MeasureTheory
open UV.CollarEigenmode
open UV.ContinueCollarHSIdentity (radialMeasure radial_measure_eq_open)
open scoped ContDiff InnerProductSpace

namespace UV.ExpandedRadialOperator

private instance : IsFiniteMeasure radialMeasure := ⟨by simp [radialMeasure, Real.volume_Ioc]⟩

def radialTests : Submodule ℝ (ℝ → ℝ) where
  carrier := {u | ContDiff ℝ ∞ u ∧ tsupport u ⊆ Ioo 0 1}
  zero_mem' := ⟨contDiff_const, by simp [tsupport]⟩
  add_mem' := by
    rintro u v ⟨hu, hsu⟩ ⟨hv, hsv⟩
    exact ⟨hu.add hv, tsupport_add.trans (union_subset hsu hsv)⟩
  smul_mem' := by
    rintro a u ⟨hu, hsu⟩
    exact ⟨hu.const_smul a, (tsupport_smul_subset_right (fun _ => a) u).trans hsu⟩

def radialTestEmbedding : radialTests →ₗ[ℝ] RealRadialL2 where
  toFun u := regularRadial u u.property.1.continuous
  map_add' u v := by
    change regularRadial ((u : ℝ → ℝ) + (v : ℝ → ℝ)) _ = _
    apply Lp.ext
    filter_upwards [regularRadial_coe (u + v) (u + v).property.1.continuous,
      regularRadial_coe u u.property.1.continuous,
      regularRadial_coe v v.property.1.continuous,
      Lp.coeFn_add (regularRadial u u.property.1.continuous)
        (regularRadial v v.property.1.continuous)] with r hr hu hv ha
    rw [hr, ha]
    change (u : ℝ → ℝ) r + (v : ℝ → ℝ) r = _
    simp [hu, hv]
  map_smul' a u := by
    change regularRadial (a • (u : ℝ → ℝ)) _ =
      a • regularRadial (u : ℝ → ℝ) _
    apply Lp.ext
    filter_upwards [regularRadial_coe (a • u) (a • u).property.1.continuous,
      regularRadial_coe u u.property.1.continuous,
      Lp.coeFn_smul a (regularRadial u u.property.1.continuous)] with r hr hu hs
    rw [hr, hs]
    change a * (u : ℝ → ℝ) r = _
    simp [hu]

theorem radialTestEmbedding_coe (u : radialTests) :
    ∀ᵐ r ∂radialMeasure, radialTestEmbedding u r = (u : ℝ → ℝ) r :=
  regularRadial_coe u u.property.1.continuous

theorem radialTestRange_orthogonal_eq_bot : (LinearMap.range radialTestEmbedding)ᗮ = ⊥ := by
  apply le_antisymm _ bot_le
  intro f hf
  change f = 0
  have hL1 : Integrable (fun r => f r) radialMeasure := (Lp.memLp f).integrable (by norm_num)
  have htest := (isOpen_Ioo (a := (0 : ℝ)) (b := 1)).ae_eq_zero_of_integral_contDiff_smul_eq_zero
    (hL1.locallyIntegrable.locallyIntegrableOn _)
    (fun u hu _ hs => by
      let t : radialTests := ⟨u, hu, hs⟩
      have h := hf (radialTestEmbedding t) ⟨t, rfl⟩
      rw [L2.inner_def] at h
      refine (integral_congr_ae ?_).trans h
      filter_upwards [radialTestEmbedding_coe t] with r hr
      simp [hr, t, mul_comm])
  have hmem : ∀ᵐ r ∂radialMeasure, r ∈ Ioo (0 : ℝ) 1 := by
    rw [radial_measure_eq_open]
    exact ae_restrict_mem measurableSet_Ioo
  apply Lp.ext
  filter_upwards [htest, hmem, Lp.coeFn_zero ℝ 2 radialMeasure] with r hr hs hz
  exact (hr hs).trans hz.symm

theorem radialTestRange_dense : Dense (Set.range radialTestEmbedding) := by
  change Dense ((LinearMap.range radialTestEmbedding) : Set RealRadialL2)
  apply Submodule.dense_iff_topologicalClosure_eq_top.mpr
  rw [← Submodule.orthogonal_orthogonal_eq_closure, radialTestRange_orthogonal_eq_bot,
    Submodule.bot_orthogonal_eq_top]

def complexRadialTests : Set ComplexRadialL2 :=
  {f | ∃ u v : radialTests,
    f = complexEmbed (radialTestEmbedding u) + Complex.I • complexEmbed (radialTestEmbedding v)}

theorem complexRadialTests_dense : Dense complexRadialTests := by
  intro f
  let F : RealRadialL2 × RealRadialL2 → ComplexRadialL2 :=
    fun p => complexEmbed p.1 + Complex.I • complexEmbed p.2
  have hF : Continuous F :=
    (complexEmbed.continuous.comp continuous_fst).add
      ((complexEmbed.continuous.comp continuous_snd).const_smul Complex.I)
  have hD := radialTestRange_dense.prod radialTestRange_dense
  have h := map_mem_closure hF (hD (realPart f, imagPart f))
    (show MapsTo F ((Set.range radialTestEmbedding) ×ˢ (Set.range radialTestEmbedding))
      complexRadialTests from by
      rintro ⟨a, b⟩ ⟨⟨u, rfl⟩, ⟨v, rfl⟩⟩
      exact ⟨u, v, rfl⟩)
  simpa only [F, complex_decomposition] using h

end UV.ExpandedRadialOperator
