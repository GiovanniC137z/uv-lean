import UV.SewnOverlapGaussian

/-! Elementary derivative tests and a parabolic maximum principle for the oscillator on the full Euclidean carrier. -/

noncomputable section
open Real Set Filter MeasureTheory
open scoped ENNReal Topology RealInnerProductSpace
namespace UV.CoherentVisit
open UV.SewnOverlap
variable {n h : ℕ} {w T : ℝ}



theorem spatial_test {f g : ℝ → ℝ} {D : ℝ} (df : ∀ h, HasDerivAt f (g h) h)
    (dg : HasDerivAt g D 0) (m : ∀ h, f h ≤ f 0) : D ≤ 0 := by
  have hf : IsLocalMax f 0 := Eventually.of_forall m
  have hz := hf.hasDerivAt_eq_zero (df 0)
  by_contra! h
  have hg : ∀ᶠ t in 𝓝[>] (0:ℝ), 0<g t := by
    filter_upwards [dg.tendsto_slope_zero_right.eventually (lt_mem_nhds h),
      self_mem_nhdsWithin] with t ht ht'
    have ht' : 0<t := ht'
    simp only [zero_add,hz,sub_zero,smul_eq_mul] at ht
    exact pos_of_mul_pos_right ht (by positivity)
  obtain ⟨b,hb,h'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hg
  obtain ⟨c,hc,he⟩ := exists_hasDerivAt_eq_slope f g hb
    (fun x _ => (df x).continuousAt.continuousWithinAt) (fun x _ => df x)
  exact (not_lt.mpr (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (m b))
    (sub_nonneg.mpr hb.le))) (he ▸ (show 0<g c from h' hc))

theorem time_test {f : ℝ → ℝ} {t v : ℝ} (ht : 0<t) (df : HasDerivAt f v t)
    (m : ∀ s ∈ Icc 0 t, f s ≤ f t) : 0≤v := by
  have hd : HasDerivAt (fun u => f (t-u)) (-v) (0:ℝ) := by
    have d' : HasDerivAt f v (t-0) := by simpa
    have h := d'.comp (0:ℝ) ((hasDerivAt_id' (0:ℝ)).const_sub t)
    simpa using h
  have h : -v≤0 := by
    apply le_of_tendsto hd.tendsto_slope_zero_right
    filter_upwards [Ioo_mem_nhdsGT ht] with u hu
    simp only [zero_add,sub_zero,smul_eq_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hu.1.le)
      (sub_nonpos.mpr (m _ ⟨sub_nonneg.mpr hu.2.le,sub_le_self _ hu.1.le⟩))
  linarith

def axis (i : Fin n) := EuclideanSpace.single i (1:ℝ)

def Solution (w : ℝ) (f : ℝ → Space n → ℂ) : Prop :=
  ContinuousOn (Function.uncurry f) (Ici 0 ×ˢ univ) ∧
  (∀ T : ℝ, ∀ ε : ℝ, 0<ε → ∃ R : ℝ, ∀ t ∈ Icc 0 T, ∀ x : Space n, R≤‖x‖ → ‖f t x‖≤ε) ∧
  ∀ t : ℝ, 0<t → ∀ x : Space n, ∃ (g : Fin n → ℝ → ℂ) (D : Fin n → ℂ),
    (∀ i s, HasDerivAt (fun y => f t (x+y • axis i)) (g i s) s) ∧
    (∀ i, HasDerivAt (g i) (D i) 0) ∧
    HasDerivAt (fun y => f y x)
      ((2:ℝ)⁻¹ • (∑ i,D i) - (w^2*‖x‖^2/2:ℝ) • f t x) t

theorem proj_deriv {f : ℝ → ℂ} {d : ℂ} {x : ℝ} (hf : HasDerivAt f d x)
    (L : ℂ →L[ℝ] ℝ) : HasDerivAt (fun z => L (f z)) (L d) x := by
  simpa using (hasDerivAt_const x L).clm_apply hf

end UV.CoherentVisit
