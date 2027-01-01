import UV.EditionCutKernel

/-! Differentiate the smoothed threshold form. The boundary vanishes
on both ends of the rescaled interval. -/
noncomputable section
namespace UV.EditionCut
open MeasureTheory Set Real Metric Filter EditionMass
open scoped Topology
variable {R : ℝ} {c d D : ℝ → ℝ → ℝ}
theorem control (hd : ContinuousOn (Function.uncurry d) (triangle R)) {f : ℝ → ℝ}
    (hf : Continuous f) (h1 : ∀ t ∈ Ioo 0 1, ‖f t‖ ≤ 1) :
    (∀ z ∈ triangle R, IntegrableOn (integrand d f z) (Ioo 0 1)) ∧
    ContinuousOn (fun z => ∫ t in Ioo 0 1, integrand d f z t) (triangle R) := by
  obtain ⟨M,hM⟩ := (triCompact R).exists_bound_of_continuousOn hd
  have hmeas (z : ℝ × ℝ) (hz : z ∈ triangle R) :
      AEStronglyMeasurable (integrand d f z) (volume.restrict (Ioo 0 1)) := by
    have hc := hd.comp
      (by fun_prop : Continuous (fun t => (z.2+t*(z.1-z.2),z.2))).continuousOn
      (show MapsTo _ (Ioo 0 1) (triangle R) from fun _ ht => point hz ht)
    exact (((hc.mul hf.continuousOn).aestronglyMeasurable measurableSet_Ioo).mul
      (beta_int.integrable.aestronglyMeasurable))
  have hb (z : ℝ × ℝ) (hz : z ∈ triangle R) (t : ℝ) (ht : t ∈ Ioo 0 1) :
      ‖integrand d f z t‖ ≤ M * ‖beta t‖ := by
    rw [integrand,norm_mul,norm_mul]
    exact mul_le_mul_of_nonneg_right ((mul_le_of_le_one_right (norm_nonneg _) (h1 t ht)).trans
      (hM _ (point hz ht))) (norm_nonneg _)
  have hba (z : ℝ × ℝ) (hz : z ∈ triangle R) :=
    (ae_restrict_mem (μ:=volume) measurableSet_Ioo).mono (hb z hz)
  have hi := beta_int.integrable.norm.const_mul M
  refine ⟨fun z hz => hi.mono' (hmeas z hz) (hba z hz),continuousOn_of_dominated hmeas hba hi ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  exact ((hd.comp (by fun_prop : Continuous
    (fun z : ℝ × ℝ => (z.2+t*(z.1-z.2),z.2))).continuousOn
      (fun _ hz => point hz ht)).mul continuousOn_const).mul continuousOn_const

theorem id_bound (t : ℝ) (ht : t ∈ Ioo 0 1) : ‖id t‖ ≤ 1 := by
  rw [id,Real.norm_of_nonneg ht.1.le]; exact ht.2.le

theorem sq_bound (t : ℝ) (ht : t ∈ Ioo 0 1) : ‖t*t‖ ≤ 1 := by
  rw [norm_mul]
  exact mul_le_one₀ (id_bound t ht) (norm_nonneg _) (id_bound t ht)

theorem weighted_derivative (hd : ContinuousOn (Function.uncurry d) (triangle R))
    (hD : ContinuousOn (Function.uncurry D) (triangle R))
    (h : ∀ v ∈ Icc 0 R, ∀ y ∈ Ioo v R, HasDerivAt (fun z => d z v) (D y v) y)
    (v : ℝ) (hv : v ∈ Icc 0 R) (y : ℝ) (hy : y ∈ Ioo v R) :
    HasDerivAt (fun z => dJ d z v) (∫ t in Ioo 0 1, integrand D (fun u => u*u) (y,v) t) y := by
  have hi := (control hd continuous_id id_bound).1
  have hl := (control hD (f:=fun u => u*u) (by fun_prop) sq_bound).1
  have he (z : ℝ) (hz : z ∈ Ioo v R) : (z,v) ∈ triangle R :=
    ⟨⟨⟨hv.1.trans hz.1.le,hz.2.le⟩,hv⟩,hz.1.le⟩
  obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp isOpen_Ioo y hy
  obtain ⟨M,hM⟩ := (triCompact R).exists_bound_of_continuousOn hD
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F:=fun z => integrand d id (z,v)) (F':=fun z => integrand D (fun u => u*u) (z,v))
    hε ?_ (hi _ (he y hy)) (hl _ (he y hy)).integrable.aestronglyMeasurable ?_
    (beta_int.integrable.norm.const_mul M) ?_).2
  · filter_upwards [isOpen_Ioo.mem_nhds hy] with z hz using
      (hi _ (he z hz)).integrable.aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    intro z hz
    rw [integrand,norm_mul,norm_mul]
    exact mul_le_mul_of_nonneg_right ((mul_le_of_le_one_right (norm_nonneg _) (sq_bound t ht)).trans
      (hM _ (point (he z (hball hz)) ht))) (norm_nonneg _)
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    intro z hz
    have hs := hball hz
    have hp : v+t*(z-v) ∈ Ioo v R :=
      ⟨lt_add_of_pos_right _ (mul_pos ht.1 (sub_pos.mpr hs.1)),
       by linarith [mul_le_of_le_one_left (sub_nonneg.mpr hs.1.le) ht.2.le,hs.2]⟩
    have hh := (h v hv _ hp).comp z
      ((((hasDerivAt_id' z).sub_const v).const_mul t).const_add v)
    simpa [integrand,Function.comp_def,mul_assoc] using (hh.mul_const t).mul_const (beta t)

theorem coeff_cont (hc : ContinuousOn (Function.uncurry c) (triangle R))
    (hd : ContinuousOn (Function.uncurry d) (triangle R)) :
    ContinuousOn (Function.uncurry (coeff c d)) (triangle R) :=
  (hc.div_const _).add ((continuous_fst.sub continuous_snd).continuousOn.mul hd)

theorem deriv_form (hc : ContinuousOn (Function.uncurry c) (triangle R))
    (hd : ContinuousOn (Function.uncurry d) (triangle R))
    (h : ∀ v ∈ Icc 0 R, ∀ y ∈ Ioo v R, HasDerivAt (fun z => c z v) (d y v) y)
    (v : ℝ) (hv : v ∈ Icc 0 R) (y : ℝ) (hy : y ∈ Ioo v R) :
    HasDerivAt (fun z => form c z v) (J (coeff c d) y v) y := by
  have he : (y,v) ∈ triangle R := ⟨⟨⟨hv.1.trans hy.1.le,hy.2.le⟩,hv⟩,hy.1.le⟩
  let g := fun t => √(t*(1-t)) * c (v+t*(y-v)) v
  let f := integrand c id (y,v)
  let q := integrand d (fun u => u*u) (y,v)
  let j := integrand (coeff c d) (fun _ => 1) (y,v)
  let r (t : ℝ) := j t - (f t + (y-v) * q t)
  have hi := (control hc continuous_id id_bound).1 _ he
  have hk := (control hd (by fun_prop : Continuous fun u => u*u) sq_bound).1 _ he
  have hj := (control (coeff_cont hc hd) (f:=fun _ => 1) continuous_const (by simp)).1 _ he
  have hr : IntegrableOn r (Ioo 0 1) :=
    hj.integrable.sub (hi.integrable.add (hk.integrable.const_mul _))
  have hg : ContinuousOn g (Icc 0 1) := by
    have hm : MapsTo (fun t => (v+t*(y-v),v)) (Icc (0:ℝ) 1) (triangle R) := by
      intro t ht
      have hp := mul_nonneg ht.1 (sub_nonneg.mpr hy.1.le)
      have hq := mul_le_of_le_one_left (sub_nonneg.mpr hy.1.le) ht.2
      exact ⟨⟨⟨by dsimp; linarith [hv.1],by dsimp; linarith [hy.2]⟩,hv⟩,le_add_of_nonneg_right hp⟩
    exact (by fun_prop : Continuous (fun t : ℝ => √(t*(1-t)))).continuousOn.mul
      (hc.comp (by fun_prop) hm)
  have hgr : ∀ t ∈ Ioo 0 1, HasDerivAt g (r t) t := by
    intro t ht
    have hpt := sub_pos.mpr ht.2
    have hpt' := ht.1
    have hpt'' := sub_pos.mpr hy.1
    have hp : v+t*(y-v) ∈ Ioo v R :=
      ⟨lt_add_of_pos_right _ (mul_pos ht.1 hpt''),
       by linarith [mul_le_of_le_one_left hpt''.le ht.2.le,hy.2]⟩
    have hh := (h v hv _ hp).comp t
      ((((hasDerivAt_id' t).mul_const (y-v)).const_add v))
    have hs := ((hasDerivAt_id' t).mul ((hasDerivAt_id' t).const_sub 1)).sqrt
      (show t*(1-t) ≠ 0 by positivity)
    apply (hs.mul hh).congr_deriv
    simp only [Function.comp_apply,Pi.mul_apply,r,j,coeff,f,q,integrand,id_eq,beta]
    field_simp
    rw [sq_sqrt (by positivity)]
    ring
  have hz := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hg hgr
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr hr)
  rw [intervalIntegral.integral_of_le zero_le_one,←setIntegral_congr_set Ioo_ae_eq_Ioc,
    show g 1=0 by simp [g],show g 0=0 by simp [g],sub_zero] at hz
  unfold r at hz
  have ia : IntegrableOn (fun t => f t + (y-v)*q t) (Ioo 0 1) :=
    hi.integrable.add (hk.integrable.const_mul (y-v))
  rw [integral_sub (f:=j) hj.integrable ia.integrable,
    integral_add (f:=f) hi.integrable (hk.integrable.const_mul (y-v)),integral_const_mul] at hz
  apply (((hasDerivAt_id' y).sub_const v).mul (weighted_derivative hc hd h v hv y hy)).congr_deriv
  rw [one_mul]
  exact (sub_eq_zero.mp hz).symm

end UV.EditionCut
