import UV.EditionMassVolterra
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

noncomputable section
namespace UV.EditionMass
open MeasureTheory Set Real Metric Filter
open scoped Topology
variable {R : ℝ} {d D : ℝ → ℝ → ℝ}

def beta (t : ℝ) := (√(t*(1-t)))⁻¹

private theorem beta_int : IntegrableOn beta (Ioo 0 1) := by
  have hi := Complex.betaIntegral_convergent (u:=1/2) (v:=1/2) (by norm_num) (by norm_num)
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at hi
  apply (IntegrableOn.mono_set hi.norm Ioo_subset_Ioc_self).congr
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  have hx' := sub_pos.mpr hx.2
  dsimp only [beta]
  rw [norm_mul,←Complex.ofReal_one,←Complex.ofReal_sub,
    Complex.norm_cpow_eq_rpow_re_of_pos hx.1,Complex.norm_cpow_eq_rpow_re_of_pos hx',
    Real.sqrt_eq_rpow,← Real.rpow_neg (mul_nonneg hx.1.le hx'.le),Real.mul_rpow hx.1.le hx'.le]
  norm_num

private theorem triCompact (R : ℝ) : IsCompact (triangle R) :=
  (isCompact_Icc.prod isCompact_Icc).inter_right (isClosed_le continuous_snd continuous_fst)

private theorem point {x v t : ℝ} (h : (x,v) ∈ triangle R) (ht : t ∈ Ioo 0 1) :
    (v+t*(x-v),v) ∈ triangle R := by
  have h₁ : 0 ≤ t*(x-v) := mul_nonneg ht.1.le (sub_nonneg.mpr h.2)
  have h₂ := mul_le_of_le_one_left (sub_nonneg.mpr (show v≤x from h.2)) ht.2.le
  exact ⟨⟨⟨by linarith [h.1.2.1], by linarith [h.1.1.2]⟩,h.1.2⟩,le_add_of_nonneg_right h₁⟩

def integrand (g : ℝ → ℝ → ℝ) (f : ℝ → ℝ) (z : ℝ × ℝ) (t : ℝ) :=
  g (z.2+t*(z.1-z.2)) z.2 * f t * beta t

private theorem control (hd : ContinuousOn (Function.uncurry d) (triangle R)) {f : ℝ → ℝ}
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

def J (g : ℝ → ℝ → ℝ) (x v : ℝ) :=
  ∫ t in Ioo 0 1, integrand g (fun _ => 1) (x,v) t

def dJ (g : ℝ → ℝ → ℝ) (x v : ℝ) :=
  ∫ t in Ioo 0 1, integrand g id (x,v) t

private theorem id_bound (t : ℝ) (ht : t ∈ Ioo 0 1) : ‖id t‖ ≤ 1 := by
  rw [id,Real.norm_of_nonneg ht.1.le]; exact ht.2.le

theorem abel_derivative (hd : ContinuousOn (Function.uncurry d) (triangle R))
    (hD : ContinuousOn (Function.uncurry D) (triangle R))
    (h : ∀ v ∈ Icc 0 R, ∀ y ∈ Ioo v R, HasDerivAt (fun z => d z v) (D y v) y)
    (v : ℝ) (hv : v ∈ Icc 0 R) (y : ℝ) (hy : y ∈ Ioo v R) :
    HasDerivAt (fun z => J d z v) (dJ D y v) y := by
  have hi := (control hd (f:=fun _ => 1) continuous_const (by simp)).1
  have hl := (control hD continuous_id id_bound).1
  have he (z : ℝ) (hz : z ∈ Ioo v R) : (z,v) ∈ triangle R :=
    ⟨⟨⟨hv.1.trans hz.1.le,hz.2.le⟩,hv⟩,hz.1.le⟩
  obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp isOpen_Ioo y hy
  obtain ⟨M,hM⟩ := (triCompact R).exists_bound_of_continuousOn hD
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F:=fun z => integrand d (fun _ => 1) (z,v)) (F':=fun z => integrand D id (z,v))
    hε ?_ (hi _ (he y hy)) (hl _ (he y hy)).integrable.aestronglyMeasurable ?_
    (beta_int.integrable.norm.const_mul M) ?_).2
  · filter_upwards [isOpen_Ioo.mem_nhds hy] with z hz using
      (hi _ (he z hz)).integrable.aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    intro z hz
    rw [integrand,norm_mul,norm_mul]
    exact mul_le_mul_of_nonneg_right ((mul_le_of_le_one_right (norm_nonneg _) (id_bound t ht)).trans
      (hM _ (point (he z (hball hz)) ht))) (norm_nonneg _)
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    intro z hz
    have hs := hball hz
    have hp : v+t*(z-v) ∈ Ioo v R :=
      ⟨lt_add_of_pos_right _ (mul_pos ht.1 (sub_pos.mpr hs.1)),
       by linarith [mul_le_of_le_one_left (sub_nonneg.mpr hs.1.le) ht.2.le,hs.2]⟩
    have hh := (h v hv _ hp).comp z
      ((((hasDerivAt_id' z).sub_const v).const_mul t).const_add v)
    simpa [integrand,Function.comp_def] using hh.mul_const (beta t)

/-- The printed Abel kernel in the Volterra measure identity. -/
theorem abel_measure (νp νn : Measure ℝ) [IsFiniteMeasure νp] [IsFiniteMeasure νn]
    (hd : ContinuousOn (Function.uncurry d) (triangle R))
    (hD : ContinuousOn (Function.uncurry D) (triangle R))
    (h : ∀ v ∈ Icc 0 R, ∀ y ∈ Ioo v R, HasDerivAt (fun z => d z v) (D y v) y)
    (hz : ∀ x ∈ Icc 0 R, (∫ v in Icc 0 x, J d x v ∂νp) = ∫ v in Icc 0 x, J d x v ∂νn)
    (x : ℝ) (hx : x ∈ Icc 0 R) :
    (∫ v in Icc 0 x, J d v v ∂νp) - (∫ v in Icc 0 x, J d v v ∂νn) =
      -(∫ y in Icc 0 x, (∫ v in Icc 0 y, dJ D y v ∂νp) - (∫ v in Icc 0 y, dJ D y v ∂νn)) :=
  volterra_measure (J:=J d) (D:=dJ D) νp νn
    (control hd (f:=fun _ => 1) continuous_const (by simp)).2
    (control hD continuous_id id_bound).2 (abel_derivative hd hD h) hz x hx
end UV.EditionMass
