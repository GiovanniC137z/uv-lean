import UV.ContinueTwoBandFourierKernel
import Mathlib.MeasureTheory.Integral.Prod

/-! A bounded measurable family of integral kernels on one fiber acts on
the product L² space without integrating the other coordinate. This
represents the onsite spatial delta and the instantaneous-hop time delta. -/

noncomputable section
open MeasureTheory MeasureTheory.Measure Filter Set
open scoped ComplexInnerProductSpace
namespace UV.SectorPlane.SlabFiber

variable {Z X : Type*} [MeasurableSpace Z] [MeasurableSpace X]
  (ζ : Measure Z) (μ : Measure X) [IsFiniteMeasure ζ] [IsFiniteMeasure μ]

structure Family where
  kernel : Z → SlabKernel.Bounded X
  measurable : Measurable (fun p : (Z × X) × X => (kernel p.1.1).val p.1.2 p.2)
  normBound : ℝ
  nonneg : 0 ≤ normBound
  opBound : ∀ z, ‖SlabKernel.operator μ (kernel z)‖ ≤ normBound

variable (K : Family (X := X) (Z := Z) μ)
abbrev ProductL2 := Lp ℂ 2 (ζ.prod μ)

def raw (f : ProductL2 ζ μ) (p : Z × X) : ℂ :=
  ∫ y, (K.kernel p.1).val p.2 y * f (p.1,y) ∂μ

omit [IsFiniteMeasure ζ] in
theorem raw_measurable (f : ProductL2 ζ μ) : Measurable (raw ζ μ K f) :=
  (K.measurable.mul ((Lp.stronglyMeasurable f).measurable.comp
    ((measurable_fst.comp measurable_fst).prodMk measurable_snd))).stronglyMeasurable.integral_prod_right'.measurable

private theorem square_norm {Y : Type*} [MeasurableSpace Y] (ν : Measure Y) (f : Lp ℂ 2 ν) :
    ‖f‖^2 = ∫ x, ‖f x‖^2 ∂ν := by
  have h := congrArg RCLike.re (L2.inner_def (𝕜 := ℂ) f f)
  rw [← integral_re (L2.integrable_inner (𝕜 := ℂ) f f)] at h
  simpa only [← norm_sq_eq_re_inner] using h

theorem section_mem (f : ProductL2 ζ μ) :
    ∀ᵐ z ∂ζ, MemLp (fun x => f (z,x)) 2 μ := by
  have hi := (Lp.memLp f).integrable_norm_pow (p := 2) (by norm_num)
  filter_upwards [hi.prod_right_ae] with z hz
  exact (memLp_two_iff_integrable_sq_norm ((Lp.stronglyMeasurable f).measurable.comp
    (measurable_const.prodMk measurable_id)).aestronglyMeasurable).mpr hz

omit [IsFiniteMeasure ζ] in
theorem raw_eq_section (f : ProductL2 ζ μ) {z : Z} (hz : MemLp (fun x => f (z,x)) 2 μ) :
    (fun x => raw ζ μ K f (z,x)) =ᵐ[μ] SlabKernel.operator μ (K.kernel z) (hz.toLp _) := by
  filter_upwards [SlabKernel.operator_coe μ (K.kernel z) (hz.toLp _)] with x hx
  rw [hx]
  apply integral_congr_ae
  filter_upwards [hz.coeFn_toLp] with y hy
  rw [hy]

private theorem square_section (f : ProductL2 ζ μ) :
    ∀ᵐ z ∂ζ, Integrable (fun x => ‖raw ζ μ K f (z,x)‖^2) μ ∧
      (∫ x, ‖raw ζ μ K f (z,x)‖^2 ∂μ) ≤ K.normBound^2*∫ x, ‖f (z,x)‖^2 ∂μ := by
  filter_upwards [section_mem ζ μ f] with z hz
  let R := SlabKernel.operator μ (K.kernel z)
  let v := hz.toLp _
  have hv : (fun x => v x) =ᵐ[μ] fun x => f (z,x) := hz.coeFn_toLp
  have he := raw_eq_section ζ μ K f hz
  have he' : (fun x => ‖raw ζ μ K f (z,x)‖^2) =ᵐ[μ] fun x => ‖R v x‖^2 := he.mono (fun _ h => congrArg (fun z : ℂ => ‖z‖^2) h)
  refine ⟨((Lp.memLp (R v)).integrable_norm_pow (p := 2) (by norm_num)).congr he'.symm,?_⟩
  rw [integral_congr_ae he',← square_norm]
  have h := pow_le_pow_left₀ (norm_nonneg _) ((R.le_opNorm v).trans
    (mul_le_mul_of_nonneg_right (K.opBound z) (norm_nonneg v))) 2
  rw [mul_pow,square_norm μ v] at h
  exact h.trans_eq (congrArg (K.normBound^2*·) (integral_congr_ae (hv.mono (fun _ e => congrArg (fun z : ℂ => ‖z‖^2) e))))

private theorem square_raw (f : ProductL2 ζ μ) :
    Integrable (fun p => ‖raw ζ μ K f p‖^2) (ζ.prod μ) ∧
      (∫ p, ‖raw ζ μ K f p‖^2 ∂ζ.prod μ) ≤ K.normBound^2*‖f‖^2 := by
  have hi := (Lp.memLp f).integrable_norm_pow (p := 2) (by norm_num)
  have hs := square_section ζ μ K f
  have hm : AEStronglyMeasurable (fun p => ‖raw ζ μ K f p‖^2) (ζ.prod μ) := ((raw_measurable ζ μ K f).norm.pow_const 2).aestronglyMeasurable
  have hI : Integrable (fun z => ∫ x, ‖raw ζ μ K f (z,x)‖^2 ∂μ) ζ :=
    (hi.integral_prod_left.const_mul (K.normBound^2)).mono' hm.integral_prod_right' (hs.mono fun z h => by
      rw [Real.norm_of_nonneg (integral_nonneg (fun _ => sq_nonneg _))]; exact h.2)
  have hall : Integrable (fun p => ‖raw ζ μ K f p‖^2) (ζ.prod μ) := by
    apply (integrable_prod_iff hm).mpr
    refine ⟨hs.mono (fun _ => And.left),?_⟩
    simpa only [Real.norm_of_nonneg (sq_nonneg _)] using hI
  refine ⟨hall,?_⟩
  rw [integral_prod _ hall,square_norm,integral_prod _ hi,←integral_const_mul]
  exact integral_mono_ae hI (hi.integral_prod_left.const_mul _) (hs.mono fun _ => And.right)

def applyLp (f : ProductL2 ζ μ) : ProductL2 ζ μ :=
  ((memLp_two_iff_integrable_sq_norm (raw_measurable ζ μ K f).aestronglyMeasurable).mpr
    (square_raw ζ μ K f).1).toLp _

theorem applyLp_coe (f : ProductL2 ζ μ) : applyLp ζ μ K f =ᵐ[ζ.prod μ] raw ζ μ K f := MemLp.coeFn_toLp _

private theorem applyLp_norm (f : ProductL2 ζ μ) : ‖applyLp ζ μ K f‖ ≤ K.normBound*‖f‖ := by
  have he := (applyLp_coe ζ μ K f).mono (fun x h => show ‖applyLp ζ μ K f x‖^2 = ‖raw ζ μ K f x‖^2 by rw [h])
  have hs := (square_raw ζ μ K f).2
  rw [←integral_congr_ae he,← square_norm,← mul_pow] at hs
  simpa only [abs_of_nonneg (norm_nonneg _),abs_of_nonneg (mul_nonneg K.nonneg (norm_nonneg _))] using (sq_le_sq.mp hs)

private theorem add_raw (f g : ProductL2 ζ μ) :
    raw ζ μ K (f+g) =ᵐ[ζ.prod μ] fun p => raw ζ μ K f p + raw ζ μ K g p := by
  apply (ae_prod_iff_ae_ae (measurableSet_eq_fun (raw_measurable ζ μ K _)
    ((raw_measurable ζ μ K _).add (raw_measurable ζ μ K _)))).mpr
  filter_upwards [section_mem ζ μ f,section_mem ζ μ g,ae_ae_of_ae_prod (Lp.coeFn_add f g)] with z hf hg hfg
  filter_upwards with x
  have hi (V : ProductL2 ζ μ) (hV : MemLp (fun y => V (z,y)) 2 μ) :
      Integrable (fun y => (K.kernel z).val x y * V (z,y)) μ := by
    apply (hV.integrable (by norm_num)).bdd_mul' ((K.kernel z).measurable.comp
      (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    exact ae_of_all _ (fun y => (K.kernel z).bounded x y)
  unfold raw
  rw [←integral_add (hi f hf) (hi g hg)]
  apply integral_congr_ae
  filter_upwards [hfg] with y hy
  rw [hy,Pi.add_apply,mul_add]

omit [IsFiniteMeasure ζ] in
private theorem smul_raw (c : ℂ) (f : ProductL2 ζ μ) :
    raw ζ μ K (c • f) =ᵐ[ζ.prod μ] fun p => c • raw ζ μ K f p := by
  apply (ae_prod_iff_ae_ae (measurableSet_eq_fun (raw_measurable ζ μ K _)
    (measurable_const.smul (raw_measurable ζ μ K _)))).mpr
  filter_upwards [ae_ae_of_ae_prod (Lp.coeFn_smul c f)] with z hz
  filter_upwards with x
  unfold raw
  rw [←integral_smul]
  apply integral_congr_ae
  filter_upwards [hz] with y hy
  rw [hy,Pi.smul_apply,smul_eq_mul,smul_eq_mul,mul_left_comm]

/-- Fiber-preserving L² operator. -/
def operator : ProductL2 ζ μ →L[ℂ] ProductL2 ζ μ :=
  LinearMap.mkContinuous
    { toFun := applyLp ζ μ K
      map_add' := fun f g => Lp.ext ((applyLp_coe ζ μ K _).trans ((add_raw ζ μ K f g).trans
        ((((applyLp_coe ζ μ K f).add (applyLp_coe ζ μ K g)).symm).trans (Lp.coeFn_add _ _).symm)))
      map_smul' := fun c f => Lp.ext ((applyLp_coe ζ μ K _).trans ((smul_raw ζ μ K c f).trans
        (((Filter.EventuallyEq.rfl.smul (applyLp_coe ζ μ K f)).symm).trans (Lp.coeFn_smul c (applyLp ζ μ K f)).symm))) }
    _ (applyLp_norm ζ μ K)

theorem operator_coe (f : ProductL2 ζ μ) : operator ζ μ K f =ᵐ[ζ.prod μ] raw ζ μ K f := applyLp_coe _ _ _ _

theorem operator_bound : ‖operator ζ μ K‖ ≤ K.normBound :=
  (operator ζ μ K).opNorm_le_bound K.nonneg (applyLp_norm ζ μ K)

end UV.SectorPlane.SlabFiber
