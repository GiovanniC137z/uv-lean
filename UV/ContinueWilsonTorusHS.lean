import UV.ContinueWilsonKernelOperator
import UV.ContinueWilsonVisitTraceLimit

/-! The Hilbert–Schmidt extension for a translated convolution and
an arbitrary square-integrable Wilson insertion on the normalized
four-torus. The sign of the displacement follows Uₐg(x)=g(x+a). -/

noncomputable section
open MeasureTheory Real
open scoped ENNReal
open UV.ExtendCurvaturePotential (Torus normalizedTorusVolume)
open UV.SectorPlane.WilsonKernel
namespace UV

abbrev WilsonTorusL2 := Lp ℂ 2 normalizedTorusVolume

private instance torus_invariant : normalizedTorusVolume.IsAddRightInvariant := by
  unfold normalizedTorusVolume
  infer_instance

def wilsonTranslatedKernel (K f : WilsonTorusL2) (a : Torus) (x y : Torus) : ℂ :=
  K (x-y+a)*f (y-a)

private theorem kernel_section (K f : WilsonTorusL2) (a y : Torus) :
    (∫ x, ‖wilsonTranslatedKernel K f a x y‖^2 ∂normalizedTorusVolume) = ‖K‖^2 * ‖f (y-a)‖^2 := by
  simp only [wilsonTranslatedKernel,norm_mul,mul_pow,sub_eq_add_neg,add_assoc]
  rw [integral_mul_const,l2_norm_square normalizedTorusVolume K]
  congr 1
  exact integral_add_right_eq_self (fun x => ‖K x‖^2) _

def wilsonSquareKernel (K f : WilsonTorusL2) (a : Torus) : SquareKernel Torus normalizedTorusVolume where
  val := wilsonTranslatedKernel K f a
  measurable := ((Lp.stronglyMeasurable K).measurable.comp ((measurable_fst.sub measurable_snd).add_const a)).mul
    ((Lp.stronglyMeasurable f).measurable.comp (measurable_snd.sub_const a))
  square := by
    let μ := normalizedTorusVolume
    have hK := (Lp.memLp K).integrable_norm_pow (p:=2) (by norm_num)
    have hf := (Lp.memLp f).integrable_norm_pow (p:=2) (by norm_num)
    have hm : Measurable (fun z : Torus × Torus => wilsonTranslatedKernel K f a z.1 z.2) :=
      ((Lp.stronglyMeasurable K).measurable.comp ((measurable_fst.sub measurable_snd).add_const a)).mul
      ((Lp.stronglyMeasurable f).measurable.comp (measurable_snd.sub_const a))
    apply (integrable_prod_iff' (hm.norm.pow_const 2).aestronglyMeasurable).mpr
    constructor
    · apply ae_of_all
      intro y
      have ht := (measurePreserving_add_right μ (-y+a)).integrable_comp_of_integrable hK
      simpa only [wilsonTranslatedKernel,norm_mul,mul_pow,sub_eq_add_neg,add_assoc,Function.comp_apply] using
        ht.mul_const (‖f (y-a)‖^2)
    · simp only [Real.norm_of_nonneg (sq_nonneg _),kernel_section]
      simpa only [Function.comp_apply,sub_eq_add_neg] using
        ((measurePreserving_add_right μ (-a)).integrable_comp_of_integrable hf).const_mul (‖K‖^2)

theorem wilson_shifted_kernel_square (K f : WilsonTorusL2) (a : Torus) :
    squareMass normalizedTorusVolume (wilsonSquareKernel K f a) = ‖K‖^2*‖f‖^2 := by
  unfold squareMass
  rw [integral_prod_symm _ (wilsonSquareKernel K f a).square]
  change (∫ y, ∫ x, ‖wilsonTranslatedKernel K f a x y‖^2 ∂normalizedTorusVolume ∂normalizedTorusVolume) = _
  simp_rw [kernel_section]
  rw [integral_const_mul]
  congr 1
  simp_rw [sub_eq_add_neg]
  exact (integral_add_right_eq_self (fun y => ‖f y‖^2) (-a)).trans (l2_norm_square _ f).symm

/-- Exact norm identity for the action on the entire L² space.
Neither the insertion nor the convolution kernel needs a uniform bound. -/
theorem wilson_shifted_operator_hs {ι : Type*} [Countable ι] (b : HilbertBasis ι ℂ WilsonTorusL2)
    (K f : WilsonTorusL2) (a : Torus) :
    (∑' i, ENNReal.ofReal (‖operator normalizedTorusVolume (wilsonSquareKernel K f a) (b i)‖^2)) =
      ENNReal.ofReal (‖K‖^2 * ‖f‖^2) := by
  rw [operator_hilbert_schmidt,wilson_shifted_kernel_square]

/-- Undoing the y-shift gives precisely convolution with K after M_f U_a. -/
theorem wilson_shifted_operator_action (K f g : WilsonTorusL2) (a : Torus) :
    (fun x => operator normalizedTorusVolume (wilsonSquareKernel K f a) g x) =ᵐ[normalizedTorusVolume]
      fun x => ∫ y, K (x-y)*(f y*g (y+a)) ∂normalizedTorusVolume := by
  filter_upwards [operator_coe normalizedTorusVolume (wilsonSquareKernel K f a) g] with x hx
  rw [hx]
  let F := fun y : Torus => wilsonTranslatedKernel K f a x y * g y
  change (∫ y, F y ∂normalizedTorusVolume) = _
  rw [←integral_add_right_eq_self (μ:=normalizedTorusVolume) F a]
  apply integral_congr_ae (ae_of_all _ fun y => ?_)
  simp only [F,wilsonTranslatedKernel,add_sub_cancel_right,mul_assoc]
  rw [show x-(y+a)+a = x-y by abel]

end UV
