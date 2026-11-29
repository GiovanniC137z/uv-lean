import UV.ContinueOrderedTorusFiber
import UV.ContinueTwoBandFourierTrace
import Mathlib.Analysis.InnerProductSpace.Adjoint

noncomputable section
open MeasureTheory MeasureTheory.Measure Filter Set
open scoped ComplexInnerProductSpace ComplexConjugate
namespace UV.SectorPlane.SlabFiber

variable {Z X : Type*} [MeasurableSpace Z] [MeasurableSpace X]
  (ζ : Measure Z) (μ : Measure X) [IsFiniteMeasure ζ] [IsFiniteMeasure μ]

/-- Fiberwise conjugate-transpose identities lift to the full product
operator. The sign accommodates the opposite causal contour for `S₋`. -/
theorem adjoint_eq_of_kernel (K L : Family (Z := Z) μ) (c : ℝ)
    (he : ∀ z x, ∀ᵐ y ∂μ, conj ((K.kernel z).val y x) = (c:ℂ)*(L.kernel z).val x y) :
    (operator ζ μ K).adjoint = (c:ℂ) • operator ζ μ L := by
  apply ContinuousLinearMap.ext
  intro f
  apply ext_inner_right ℂ
  intro g
  rw [ContinuousLinearMap.adjoint_inner_left,ContinuousLinearMap.smul_apply,inner_smul_left,Complex.conj_ofReal,
    L2.inner_def,L2.inner_def,integral_prod _ (L2.integrable_inner (𝕜 := ℂ) _ _),
    integral_prod _ (L2.integrable_inner (𝕜 := ℂ) _ _),← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [section_mem ζ μ f,section_mem ζ μ g,
    ae_ae_of_ae_prod (operator_coe ζ μ K g), ae_ae_of_ae_prod (operator_coe ζ μ L f)] with z hf hg hK hL
  let fz := hf.toLp _
  let gz := hg.toLp _
  let U := SlabKernel.operator μ (K.kernel z)
  let V := SlabKernel.operator μ (L.kernel z)
  have htz : SlabKernel.operator μ (SlabKernel.transposeConj (K.kernel z)) fz = (c:ℂ) • V fz := by
    apply Lp.ext
    filter_upwards [SlabKernel.operator_coe μ _ fz,SlabKernel.operator_coe μ (L.kernel z) fz,Lp.coeFn_smul (c:ℂ) (V fz)] with x hx hV hs
    rw [hx,hs,Pi.smul_apply,smul_eq_mul,show V fz x = _ from hV,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [he z x] with y hy
    change conj ((K.kernel z).val y x)*fz y = _
    rw [hy,mul_assoc]
  have hp := SlabKernel.operator_transpose_pair μ (K.kernel z) fz gz
  rw [htz,inner_smul_left,Complex.conj_ofReal] at hp
  have hK' : (fun x => operator ζ μ K g (z,x)) =ᵐ[μ] U gz := Filter.EventuallyEq.trans hK (raw_eq_section ζ μ K g hg)
  have hL' : (fun x => operator ζ μ L f (z,x)) =ᵐ[μ] V fz := Filter.EventuallyEq.trans hL (raw_eq_section ζ μ L f hf)
  calc
    _ = inner ℂ fz (U gz) := by
      rw [L2.inner_def]; apply integral_congr_ae
      filter_upwards [hf.coeFn_toLp,hK'] with x hx hy
      exact congrArg₂ (inner ℂ) hx.symm hy
    _ = (c:ℂ)*inner ℂ (V fz) gz := hp
    _ = _ := by
      congr 1
      rw [L2.inner_def]; apply integral_congr_ae
      filter_upwards [hg.coeFn_toLp,hL'] with x hx hy
      exact congrArg₂ (inner ℂ) hy.symm hx

end UV.SectorPlane.SlabFiber
