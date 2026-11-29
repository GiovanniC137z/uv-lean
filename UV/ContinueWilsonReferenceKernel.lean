import UV.ContinueWilsonTorusBasis
import UV.ContinueWilsonChargedLoops

/-! The charged inverse kernel belongs to the original periodic L²
space. Its coefficient in every Fourier mode is exactly the reciprocal
of (m+4w)(1+|p|²)². -/

noncomputable section
open MeasureTheory Real Filter
open scoped ENNReal ComplexConjugate
open UV.ExtendCurvaturePotential (Torus normalizedTorusVolume torusCharacter)
open UV.FurtherCurvatureShell (TorusMode)
open UV.SectorPlane.WilsonKernel
namespace UV

private instance reference_torus_Haar : normalizedTorusVolume.IsAddHaarMeasure := by
  unfold normalizedTorusVolume
  infer_instance

def wilsonInverseSequence (m w : ℝ) : lp (fun _ : TorusMode => ℂ) 2 := by
  refine ⟨fun k => (wilsonChargedFactor k/(m+4*w):ℝ),?_⟩
  apply (memℓp_gen_iff (by norm_num : (0:ℝ)<(2:ℝ≥0∞).toReal)).mpr
  have h := ENNReal.summable_toReal (wilson_charged_square_budget.trans_lt (by finiteness)).ne
  simp only [ENNReal.toReal_ofReal (sq_nonneg _)] at h
  simpa only [ENNReal.toReal_ofNat,rpow_two,Complex.norm_real,Real.norm_eq_abs,sq_abs,div_pow] using h.div_const ((m+4*w)^2)

def wilsonReferenceKernel (m w : ℝ) : WilsonTorusL2 :=
  wilsonFourierBasis.repr.symm (wilsonInverseSequence m w)

theorem wilson_reference_coefficient (m w : ℝ) (k : TorusMode) :
    (∫ x, conj (torusCharacter k x) * wilsonReferenceKernel m w x ∂normalizedTorusVolume) =
      (wilsonChargedFactor k/(m+4*w):ℝ) := by
  rw [←wilson_basis_coefficient,wilsonReferenceKernel,LinearIsometryEquiv.apply_symm_apply]
  rfl

theorem wilson_reference_inverse {m w : ℝ} (hm : 0<m) (hw : 0<w) (k : TorusMode) :
    (((m+4*w)*(1+∑ j,(k j:ℝ)^2)^2:ℝ):ℂ) *
      (∫ x, conj (torusCharacter k x)*wilsonReferenceKernel m w x ∂normalizedTorusVolume) = 1 := by
  rw [wilson_reference_coefficient,←Complex.ofReal_mul]
  have h : 0<(1+∑ j,(k j:ℝ)^2)^2 := by positivity
  have : (m+4*w)*(1+∑ j,(k j:ℝ)^2)^2*(wilsonChargedFactor k/(m+4*w)) = 1 := by
    unfold wilsonChargedFactor
    field_simp
  rw [this,Complex.ofReal_one]

private theorem shifted_character (k : TorusMode) (x y : Torus) :
    torusCharacter k (x-y) = torusCharacter k x * conj (torusCharacter k y) := by
  change (∏ i, fourier (k i) (x i-y i)) = (∏ i, fourier (k i) (x i)) * conj (∏ i, fourier (k i) (y i))
  simp only [fourier_apply,sub_eq_add_neg,zsmul_add,zsmul_neg,AddCircle.toCircle_add,Circle.coe_mul,
    Finset.prod_mul_distrib,map_prod]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  exact fourier_neg'

/-- Applying the reference Green operator to a charged Fourier wave
returns that same wave times the exact inverse Hessian symbol. -/
theorem wilson_reference_mode_action (m w : ℝ) (k : TorusMode) (x : Torus) :
    (∫ y, wilsonReferenceKernel m w (x-y)*torusCharacter k y ∂normalizedTorusVolume) =
      (wilsonChargedFactor k/(m+4*w):ℝ)*torusCharacter k x := by
  let f := fun y : Torus => wilsonReferenceKernel m w (x-y)*torusCharacter k y
  change (∫ y, f y ∂normalizedTorusVolume) = _
  rw [←integral_sub_left_eq_self f normalizedTorusVolume x]
  simp only [f,sub_sub_cancel,shifted_character]
  calc
    _ = (∫ y, conj (torusCharacter k y)*wilsonReferenceKernel m w y ∂normalizedTorusVolume)*torusCharacter k x := by
      rw [←integral_mul_const]
      apply integral_congr_ae (ae_of_all _ fun _ => by ring)
    _ = _ := by rw [wilson_reference_coefficient]

/-- The manuscript's single-spin-component identity for P⁻¹ M_f Uₐ
on the original normalized torus, with arbitrary f in L². -/
theorem wilson_reference_insertion_hs (m w : ℝ) (f : WilsonTorusL2) (a : Torus) :
    (∑' k, ENNReal.ofReal (‖operator normalizedTorusVolume (wilsonSquareKernel (wilsonReferenceKernel m w) f a)
      (wilsonFourierBasis k)‖^2)) = ENNReal.ofReal (‖wilsonReferenceKernel m w‖^2*‖f‖^2) :=
  wilson_shifted_operator_hs wilsonFourierBasis _ f a

end UV
