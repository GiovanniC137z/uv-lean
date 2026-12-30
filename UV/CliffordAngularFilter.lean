import UV.MeasuredFinishSpectrum

/-! Multiply both external spinor ends before source differentiation.
The momentum slot P is i γ·q on the selected Euclidean plane. -/
noncomputable section
namespace UV.MagneticChannel
open MeasureTheory
variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
variable {m X : ℝ}

def residue (P : A) (m X s : ℝ) :=
  (X+s)⁻¹ • ((2*m*s) • (1:A) - (m^2+s) • P)

omit [CompleteSpace A] in
theorem numerator {P : A} (hP : P*P=(-X) • (1:A)) (m : ℝ) :
    (m • (1:A)-P)*(-P)*(m • (1:A)-P) = (X-m^2) • P - (2*m*X) • (1:A) := by
  simp only [mul_sub,sub_mul,mul_neg,neg_mul,smul_mul_assoc,mul_smul_comm,
    one_mul,mul_one,hP]
  module

theorem filtered_inverse {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hm : 0<m) (hx : 0≤X) (hs : ∀ᵐ s ∂ν,m^2≤s)
    {P : A} (hP : P*P=(-X) • (1:A)) :
    let S := (∫ s,(X+s)⁻¹ ∂ν) • (-P)
    let L := (2*m)⁻¹ • (m • (1:A)-P)
    Integrable (residue P m X) ν ∧
      L*S*L=(4*m^2)⁻¹ • (P-(2*m) • (1:A)+(∫ s,residue P m X s ∂ν)) := by
  intro S L
  let T := m • (1:A)-P
  let B := P-(2*m) • (1:A)
  have h : Integrable (fun s => (X+s)⁻¹) ν := by
    apply (integrable_const ((m^2)⁻¹)).mono' (by apply Measurable.aestronglyMeasurable;fun_prop)
    filter_upwards [hs] with s h
    rw [Real.norm_of_nonneg (by have : 0<s := lt_of_lt_of_le (by positivity) h; positivity)]
    exact inv_anti₀ (by positivity) (by linarith)
  have he : residue P m X =ᵐ[ν] fun s => (X+s)⁻¹ • (T*(-P)*T) - B := by
    filter_upwards [hs] with s h
    have hn : X+s≠0 := by have : 0<s := lt_of_lt_of_le (by positivity) h; positivity
    have hb : (X+s)⁻¹ • ((X+s) • B)=B := inv_smul_smul₀ hn B
    rw [←hb,←smul_sub]
    unfold residue T B
    rw [numerator hP]
    module
  have ht := h.smul_const (T*(-P)*T)
  refine ⟨(ht.sub (integrable_const B)).congr he.symm,?_⟩
  rw [integral_congr_ae he,integral_sub ht (integrable_const B),integral_smul_const,integral_const]
  rw [show ν.real Set.univ = 1 by simp,one_smul]
  have H (y : A) : B+(y-B)=y := by abel
  rw [H]
  change ((2*m)⁻¹ • T)*((∫ s,(X+s)⁻¹ ∂ν) • (-P))*((2*m)⁻¹ • T)=_
  simp only [smul_mul_assoc,mul_smul_comm,smul_smul]
  congr 1
  field_simp
  ring

end UV.MagneticChannel
