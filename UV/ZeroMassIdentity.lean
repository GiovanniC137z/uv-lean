import UV.ZeroFreeRotation
import UV.ContinueRelativeSpectralResolvent

/-! The mass identity on the uncut Hilbert space. A vector in
the null space is orthogonal in real part to the whole range.
The explicit Fourier inverse has dense range and trivial kernel. -/

noncomputable section
open MeasureTheory Filter UV.SectorPlane UV.RelativeSoft UV.HeatLinkMarks
open UV.CellSpectrum Matrix
open scoped Topology ComplexInnerProductSpace ComplexConjugate Matrix.Norms.L2Operator
namespace UV.RelativeSpectrum

set_option maxHeartbeats 1300000

variable {H I : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {m : ℝ} (hm : 0 < m) (d : HilbertBasis (Fin 4 × I) ℂ H) (p : I → DiracMomentum)

def MassIdentity (m : ℝ) (A : H →L[ℂ] H) : Prop :=
  ∀ x, (⟪x,A x⟫).re = m * ‖A x‖^2

theorem free_mass : MassIdentity m (free hm d p) := by
  intro x
  let y := free hm d p x
  have hp : (2*(m:ℂ)) ≠ 0 := mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr hm.ne')
  have he : (2*(m:ℂ)) • y - x = turn hm d p x := by
    change (2*(m:ℂ)) • ((2*(m:ℂ))⁻¹ • (x + turn hm d p x)) - x = _
    rw [smul_inv_smul₀ hp,add_sub_cancel_left]
  have h : ‖x-(2*(m:ℂ)) • y‖^2 = ‖x‖^2 := by
    rw [norm_sub_rev,he,(turn hm d p).norm_map]
  have h₂ : ‖(2:ℂ)*(m:ℂ)‖ = 2*m := by
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hm.le]
    norm_num
  rw [norm_sub_sq (𝕜:=ℂ),norm_smul,h₂,inner_smul_right] at h
  change ‖x‖^2 - 2 * ((2*(m:ℂ))*⟪x,y⟫).re + (2*m*‖y‖)^2 = ‖x‖^2 at h
  norm_num [Complex.mul_re,Complex.mul_im] at h
  change (⟪x,y⟫).re = m * ‖y‖^2
  apply mul_left_cancel₀ hm.ne'
  linarith

omit [CompleteSpace H] in
theorem mass_kernel {A : H →L[ℂ] H} (h : MassIdentity m A) {x : H} (hx : A x = 0) (y : H) :
    (⟪x,A y⟫).re = 0 := by
  have he := h (x+y)
  rw [map_add,hx,zero_add,inner_add_left,Complex.add_re,h y] at he
  linarith

theorem free_injective : Function.Injective (free hm d p) := by
  have hd (k : I) (v : Fin 4 → ℂ) : ∃ y, free hm d p y = vector d k v :=
    ⟨vector d k (freeDiracSymbol m (p k) *ᵥ v),by
      rw [free_vector,mulVec_mulVec,freeDiracPropagator_mul_symbol hm,one_mulVec]⟩
  intro x y h
  have hz : free hm d p (x-y) = 0 := by rw [map_sub,h,sub_self]
  apply sub_eq_zero.mp
  apply d.repr.injective
  ext ⟨i,k⟩ : 2
  have hh (z : ℂ) : (⟪x-y,z • d (i,k)⟫).re = 0 := by
    obtain ⟨w,hw⟩ := hd k (Pi.single i z)
    have ht := mass_kernel (free_mass hm d p) hz w
    rw [hw,vector,Finset.sum_eq_single i] at ht
    · simpa using ht
    · intro j _ hji
      simp [hji]
    · simp
  rw [HilbertBasis.repr_apply_apply,HilbertBasis.repr_apply_apply,inner_zero_right,
    ←inner_conj_symm (𝕜:=ℂ) (d (i,k)) (x-y)]
  have hr := hh 1
  have hi := hh Complex.I
  rw [one_smul] at hr
  rw [inner_smul_right,Complex.I_mul_re] at hi
  have he : ⟪x-y,d (i,k)⟫ = 0 := Complex.ext hr (neg_eq_zero.mp hi)
  rw [he,map_zero]

end UV.RelativeSpectrum