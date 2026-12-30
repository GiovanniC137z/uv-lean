import UV.ExtendNativeHolonomyAction

/-! Periodic normal eigenmodes and the complete scalar wave symbol in intrinsic coordinates.
The normal derivative carries the connection, while each orthonormal
spatial derivative is ordinary. The normal circle has no time orientation. -/
noncomputable section
namespace UV.ExtendNativeHolonomy
open Complex
variable {E : Type} [NormedAddCommGroup E]

def translated (k : ℝ) (z : ℂ) (r : ℝ) := exp (I*(k:ℂ)*r)*z
def dy (A : ℝ) (f : ℝ → ℂ) (r : ℝ) := deriv f r+I*(A:ℂ)*f r

theorem periodic_mode (C : NormalCircle E) (n : ℤ) (z : ℂ) :
    Function.Periodic (translated (modeNumber C n) z) C.length := by
  intro y
  have he : I*(modeNumber C n:ℂ)*C.length=(n:ℂ)*(2*Real.pi*I) := by
    have h : (C.length:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr C.length_pos.ne'
    unfold modeNumber
    push_cast
    field_simp
  simp only [translated,ofReal_add,mul_add,exp_add,he,exp_int_mul_two_pi_mul_I,mul_one]

theorem plane_derivative (k r : ℝ) (z : ℂ) :
    HasDerivAt (translated k z) (I*(k:ℂ)*translated k z r) r := by
  unfold translated
  convert ((((hasDerivAt_id' r).ofReal_comp.const_mul (I*(k:ℂ))).cexp).mul_const z) using 1
  push_cast
  ring

theorem shifted_derivative (A k : ℝ) (z : ℂ) :
    dy A (translated k z) = fun r => (I*((k+A:ℝ):ℂ))*translated k z r := by
  funext r
  rw [dy,(plane_derivative _ _ _).deriv]
  push_cast
  ring

theorem squared_derivative (A k : ℝ) (z : ℂ) :
    dy A (dy A (translated k z)) 0 = -((k+A:ℝ):ℂ)^2*z := by
  rw [shifted_derivative,dy,((plane_derivative k 0 z).const_mul (I*((k+A:ℝ):ℂ))).deriv]
  simp only [translated,ofReal_zero,mul_zero,exp_zero,one_mul]
  push_cast
  linear_combination ((k:ℂ)+A)^2*z*I_sq

abbrev SpatialP := EuclideanSpace ℝ (Fin 3)

/-- The free wave equation evaluated on a Fourier mode with value z
at the point in question, using the same normal connection as in the action. -/
def modeEquation (C : NormalCircle E) (n : ℤ) (θ : ℝ) (p : SpatialP) (ω : ℝ) (z : ℂ) :=
    dy 0 (dy 0 (translated (-ω) z)) 0 -
    (∑ i,dy 0 (dy 0 (translated (p i) z)) 0) -
    dy (θ/C.length) (dy (θ/C.length) (translated (modeNumber C n) z)) 0 +
    (C.mass:ℂ)^2*z

theorem mode_symbol (C : NormalCircle E) (n : ℤ) (θ : ℝ) (p : SpatialP) (ω : ℝ) (z : ℂ) :
    modeEquation C n θ p ω z = ((‖p‖^2 + normalModeMass C n θ - ω^2:ℝ):ℂ)*z := by
  simp only [modeEquation,squared_derivative,EuclideanSpace.norm_sq_eq,Real.norm_eq_abs,
    sq_abs,Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,normalModeMass]
  push_cast
  ring

theorem dispersion (C : NormalCircle E) (n : ℤ) (θ : ℝ) (p : SpatialP) (ω : ℝ)
    (z : ℂ) (hz : z ≠ 0) :
    0<ω ∧ modeEquation C n θ p ω z=0 ↔
      ω=Real.sqrt (‖p‖^2+C.mass^2+(2*Real.pi*n+θ)^2/C.length^2) := by
  have he : ‖p‖^2+C.mass^2+(2*Real.pi*n+θ)^2/C.length^2=‖p‖^2+normalModeMass C n θ := by
    rw [normalModeMass,modeNumber,← add_div,div_pow]; ring
  have hm := C.mass_pos
  have hp : 0 < ‖p‖^2+normalModeMass C n θ := by unfold normalModeMass;positivity
  rw [he,mode_symbol,mul_eq_zero,or_iff_left hz,ofReal_eq_zero,sub_eq_zero]
  constructor
  · rintro ⟨h,heq⟩
    rw [heq,Real.sqrt_sq h.le]
  · rintro rfl
    exact ⟨Real.sqrt_pos.mpr hp,(Real.sq_sqrt hp.le).symm⟩

end UV.ExtendNativeHolonomy
