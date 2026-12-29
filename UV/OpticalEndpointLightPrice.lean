import UV.OpticalEndpointLightDiagonal

/-! Recovering the shifted form from the free heat. First normalize the free eigenvectors in the form norm and apply Bessel's inequality. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.RadialLight

set_option maxHeartbeats 1300000

namespace Resolution.Frame
open Transfer
variable {V Z:Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup Z] [InnerProductSpace ℂ Z]
variable {J:V→L[ℂ]Z} (F:Frame J)


theorem strict (i:F.I):0<F.E i:=zero_lt_one.trans_le (F.pos _)
def normal (i:F.I):V:=((√(F.E i):ℂ)⁻¹) • F.w i
theorem length (i:F.I):‖F.w i‖=√(F.E i):=by
  rw [←sq_eq_sq₀ (norm_nonneg _) (sqrt_nonneg _),sq_sqrt (F.strict _).le,
    norm_sq_eq_re_inner (𝕜:=ℂ),F.level,F.value,inner_self_eq_norm_sq_to_K,
    F.b.orthonormal.1]
  simp

theorem ortho:Orthonormal ℂ F.normal:=by
  constructor
  · intro i
    rw [normal,norm_smul,norm_inv,Complex.norm_real,Real.norm_of_nonneg (sqrt_nonneg _),
      F.length,inv_mul_cancel₀ (sqrt_pos_of_pos (F.strict i)).ne']
  intro i j h
  rw [normal,normal,inner_smul_left,inner_smul_right,F.level,F.value,F.value,F.b.orthonormal.2 h,
    mul_zero,mul_zero,mul_zero]

def charge (z:Z) (i:F.I):ℝ:=F.E i*coeff F.b z i
theorem charged (x:V) (i:F.I):‖⟪F.normal i,x⟫‖^2=F.charge (J x) i:=by
  rw [norm_inner_symm,normal,inner_smul_right,F.level,F.value,norm_mul,norm_inv,
    Complex.norm_real,Real.norm_of_nonneg (sqrt_nonneg _),norm_mul,Complex.norm_real,
    Real.norm_of_nonneg (F.strict _).le,mul_pow,inv_pow,sq_sqrt (F.strict _).le,
    mul_pow,charge,coeff]
  have p:=F.strict i
  field_simp

theorem finite_charge (x:V):Summable (F.charge (J x)) ∧ ∑' i,F.charge (J x) i≤‖x‖^2:=by
  have e:=funext (F.charged x)
  rw [←e]
  exact ⟨F.ortho.inner_products_summable _,F.ortho.tsum_inner_products_le _⟩

end Resolution.Frame

end UV.RadialLight
