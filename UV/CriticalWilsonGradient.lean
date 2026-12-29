import UV.CriticalWilsonGaussian
import UV.ChordFinishMarks

/-! The spin-kernel derivative on a true unit coordinate direction. All dimensional factors are kept before periodization. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.CriticalWilson

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.HeatLinkMarks
local notation "V" => OSFourSpace
variable {σ:ℝ} (hs:0<σ)
open UV.RelativeSoft.Chord
open scoped RealInnerProductSpace
variable (i j:Fin 4) (u:UnitVector V)

def shape (σ:ℝ) (z:V) (n:ℕ):=(‖z‖/σ)^n * (density σ z/σ)

include hs
theorem shape_pos (v:V) (n:ℕ):0≤shape σ v n:=by
  unfold shape;have:=density_pos hs v;positivity

theorem shape_price {v z:V} (hz:‖v-z‖≤σ) (n:ℕ):
    shape σ v n ≤ price n * shell σ z:=by
  have h:=widen hs hz n
  rw [shape,div_pow]
  field_simp
  linarith only [h]

theorem spin_size (v:V):‖spinKernel σ v i j‖ ≤ shape σ v 1:=by
  apply (PiLp.norm_apply_le (spinHS σ v) (i,j)).trans
  rw [spinHS_norm hs,liftSize,shape]
  exact le_of_eq (by ring)

omit hs in
theorem slash_size : ‖slashMap i j u.val‖≤2:=by
  have h:=spin_size (σ:=1) zero_lt_one i j u.val
  have p:=density_pos (σ:=1) zero_lt_one u.val
  change ‖(density 1 u.val/(2*1^2):ℝ) • slashMap i j u.val‖ ≤ _ at h
  rw [shape,u.property,norm_smul,Real.norm_of_nonneg (by positivity)] at h
  apply (mul_le_mul_iff_right₀ p).mp
  linarith only [h]

def spinSlope (σ:ℝ) (v:V):ℂ :=
  (-(⟪v,u.val⟫/(2*σ^2)):ℝ) • spinKernel σ v i j +
    (density σ v/(2*σ^2):ℝ) • slashMap i j u.val

theorem spin_deriv (z:V) (t:ℝ):
    HasDerivAt (fun b:ℝ=>spinKernel σ (z+b • u.val) i j)
      (spinSlope i j u σ (z+t • u.val)) t:=by
  have h:=velocity z u.val t
  have d:Differentiable ℝ (density σ):=by
    intro w
    exact ((((hasStrictFDerivAt_norm_sq w).hasFDerivAt.const_mul (-(4*σ^2)⁻¹)).exp).const_mul
      ((4*π*σ^2)^2)⁻¹).differentiableAt
  have g:=((d _).hasFDerivAt.comp_hasDerivAt t h).div_const (2*σ^2)
  have B:=g.smul ((slashMap i j).hasFDerivAt.comp_hasDerivAt t h)
  apply B.congr_deriv
  rw [density_gradient hs,spinSlope,add_comm]
  apply congrArg₂ (· + ·) _ rfl
  change _= (-(⟪z+t • u.val,u.val⟫/(2*σ^2)):ℝ) •
    ((density σ (z+t • u.val)/(2*σ^2):ℝ) • slashMap i j (z+t • u.val))
  rw [smul_smul,←mul_div_assoc]
  rfl

theorem spin_slope_le (v:V):
    ‖spinSlope i j u σ v‖ ≤ σ⁻¹*(shape σ v 2+shape σ v 0):=by
  have p:=density_pos hs v
  apply (norm_add_le ..).trans
  rw [norm_smul,norm_smul,Real.norm_eq_abs,abs_neg,abs_div,abs_of_pos (by positivity:0<2*σ^2),
    Real.norm_of_nonneg (by positivity)]
  have q:|⟪v,u.val⟫|≤‖v‖:=by simpa [u.property] using abs_real_inner_le_norm v u.val
  apply (add_le_add (mul_le_mul (div_le_div_of_nonneg_right q (by positivity))
    (spin_size hs i j v) (norm_nonneg _) (by positivity))
    (mul_le_mul_of_nonneg_left (slash_size i j u) (by positivity:0≤density σ v/(2*σ^2)))).trans
  simp only [shape,pow_zero,one_mul,pow_one]
  field_simp
  nlinarith [sq_nonneg ‖v‖]


end UV.CriticalWilson
