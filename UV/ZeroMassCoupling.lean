import UV.ZeroMassPositive

/-! The rank-one correction in the squared invariant mass, including the full denominator at every real subthreshold translate. The input vector is arbitrary. -/

noncomputable section
open Filter Set
open scoped Topology ComplexConjugate InnerProductSpace
namespace UV.MassShell

set_option maxHeartbeats 900000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

variable {gap t g : ℝ} (D : Massive E gap) (χ : E) (hg : 0≤g) (ht : 0≤t)

def charge (g : ℝ) (x : E) := ((g:ℂ)*⟪χ,x⟫_ℂ) • χ

omit [CompleteSpace E] in
theorem charge_symm (g : ℝ) (x y : E) :
    ⟪charge χ g x,y⟫_ℂ = ⟪x,charge χ g y⟫_ℂ := by
  simp only [charge,inner_smul_left,inner_smul_right,map_mul,Complex.conj_ofReal,inner_conj_symm]
  ring

include hg in
omit [CompleteSpace E] in
theorem charge_pos (x : E) : 0 ≤ (⟪charge χ g x,x⟫_ℂ).re := by
  rw [charge,inner_smul_left,map_mul,Complex.conj_ofReal,mul_assoc,Complex.re_ofReal_mul]
  apply mul_nonneg hg
  rw [Complex.mul_re,Complex.conj_re,Complex.conj_im]
  nlinarith [sq_nonneg (⟪χ,x⟫_ℂ).re,sq_nonneg (⟪χ,x⟫_ℂ).im]

def Massive.response := (⟪χ,D.R ht χ⟫_ℂ).re

theorem Massive.response_ge : 0 ≤ D.response χ ht :=
  (D.positive ht).re_inner_nonneg_right χ

omit [CompleteSpace E] in
theorem Massive.response_real : (D.response χ ht:ℂ) = ⟪χ,D.R ht χ⟫_ℂ := by
  have h : conj ⟪χ,D.R ht χ⟫_ℂ = ⟪χ,D.R ht χ⟫_ℂ := by rw [inner_conj_symm,D.exchange]
  apply Complex.ext
  · rfl
  · rw [Complex.ofReal_im]
    have h' := congrArg Complex.im h
    rw [Complex.conj_im] at h'
    linarith

def Massive.discount (g : ℝ) (ht : 0≤t) := g / (1+g*D.response χ ht)

include hg
theorem Massive.discount_bounds :
    0 ≤ D.discount χ g ht ∧ D.discount χ g ht ≤ g := by
  have h := mul_nonneg hg (D.response_ge χ ht)
  exact ⟨div_nonneg hg (by positivity),div_le_self hg (by linarith)⟩

def Massive.reduced (g : ℝ) (ht : 0≤t) (f : E) :=
  D.R ht f - ((D.discount χ g ht:ℂ)*⟪D.R ht χ,f⟫_ℂ) • D.R ht χ

theorem Massive.exact_charge (f : E) :
    charge χ g (D.reduced χ g ht f) = ((D.discount χ g ht:ℂ)*⟪D.R ht χ,f⟫_ℂ) • χ := by
  have hp : 0 < 1+g*D.response χ ht := add_pos_of_pos_of_nonneg one_pos
    (mul_nonneg hg (D.response_ge χ ht))
  have hn : (1+(g:ℂ)*D.response χ ht) ≠ 0 := by exact_mod_cast hp.ne'
  rw [charge,reduced,inner_sub_right,inner_smul_right,←D.response_real χ ht,
    D.exchange,discount,Complex.ofReal_div,Complex.ofReal_add,Complex.ofReal_one,Complex.ofReal_mul]
  congr 1
  field_simp
  ring

theorem Massive.reduced_eq (f : E) :
    let x := D.reduced χ g ht f
    D.graph x (f-(t:ℂ) • x-charge χ g x) := by
  dsimp only
  rw [D.exact_charge χ hg ht]
  let w := (D.discount χ g ht:ℂ)*⟪D.R ht χ,f⟫_ℂ
  have h := D.sub (D.inverse ht f) (D.mul w (D.inverse ht χ))
  rw [smul_sub,smul_comm w (t:ℂ)] at h
  unfold reduced
  convert h using 1
  dsimp only [w]
  module

end UV.MassShell