import UV.WilsonChargeTransport
import UV.ContinueNormalFrequency
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-! The mass gap of the physical spinor Wilson matrix under finite Fourier
compression. The oriented pair comes from the same unitary torus transport. -/
noncomputable section
namespace UV.WilsonCharge
open Matrix Finset UV.FurtherCurvatureShell UV.ExtendCurvaturePotential
open scoped Kronecker ComplexConjugate
variable {ι : Type*} [Fintype ι]
private abbrev Mat (ι : Type*) := Matrix ι ι ℂ
private def form (D : Mat ι) (v : ι→ℂ) : ℂ := star v ⬝ᵥ D *ᵥ v
private def mass (v : ι→ℂ) := ∑ i, ‖v i‖^2

private theorem form_adjoint (D : Mat ι) (v : ι→ℂ) : form Dᴴ v = conj (form D v) := by
  dsimp only [form]
  rw [dotProduct_mulVec,vecMul_conjTranspose,star_star]
  exact star_dotProduct _ _

private theorem form_add (D F : Mat ι) (v : ι→ℂ) : form (D+F) v = form D v+form F v := by
  simp only [form,add_mulVec,dotProduct_add]
private theorem form_sub (D F : Mat ι) (v : ι→ℂ) : form (D-F) v = form D v-form F v := by
  simp only [form,sub_mulVec,dotProduct_sub]
private theorem form_smul (c : ℂ) (D : Mat ι) (v : ι→ℂ) : form (c • D) v = c*form D v := by
  simp only [form,smul_mulVec,dotProduct_smul,smul_eq_mul]

private theorem form_sum {J : Type*} [Fintype J] (D : J → Mat ι) (v : ι→ℂ) :
    form (∑ j, D j) v = ∑ j,form (D j) v := by
  simp only [form,sum_mulVec,dotProduct_sum]

private theorem form_skew (D : Mat ι) (h : Dᴴ = -D) (v : ι→ℂ) : (form D v).re=0 := by
  have q := congrArg Complex.re (form_adjoint D v)
  rw [h] at q
  simp only [form,neg_mulVec,dotProduct_neg, Complex.neg_re,Complex.conj_re] at q
  change (star v ⬝ᵥ D *ᵥ v).re=0
  linarith

private theorem form_upper (U : Mat ι) (contract : ∀ v : ι→ℂ, mass (U *ᵥ v) ≤ mass v) (v : ι→ℂ) :
    (form U v).re ≤ mass v := by
  have each (z y : ℂ) : (conj z*y).re ≤ (‖z‖^2+‖y‖^2)/2 := by
    apply (Complex.re_le_norm _).trans
    rw [norm_mul,RCLike.norm_conj]
    nlinarith [sq_nonneg (‖z‖-‖y‖)]
  calc
    (form U v).re = ∑ i,(conj (v i)*(U *ᵥ v) i).re := Complex.re_sum ..
    _ ≤ ∑ i,(‖v i‖^2+‖(U *ᵥ v) i‖^2)/2 := sum_le_sum fun _ _ => each _ _
    _ = (mass v+mass (U *ᵥ v))/2 := by rw [←sum_div,sum_add_distrib]; rfl
    _ ≤ mass v := by linarith [contract v]

private theorem spinless_form (U : Mat ι) (v : Fin 4×ι→ℂ) :
    form ((1:DiracMatrix) ⊗ₖ U) v = ∑ s, form U (fun i => v (s,i)) := by
  simp [form,dotProduct,mulVec,Fintype.sum_prod_type,one_apply,ite_mul]

private theorem spinless_mass (v : Fin 4×ι→ℂ) : mass v = ∑ s, mass (fun i => v (s,i)) := by
  simp [mass,Fintype.sum_prod_type]

/-- The four-direction hop on spin and momentum slots, before the
inverse principal multiplier. The backward term is the physical adjoint. -/
def kineticBlock (w : ℝ) (h : Fin 4→ℝ) (U : Fin 4→Mat ι) : Mat (Fin 4×ι) :=
  ∑ j, (
    ((1/(2*h j):ℝ):ℂ) • (euclideanGamma j ⊗ₖ (U j-(U j)ᴴ)) -
    ((w/2:ℝ):ℂ) • ((1:DiracMatrix) ⊗ₖ (U j+(U j)ᴴ)))

omit [Fintype ι] in
private theorem spin_skew (j : Fin 4) (U : Mat ι) :
    (euclideanGamma j ⊗ₖ (U-Uᴴ))ᴴ = -(euclideanGamma j ⊗ₖ (U-Uᴴ)) := by
  rw [conjTranspose_kronecker,show (euclideanGamma j)ᴴ = _ from euclideanGamma_isHermitian j,
    conjTranspose_sub,conjTranspose_conjTranspose,←neg_sub U Uᴴ]
  ext i k
  simp
  ring

/-- The hermitian part of the spin hop is bounded below by −4w,
uniformly in real charge, in the four lengths and in the finite set. -/
theorem kinetic_bound {w : ℝ} (hw : 0≤w) (h : Fin 4→ℝ) (U : Fin 4→Mat ι)
    (contract : ∀ j (v : ι→ℂ), (∑ i, ‖((U j).mulVec v) i‖^2) ≤ ∑ i, ‖v i‖^2)
    (v : Fin 4×ι→ℂ) : -4*w*mass v ≤ (form (kineticBlock w h U) v).re := by
  have pair (j : Fin 4) :
      (form ((1:DiracMatrix) ⊗ₖ (U j+(U j)ᴴ)) v).re ≤ 2*mass v := by
    rw [spinless_form,Complex.re_sum,spinless_mass,Finset.mul_sum]
    apply sum_le_sum
    intro s _
    rw [form_add,form_adjoint,Complex.add_re,Complex.conj_re,two_mul]
    exact add_le_add (form_upper _ (contract j) _) (form_upper _ (contract j) _)
  have each (j : Fin 4) : -w*mass v ≤ (form
       (((1/(2*h j):ℝ):ℂ) • (euclideanGamma j ⊗ₖ (U j-(U j)ᴴ)) -
       ((w/2:ℝ):ℂ) • ((1:DiracMatrix) ⊗ₖ (U j+(U j)ᴴ))) v).re := by
    rw [form_sub,form_smul,form_smul,Complex.sub_re,Complex.re_ofReal_mul,Complex.re_ofReal_mul,
      form_skew _ (spin_skew j (U j)) v,mul_zero,zero_sub]
    nlinarith only [mul_le_mul_of_nonneg_left (pair j) hw]
  rw [kineticBlock,form_sum,Complex.re_sum]
  exact (show -4*w*mass v = ∑ _ : Fin 4,-w*mass v by simp; ring).le.trans
    (sum_le_sum fun j _ => each j)

variable [DecidableEq ι]

/-- Quartic principal symbol on the outgoing torus momentum, diagonal
in both the physical spin and Fourier slots. -/
def principalSection (mode : ι→TorusMode) (m w : ℝ) : Mat (Fin 4×ι) :=
  diagonal (fun i => (wilsonPrincipal m w (mode i.2):ℂ))

private theorem principal_form (mode : ι→TorusMode) (m w : ℝ) (v : Fin 4×ι → ℂ) :
    (form (principalSection mode m w) v).re = ∑ i, wilsonPrincipal m w (mode i.2)*‖v i‖^2 := by
  simp only [principalSection,form,mulVec_diagonal,dotProduct,Complex.re_sum,Pi.star_apply,
    Complex.star_def]
  apply sum_congr rfl
  intro i _
  rw [mul_left_comm, mul_comm (conj (v i)) _,Complex.mul_conj,←Complex.sq_norm,
    Complex.re_ofReal_mul,Complex.ofReal_re]

def fullSection (mode : ι→TorusMode) (m w g : ℝ) (h : Fin 4→ℝ) (U : Fin 4→Mat ι) :=
  principalSection mode m w + (g:ℂ) • kineticBlock w h U

theorem principal_lower {m w : ℝ} (hm : 0<m) (hw : 0≤w) (k : TorusMode) :
    m+4*w ≤ wilsonPrincipal m w k := by
  have nn : 0 ≤ ∑ j,(k j:ℝ)^2 := sum_nonneg fun _ _ => sq_nonneg _
  have lower : 1≤(1+∑ j,(k j:ℝ)^2)^2 := by nlinarith [sq_nonneg (∑ j,(k j:ℝ)^2)]
  exact (mul_one (m+4*w)) ▸ mul_le_mul_of_nonneg_left lower (by positivity)

theorem full_section_gap (mode : ι→TorusMode) {m w g : ℝ} (hm : 0<m) (hw : 0≤w)
    (hg : g∈Set.Icc (0:ℝ) 1) (h : Fin 4→ℝ) (U : Fin 4→Mat ι)
    (contract : ∀ j (x : ι→ℂ), (∑ i, ‖((U j).mulVec x) i‖^2) ≤ ∑ i, ‖x i‖^2)
    (v : Fin 4×ι→ℂ) :
    m*(∑ i, ‖v i‖^2) ≤ (star v ⬝ᵥ (fullSection mode m w g h U) *ᵥ v).re := by
  have hp : (m+4*w)*mass v ≤ (form (principalSection mode m w) v).re := by
    rw [principal_form,mass,mul_sum]
    exact sum_le_sum fun _ _ => mul_le_mul_of_nonneg_right (principal_lower hm hw _) (sq_nonneg _)
  have hk := mul_le_mul_of_nonneg_left (kinetic_bound hw h U contract v) hg.1
  have nn : 0≤mass v := sum_nonneg fun _ _ => sq_nonneg _
  have left : 0≤(1-g)*(w*mass v) := mul_nonneg (sub_nonneg.mpr hg.2) (mul_nonneg hw nn)
  change m*mass v ≤ (form (fullSection mode m w g h U) v).re
  rw [fullSection,form_add,form_smul,Complex.add_re,Complex.re_ofReal_mul]
  linarith only [hp,hk,left]

/-- Gap-to-inverse estimate on the entire finite Hilbert space, valid
for every right-hand side, with a constant independent of the cutoff. -/
theorem inverse_from_gap {m : ℝ} (hm : 0<m) (D : Mat ι)
    (gap : ∀ v : ι→ℂ, m*(∑ i, ‖v i‖^2) ≤ (star v ⬝ᵥ D *ᵥ v).re) :
    IsUnit D ∧ ∀ y : ι→ℂ, ‖(WithLp.toLp 2 (D⁻¹ *ᵥ y) : EuclideanSpace ℂ ι)‖ ≤
      ‖(WithLp.toLp 2 y : EuclideanSpace ℂ ι)‖/m := by
  let vec := fun v : ι→ℂ => (WithLp.toLp 2 v : EuclideanSpace ℂ ι)
  have lower (x : ι→ℂ) : m*‖vec x‖ ≤ ‖vec (D *ᵥ x)‖ := by
    by_cases z : ‖vec x‖=0
    · rw [z,mul_zero]; exact norm_nonneg _
    have dist := gap x
    rw [←show ‖vec x‖^2 = ∑ i,‖x i‖^2 from EuclideanSpace.norm_sq_eq _] at dist
    have pair : (star x ⬝ᵥ D *ᵥ x) = inner ℂ (vec x) (vec (D *ᵥ x)) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]; exact dotProduct_comm _ _
    have cs := (Complex.re_le_norm _).trans (norm_inner_le_norm (vec x) (vec (D *ᵥ x)))
    rw [pair] at dist
    exact le_of_mul_le_mul_left (a:=‖vec x‖) (by nlinarith only [dist,cs]) (lt_of_le_of_ne (norm_nonneg _) (Ne.symm z))
  have unit : IsUnit D := by
    apply mulVec_injective_iff_isUnit.mp
    change Function.Injective D.mulVecLin
    apply LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr ?_)
    intro x hx
    change D *ᵥ x=0 at hx
    have b := lower x
    rw [hx,show vec 0 = 0 from rfl,norm_zero] at b
    have q : vec x=0 := norm_eq_zero.mp (le_antisymm (nonpos_of_mul_nonpos_right b hm) (norm_nonneg _))
    exact congrArg (WithLp.ofLp (p:=2)) q
  refine ⟨unit,fun y => (le_div_iff₀ hm).mpr ?_⟩
  have b := lower (D⁻¹ *ᵥ y)
  rw [mulVec_mulVec,mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp unit),one_mulVec] at b
  simpa only [mul_comm m] using b

end UV.WilsonCharge
