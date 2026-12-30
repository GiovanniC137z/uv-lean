import UV.AngularFrame
import UV.KineticInsertion

/-! The Pauli kinetic root in a fixed spin frame and its equal-energy
Dirac comparison. The spin slots remain matrix-valued. -/
noncomputable section
namespace UV.KineticInsertion
open UV.VariationFinish UV.RestContact UV.PauliCut Matrix Complex
open scoped Matrix

def spinNum (q p ε : Fin 3 → ℝ) : Two :=
  (((q+p) ⬝ᵥ ε : ℝ):ℂ) • (1:Two) + I • sigma ((q-p) ⨯₃ ε)

set_option maxHeartbeats 1800000 in
theorem pauli_sum (q p ε : Fin 3 → ℝ) :
    sigma q * sigma ε + sigma ε * sigma p = spinNum q p ε := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [spinNum,sigma,mul_apply,Fin.sum_univ_succ,cross_apply,dotProduct,one_apply] <;>
    ring_nf <;> simp [Complex.I_sq] <;> ring

theorem kinetic_spin {R : Type*} [Ring R] (d : CoreVariation R) (el : R →+ Two)
    (K Z P A : R) (p k ε : Fin 3 → ℝ) (a e h : ℂ)
    (E E' : ℝ) (hp : 0 < E) (hp' : 0 < E')
    (hs : K*K = (P-A)*(P-A)+Z) (hz : d.d Z = 0) (hf : d.d P = 0)
    (hA : el (d.d A) = (a*e*h) • sigma ε)
    (hl : ∀ X, el (K*X) = (E':ℂ) • el X) (hr : ∀ X, el (X*K) = (E:ℂ) • el X)
    (hlp : ∀ X, el ((P-A)*X) = sigma (p+k)*el X)
    (hrp : ∀ X, el (X*(P-A)) = el X*sigma p) :
    el (d.d K) = (-a*e*h / ((E':ℂ)+E)) • spinNum (p+k) p ε := by
  have he := congrArg el (square_on_core d d K _ Z hs hz).1
  simp only [map_add,hl,hr,d.product,map_sub,hf,zero_sub,hlp,hrp,map_neg,hA] at he
  have hn : (E':ℂ)+E ≠ 0 := by exact_mod_cast (add_pos hp' hp).ne'
  rw [←add_smul] at he
  rw [←inv_smul_smul₀ hn (el (d.d K)),he,←pauli_sum,div_eq_mul_inv]
  simp only [neg_mul, mul_neg,Matrix.smul_mul,Matrix.mul_smul,smul_add,smul_neg,smul_smul]
  module

def freeFrame (p : Fin 3 → ℝ) (E m : ℝ) : SpinFrame :=
  (Real.sqrt ((E+m)/(2*E)):ℂ) • fromRows (1:Two) (((E:ℂ)+m)⁻¹ • sigma p)

theorem elastic (q p ε : Fin 3 → ℝ) (E m : ℝ) (hp : 0 < E) (hm : 0 < m) :
    (freeFrame q E m)ᴴ * (fromBlocks 0 (sigma ε) (sigma ε) 0 : Op) * freeFrame p E m =
      (2*(E:ℂ))⁻¹ • spinNum q p ε := by
  have hk : (Real.sqrt ((E+m)/(2*E)):ℂ)*(Real.sqrt ((E+m)/(2*E)):ℂ)
      * ((E:ℂ)+m)⁻¹ = (2*(E:ℂ))⁻¹ := by
    rw [←Complex.ofReal_mul,Real.mul_self_sqrt (by positivity)]
    have ht : (E:ℂ)+m ≠ 0 := by exact_mod_cast (add_pos hp hm).ne'
    push_cast
    rw [div_eq_mul_inv,mul_right_comm,mul_inv_cancel₀ ht,one_mul]
  rw [←pauli_sum,freeFrame,freeFrame]
  simp only [conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, star_inv₀,
    Complex.star_def,Complex.conj_ofReal,map_add,conjTranspose_fromRows_eq_fromCols_conjTranspose,
    AngularFrame.sig_herm,conjTranspose_one,fromCols_mul_fromBlocks,fromCols_mul_fromRows,
    Matrix.mul_zero,Matrix.one_mul,Matrix.mul_one,add_zero,zero_add]
  rw [←smul_add,smul_smul,hk]

end UV.KineticInsertion
