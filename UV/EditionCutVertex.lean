import UV.EditionCutLink

/-! First variation of the rectangle at symmetric pole momenta. The
formula contracts each complex entry of an antisymmetric spin matrix.
The unneeded GT component of the variation is left arbitrary. -/
noncomputable section
namespace UV.EditionCut
open Real
variable {n : ℕ} (b : Axes n) (L ω p : ℝ) (j : Fin 3)

def delta (i : Fin 4) : ℂ := -2 * A b L ω p i

def variation (z : ℂ) : Fin 4 → ℂ :=
  Fin.cases z (fun i => Complex.I * C b L ω p i j)

theorem contracted (σ : Fin 4 → Fin 4 → ℂ) (skew : ∀ i, σ i 0 = - σ 0 i)
    (z : ℂ) :
    let d := delta b L ω p
    let q := variation b L ω p j z
    Complex.I/(4*(L:ℂ)^3) *
      (∑ i, ∑ k, σ i k * (d i * q k - q i * d k)) =
    (mark b L ω p j : ℂ) * σ 0 j.succ := by
  intro d q
  have hd (i : Fin 3) : d i.succ = 0 := by
    simp only [d,delta,A,cross_A b L ω p i cos,Complex.ofReal_zero,mul_zero]
  have hq (i : Fin 3) (h : i ≠ j) : q i.succ = 0 := by
    simp only [q,variation,Fin.cases_succ,C,cross_C b L ω p i j h cos,Complex.ofReal_zero,mul_zero]
  rw [Fin.sum_univ_succ]
  simp only [Fin.sum_univ_succ (n:=3),hd,mul_zero,zero_mul,sub_zero,zero_sub,
    mul_comm (q 0) (d 0),sub_self,neg_zero,Finset.sum_const_zero,zero_add,add_zero]
  rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _)
      (fun i _ h => by rw [hq i h]; ring),
    Finset.sum_eq_single_of_mem j (Finset.mem_univ _)
      (fun i _ h => by rw [hq i h]; ring),skew]
  simp only [d,q,variation,Fin.cases_succ,delta,mark]
  push_cast
  field_simp
  ring_nf
  simp [Complex.I_sq]

end UV.EditionCut
