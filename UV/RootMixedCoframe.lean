import UV.RootVisitIntegrals

/-! Mixed normal coframe on a fixed Euclidean carrier. The signed
tangential component is k₃, with all normal directions retained. -/
noncomputable section
open MeasureTheory Real Matrix
namespace UV.RootVisits

variable {ι : Type*} [Fintype ι]

def shear (v : ι → ℝ) : Matrix (Fin 4) ι ℝ :=
  Matrix.of (fun i j => if i=3 then -v j else 0)

theorem coframe_det [DecidableEq ι] (v : ι → ℝ) :
    Matrix.det (Matrix.fromBlocks (1 : Matrix (Fin 4) (Fin 4) ℝ) (shear v)
      0 (1 : Matrix ι ι ℝ)) = 1 := by
  rw [Matrix.det_fromBlocks_zero₂₁,Matrix.det_one,Matrix.det_one,mul_one]

theorem dual_shift (v z : ι → ℝ) (p : Fin 4 → ℝ) (k : ι → ℝ) (u : Fin 4 → ℝ) :
    (∑ i, p i*(u i+(shear v).mulVec z i)) +
      (∑ a, (k a+v a*p 3)*z a) = (∑ i, p i*u i) + ∑ a, k a*z a := by
  simp only [mul_add,Finset.sum_add_distrib,shear,mulVec,dotProduct,Matrix.of_apply,
    ite_mul,zero_mul,mul_ite,mul_zero,add_mul,Finset.mul_sum]
  ring_nf
  simp [mul_comm,mul_left_comm]
  ring

def symbolWave (v z : ι → ℝ) (t k : ℝ) (ξ : ι → ℝ) : ℂ :=
  Complex.exp (-(t:ℂ) * (∑ i, ((ξ i:ℂ) + ↑(v i*k))^2) +
    Complex.I * (∑ i, (ξ i:ℂ)*z i))

def phase (v z : ι → ℝ) (k : ℝ) : ℂ :=
  Complex.exp (-Complex.I*k*↑(∑ i, v i*z i))

theorem split_wave (v z : ι → ℝ) (t k : ℝ) (ξ : ι → ℝ) :
    symbolWave v z t k ξ =
      ∏ i, Complex.exp (-(t:ℂ)*((ξ i:ℂ)+↑(v i*k))^2+Complex.I*(ξ i:ℂ)*z i) := by
  rw [symbolWave,←Complex.exp_sum,Finset.sum_add_distrib,Finset.mul_sum,Finset.mul_sum]
  congr 2
  exact Finset.sum_congr rfl (fun _ _ => (mul_assoc _ _ _).symm)

theorem phase_prod (v z : ι → ℝ) (k : ℝ) :
    (∏ i, Complex.exp (-Complex.I*↑(v i*k)*z i)) = phase v z k := by
  rw [phase,←Complex.exp_sum,Complex.ofReal_sum,Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl (fun i _ => ?_)
  push_cast
  ring

theorem phase_closes {α : Type*} (s : Finset α) (v : ι → ℝ) (z : α → ι → ℝ) (k : ℝ)
    (hz : ∀ i, ∑ a ∈ s, z a i = 0) : ∏ a ∈ s, phase v (z a) k = 1 := by
  unfold phase
  rw [←Complex.exp_sum,←Finset.mul_sum,←Complex.ofReal_sum,Finset.sum_comm]
  simp [←Finset.mul_sum,hz]

end UV.RootVisits
