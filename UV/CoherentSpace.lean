import UV.CoherentMaximum

/-! All spatial second derivatives are taken in the physical coordinates of the oscillator. The ground state and its translates use the same normalization. -/

noncomputable section
open Real Set Filter MeasureTheory
open scoped ENNReal Topology RealInnerProductSpace
namespace UV.CoherentVisit
open UV.SewnOverlap
variable {n h : ℕ} {w T : ℝ}



open Complex (I)
def mass (w : ℝ) (n : ℕ) := (π/w)^((n:ℝ)/2)
def normC (w : ℝ) (n : ℕ) := (√(mass w n))⁻¹
def energy (w : ℝ) (n : ℕ) := n*w/2
def state (w : ℝ) (k x : Space n) :=
  (normC w n:ℂ)*Complex.exp (((-w*‖x‖^2/2:ℝ):ℂ)+↑⟪x,k⟫*I)
def J (w : ℝ) (k x : Space n) (i : Fin n) (h : ℝ) :=
  (-w:ℂ)*(x i+h)+k i*I

theorem shift_exp (w : ℝ) (k x : Space n) (i : Fin n) (s : ℝ) :
    state w k (x+s • axis i) = state w k x *
      Complex.exp (((-w*(x i*s+s^2/2):ℝ):ℂ)+↑(s*k i)*I) := by
  rw [state,state,mul_assoc,←Complex.exp_add,norm_add_sq_real,
    real_inner_smul_right,inner_add_left,real_inner_smul_left,norm_smul]
  simp only [axis,EuclideanSpace.inner_single_left,EuclideanSpace.inner_single_right,
    one_mul,mul_one,EuclideanSpace.norm_single,norm_one,Real.norm_eq_abs,sq_abs,
    conj_trivial]
  congr 2
  push_cast
  ring

theorem state_d (w : ℝ) (k x : Space n) (i : Fin n) (s : ℝ) :
    HasDerivAt (fun y => state w k (x+y • axis i)) (J w k x i s*state w k (x+s • axis i)) s := by
  simp_rw [shift_exp]
  have H := hasDerivAt_id' s
  convert (((((H.const_mul (x i)).add ((H.pow 2).div_const 2)).const_mul (-w)).ofReal_comp.add
    ((H.mul_const (k i)).ofReal_comp.mul_const I)).cexp.const_mul (state w k x)) using 1
  simp only [J,Pi.add_apply,Pi.pow_apply]
  push_cast
  ring

theorem state_dd (w : ℝ) (k x : Space n) (i : Fin n) :
    HasDerivAt (fun y => J w k x i y * state w k (x+y • axis i))
      ((J w k x i 0 ^ 2-w)*state w k x) 0 := by
  have hJ : HasDerivAt (J w k x i) (-w:ℂ) 0 := by
    convert ((((hasDerivAt_id' (0:ℝ)).ofReal_comp.const_add (↑(x i):ℂ)).const_mul
      (-w:ℂ)).add_const (↑(k i)*I)) using 1
    simp
  convert hJ.mul (state_d w k x i 0) using 1
  rw [zero_smul,add_zero]
  ring

theorem J_sum (w : ℝ) (k x : Space n) :
    ∑ i, (J w k x i 0^2 - w) =
      ((w^2*‖x‖^2-‖k‖^2-n*w:ℝ):ℂ) - 2*w*⟪x,k⟫*I := by
  have e (i : Fin n) : J w k x i 0^2 = (↑(w^2*x i^2-k i^2:ℝ):ℂ) - 2*w*(k i*x i:ℝ)*I := by
    unfold J
    push_cast
    rw [add_zero,add_sq,mul_pow (k i:ℂ),Complex.I_sq]
    ring
  simp_rw [e]
  rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib,←Complex.ofReal_sum,
    Finset.sum_sub_distrib,←Finset.mul_sum,←Finset.sum_mul,←Finset.mul_sum,←Complex.ofReal_sum,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq,PiLp.inner_apply]
  simp only [Real.norm_eq_abs,sq_abs,RCLike.inner_apply,conj_trivial]
  push_cast
  ring

end UV.CoherentVisit
