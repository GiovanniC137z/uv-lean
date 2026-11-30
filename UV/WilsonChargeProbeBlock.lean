import UV.WilsonChargeVacuumOrders
import UV.WilsonPhotonCorrelation
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-! A finite set of charged probes as a bordered Hilbert–Schmidt
determinant, including the trace correction for its probe block. -/
noncomputable section
namespace UV.WilsonCharge
open MeasureTheory Matrix Filter Finset
open scoped Topology ENNReal ComplexConjugate ComplexInnerProductSpace
variable {I J : Type*}
private theorem block_square (A : Matrix I I ℂ) (B : Matrix I J ℂ) (C : Matrix J I ℂ) (D : Matrix J J ℂ)
    {a b c d : ℝ} (ha : HasSum (fun q : I×I => ‖A q.1 q.2‖^2) a)
    (hb : HasSum (fun q : I×J => ‖B q.1 q.2‖^2) b) (hc : HasSum (fun q : J×I => ‖C q.1 q.2‖^2) c)
    (hd : HasSum (fun q : J×J => ‖D q.1 q.2‖^2) d) :
    HasSum (fun q : (I⊕J)×(I⊕J) => ‖fromBlocks A B C D q.1 q.2‖^2) ((a+b)+(c+d)) := by
  apply (Equiv.sumProdDistrib I J (I⊕J)).symm.hasSum_iff.mp
  apply HasSum.sum
  · apply (Equiv.prodSumDistrib I I J).symm.hasSum_iff.mp
    exact HasSum.sum ha hb
  · apply (Equiv.prodSumDistrib J I J).symm.hasSum_iff.mp
    exact HasSum.sum hc hd

private theorem zero_square {K L : Type*} :
    HasSum (fun q : K×L => ‖(0 : Matrix K L ℂ) q.1 q.2‖^2) 0 := by simp only [Matrix.zero_apply,norm_zero,zero_pow (by decide : 2≠0)]; exact hasSum_zero

private theorem pad_square (J : Type*) (x : HSKernel I) :
    HasSum (fun q : (I⊕J)×(I⊕J) => ‖fromBlocks (matrixEntry x) 0 0 0 q.1 q.2‖^2) (‖x‖^2) := by
  have t : HasSum (fun q : I×I => ‖matrixEntry x q.1 q.2‖^2) (‖x‖^2) := by
    simpa only [matrixEntry,Prod.mk.eta,ENNReal.toReal_ofNat,Real.rpow_two] using lp.hasSum_norm (p:=2) (by norm_num) x
  simpa only [add_zero] using block_square _ _ _ _ t zero_square zero_square zero_square

def padKernel (I J : Type*) : HSKernel I→L[ℂ]HSKernel (I⊕J) :=
  let P : HSKernel I→ₗ[ℂ]HSKernel (I⊕J) := {
    toFun := fun x => ⟨fun q => fromBlocks (matrixEntry x) 0 0 0 q.1 q.2,memℓp_gen (by simpa using (pad_square J x).summable)⟩
    map_add' := fun x y => by
      ext ⟨a,b⟩
      cases a <;> cases b <;> first | rfl | exact (zero_add _).symm
    map_smul' := fun z x => by
      ext ⟨a,b⟩
      cases a <;> cases b <;> first | rfl | exact (mul_zero _).symm }
  P.mkContinuous 1 (fun x => by
    have eq := (lp.hasSum_norm (p:=2) (by norm_num) (P x)).unique (by simpa using pad_square J x)
    simp only [ENNReal.toReal_ofNat,Real.rpow_two] at eq
    exact ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp eq).le.trans_eq (one_mul _).symm)

variable [Fintype J] [DecidableEq J]
def borderMatrix (u v : J→ℓ²(I,ℂ)) : Matrix (I⊕J) (I⊕J) ℂ :=
  fromBlocks 0 (fun i j => v j i) (fun j i => -conj (u j i)) (-1)

private theorem probe_vector_square (x : ℓ²(I,ℂ)) : Summable (fun i => ‖x i‖^2) := by
  simpa using (lp.memℓp x).summable (by norm_num)

set_option maxHeartbeats 530000 in
def probeBorder (u v : J→ℓ²(I,ℂ)) : HSKernel (I⊕J) :=
  let columns : Summable (fun q : J×I => ‖v q.1 q.2‖^2) :=
    (summable_prod_of_nonneg (fun _ => sq_nonneg _)).mpr ⟨fun j => probe_vector_square (v j),(hasSum_fintype _).summable⟩
  let rows : Summable (fun q : J×I => ‖-conj (u q.1 q.2)‖^2) :=
    (summable_prod_of_nonneg (fun _ => sq_nonneg _)).mpr ⟨fun j => by simpa using probe_vector_square (u j),(hasSum_fintype _).summable⟩
  ⟨fun q => borderMatrix u v q.1 q.2,memℓp_gen (by
    simpa only [ENNReal.toReal_ofNat,Real.rpow_two] using
      (block_square (0:Matrix I I ℂ) (fun i j => v j i) (fun j i => -conj (u j i)) (-1)
        zero_square columns.prod_symm.hasSum rows.hasSum (hasSum_fintype _)).summable)⟩

theorem bordered_entry (a : HSKernel I) (u v : J→ℓ²(I,ℂ)) (i j : I⊕J) :
    matrixEntry (padKernel I J a + probeBorder u v) i j =
      fromBlocks (matrixEntry a) (fun i j => v j i) (fun j i => -conj (u j i)) (-1) i j := by
  cases i <;> cases j <;> first | exact add_zero _ | exact zero_add _

theorem bordered_det {K : Type*} [Fintype K] [DecidableEq K] (A : Matrix K K ℂ)
    (U : Matrix J K ℂ) (V : Matrix K J ℂ) (unit : IsUnit (1+A)) (t : ℂ) :
    Complex.exp (t-(Fintype.card J:ℂ))*regularizedDet (fromBlocks A V (-U) (-1)) =
      (Complex.exp t*regularizedDet A)*((U*(1+A)⁻¹)*V).det := by
  letI := unit.invertible
  have id : 1+fromBlocks A V (-U) (-1) = fromBlocks (1+A) V (-U) 0 := by
    rw [←fromBlocks_one,fromBlocks_add]
    simp
  have tr : (fromBlocks A V (-U) (-1)).trace=A.trace-(Fintype.card J:ℂ) := by
    simp only [trace,Matrix.diag,Fintype.sum_sum_type,fromBlocks_apply₁₁,fromBlocks_apply₂₂,
      Matrix.neg_apply,Matrix.one_apply_eq,sum_const,card_univ,nsmul_eq_mul,mul_neg,mul_one,sub_eq_add_neg]
  rw [regularizedDet,regularizedDet,id,det_fromBlocks₁₁,Matrix.invOf_eq_nonsing_inv,Matrix.neg_mul,
    Matrix.neg_mul,zero_sub,neg_neg,tr]
  have expo : Complex.exp (t-(Fintype.card J:ℂ))*Complex.exp (-(A.trace-(Fintype.card J:ℂ)))=
      Complex.exp t*Complex.exp (-A.trace) := by rw [←Complex.exp_add,←Complex.exp_add]; congr 1; ring
  linear_combination ((1+A).det*((U*(1+A)⁻¹)*V).det)*expo

end UV.WilsonCharge
