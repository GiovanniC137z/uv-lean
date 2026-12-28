import UV.ZeroKuboTwist

/-! Resolvent differences before tracing. Both placements of two Wilson variations and the contact difference enter with their exact signs. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.FiniteHop

set_option maxHeartbeats 1500000

open Matrix
open scoped ComplexConjugate

variable {I : Type} [Fintype I] [DecidableEq I]
def response (A : Mat I) (t : ℝ) := inverseAt A t*A

theorem inverse_right {A : Mat I} (h : Skew A) (t : ℝ) :
    inverseAt A t+(t:ℂ) • (inverseAt A t*A)=1 := by
  simpa only [compressedPencil,mul_add,mul_one,Matrix.mul_smul] using left_inverse h t

theorem inverse_left {A : Mat I} (h : Skew A) (t : ℝ) :
    inverseAt A t+(t:ℂ) • (A*inverseAt A t)=1 := by
  simpa only [compressedPencil,add_mul,one_mul,smul_mul_assoc] using right_inverse h t

theorem inverse_diff {A B : Mat I} (h : Skew A) (k : Skew B) (t : ℝ) :
    inverseAt B t - inverseAt A t =
      -(t:ℂ) • (inverseAt A t*(B-A)*inverseAt B t) := by
  have hx : compressedPencil A t - compressedPencil B t = -(t:ℂ) • (B-A) := by
    unfold compressedPencil
    rw [neg_smul,smul_sub]
    abel
  rw [←smul_mul_assoc,←Matrix.mul_smul,←hx,mul_sub,sub_mul,left_inverse h,
    Matrix.mul_assoc,right_inverse k,mul_one,one_mul]

theorem response_diff {A B : Mat I} (h : Skew A) (k : Skew B) (t : ℝ) :
    response B t - response A t = inverseAt A t*(B-A)*inverseAt B t := by
  unfold response
  have he : B*inverseAt B t = inverseAt B t*B := by
    have hx : B*compressedPencil B t=compressedPencil B t*B := by
      simp only [compressedPencil,mul_add,add_mul,mul_one,one_mul,Matrix.mul_smul,smul_mul_assoc]
    calc
      _ = (inverseAt B t*compressedPencil B t)*(B*inverseAt B t) := by rw [left_inverse k,one_mul]
      _ = _ := by rw [←Matrix.mul_assoc,Matrix.mul_assoc _ _ B,←hx,←Matrix.mul_assoc,
        Matrix.mul_assoc,right_inverse k,mul_one]
  have hc := congrArg (fun x : Mat I => x*(inverseAt B t*B)) (inverse_right h t)
  have hd := congrArg (fun x : Mat I => inverseAt A t*A*x) (inverse_right k t)
  dsimp only at hc hd
  rw [add_mul,smul_mul_assoc,one_mul] at hc
  rw [mul_add,Matrix.mul_smul,mul_one] at hd
  rw [mul_sub,sub_mul,Matrix.mul_assoc _ B,he]
  calc
    _ = (inverseAt A t*(inverseAt B t*B)+(t:ℂ) • (inverseAt A t*A*(inverseAt B t*B))) -
        (inverseAt A t*A*inverseAt B t + (t:ℂ) • (inverseAt A t*A*(inverseAt B t*B))) := by
      rw [hc,hd]
    _ = _ := by abel

def double (D J : Mat I) := D*J*D

theorem response_expand {A B : Mat I} (h : Skew A) (k : Skew B) (t : ℝ) :
    response B t - response A t =
      inverseAt A t*((B-A)-(t:ℂ) • double (B-A) (inverseAt B t))*inverseAt A t := by
  have hh := inverse_diff k h t
  rw [show A-B= -(B-A) by abel,mul_neg,neg_mul,smul_neg,neg_smul,neg_neg] at hh
  rw [response_diff h k]
  unfold double
  conv_rhs => rw [mul_sub,sub_mul,Matrix.mul_smul,smul_mul_assoc]
  have hc := congrArg (fun x : Mat I => inverseAt A t*(B-A)*x) hh
  dsimp only at hc
  rw [mul_sub,Matrix.mul_smul] at hc
  simp only [Matrix.mul_assoc] at hc ⊢
  exact eq_sub_of_sub_eq' hc

end UV.SlabPhoton.FiniteHop
