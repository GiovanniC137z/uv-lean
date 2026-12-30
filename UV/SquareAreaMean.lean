import UV.SquareSpinAverage

/-! The oriented plane and total Gram determinant are evaluated independently by the Gaussian Stein identity. Their quotient includes the six equivalent coordinate planes. -/

noncomputable section
open Real Set Filter MeasureTheory
open scoped ENNReal Topology RealInnerProductSpace
namespace UV.ClosedSquare
open UV.MarkedPhoton MvPolynomial



theorem F_area (v : V) :
    (∫ u,F u v * oriented u v^2 ∂standard)=P (radius v)*radius (mark v) := by
  have he := conditional_direction v (mark v)
  rw [mark_orth] at he
  change (∫ u,eval u (conditional v * Y (mark v)^2) ∂standard) = _ at he
  simpa only [map_mul,map_pow,eval_conditional,eY,dot_mark,ne_eq,OfNat.ofNat_ne_zero,
    not_false_eq_true,zero_pow,mul_zero,add_zero] using he

theorem F_gram (v : V) :
    (∫ u,F u v * gram u v ∂standard) = 3*P (radius v)*radius v := by
  let p := C (radius v)*(conditional v * R) - conditional v * Y v^2
  have he (u : V) : F u v * gram u v=eval u p := by
    simp only [p,gram,map_sub,map_mul,map_pow,eval_C,eR,eval_conditional,eY,dot_comm v u];ring
  simp_rw [he]
  change mean p=_
  rw [show mean p = _ from map_sub mean _ _,mean_scale,conditional_radius,conditional_direction]
  unfold radius
  ring

def Ppoly := R^2-C 28*R+C 96
theorem eval_Ppoly (v : V) : eval v Ppoly=P (radius v) := by
  simp only [Ppoly,P,map_pow,map_mul,map_sub,map_add,eval_C,eR]

theorem PR : mean (Ppoly*R)= -96 := by
  rw [Ppoly,add_mul,sub_mul,←pow_succ,mul_assoc,←sq,map_add,map_sub,R3,mean_scale,R2,mean_scale,R1]
  norm_num

theorem PY (a : V) : mean (Ppoly*Y a^2)= -24 * radius a := by
  rw [Ppoly,add_mul,sub_mul,mul_assoc (C 28),map_add,map_sub,RRY,mean_scale,RY,mean_scale,Y2]
  ring

theorem P_coordinate (i : Fin 4) : mean (Ppoly * X i^2) = -24 := by
  let e : V := Pi.single i 1
  have he : Y e=X i := by simp [e,Y,Pi.single_apply,ite_mul]
  have hr : radius e=1 := by simp [e,radius,dot,Pi.single_apply]
  simpa only [he,hr,mul_one] using PY e

theorem gram_average :
    (∫ v, ∫ u,F u v * gram u v ∂standard ∂standard) = -288 := by
  simp_rw [F_gram,mul_assoc,integral_const_mul,← eval_Ppoly]
  have he : (∫ v,eval v Ppoly*radius v ∂standard)=mean (Ppoly*R) := by
    change _ = ∫ v,eval v (Ppoly*R) ∂standard
    simp only [map_mul,eR]
  rw [he,PR]
  norm_num

theorem area_average :
    (∫ v, ∫ u,F u v * oriented u v^2 ∂standard ∂standard) = -48 := by
  have he (v : V) : P (radius v) * radius (mark v)=eval v (Ppoly * (X 0^2+X 1^2)) := by
    simp only [mark_sq,map_mul,map_add,map_pow,eval_X,eval_Ppoly]
  simp_rw [F_area,he]
  change mean (Ppoly * (X 0^2+X 1^2))=_
  rw [mul_add,map_add,P_coordinate,P_coordinate]
  norm_num

end UV.ClosedSquare
