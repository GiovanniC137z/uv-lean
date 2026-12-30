import UV.SquareDirectional
import UV.SquareBridge

/-! The W integral of the ordered Clifford trace at each fixed U and V, including the tensor contribution from the transverse scalar products. -/

noncomputable section
open Real Set Filter MeasureTheory
open scoped ENNReal Topology RealInnerProductSpace
namespace UV.ClosedSquare
open UV.MarkedPhoton MvPolynomial



def spinPoly (σ : ℝ) (u v : V) : Poly :=
  C (σ^4/4) * (C (bare u v) + R^2 + C (2*(radius u+radius v))*R -
    C 4*(Y u^2+Y v^2))

theorem eval_spin (σ : ℝ) (u v w : V) :
    eval w (spinPoly σ u v) = spin σ u v w := by
  simp only [spinPoly,map_mul,map_add,map_sub,map_pow,eval_C,eR,eY,spin_chart,relative]

theorem spin_average (σ : ℝ) (u v : V) :
    Integrable (spin σ u v) standard ∧
    (∫ w,spin σ u v w ∂standard)=σ^4/4*F u v := by
  have he : spin σ u v=fun w => eval w (spinPoly σ u v) :=
    (funext (eval_spin σ u v)).symm
  rw [he]
  refine ⟨osPolynomial_integrable _ _,?_⟩
  change mean (spinPoly σ u v)=_
  rw [spinPoly,mean_scale,map_sub,map_add,map_add,mean_scalar,R2,mean_scale,R1,mean_scale,
    map_add,Y2,Y2,F]
  ring

theorem trace_average {σ : ℝ} (hσ : 0<σ) (u v : V) :
    4*(∫ w,(trace (z1 σ u v w) (z2 σ u v w) (z3 σ u v w)
        (z4 σ u v w)).re ∂standard)/σ^4 = F u v := by
  simp_rw [clifford,Complex.ofReal_re]
  change 4*(∫ w,spin σ u v w ∂standard)/σ^4=_
  rw [(spin_average σ u v).2]
  field_simp

def mark (v : V) := ![v 1,-v 0,0,0]
def gram (u v : V) := radius u * radius v - dot u v^2
def P (s : ℝ) := s^2-28*s+96

theorem dot_mark (u v : V) : dot (mark v) u=oriented u v := by
  simp [mark,dot,Fin.sum_univ_succ,oriented]; ring
theorem mark_orth (v : V) : dot v (mark v)=0 := by
  rw [dot_comm,dot_mark,oriented]; ring
theorem mark_sq (v : V) : radius (mark v)=(v 0)^2+(v 1)^2 := by
  simp [mark,radius,dot,Fin.sum_univ_succ]; ring

def conditional (v : V) : Poly := R^2+C (4-6*radius v)*R+
  C (radius v^2+4*radius v+24)+C 4*Y v^2

theorem eval_conditional (u v : V) : eval u (conditional v)=F u v := by
  simp only [conditional,map_add,map_mul,map_pow,eval_C,eR,eY,F,bare,dot_comm v u]
  ring

theorem conditional_direction (v a : V) :
    mean (conditional v * Y a^2) = P (radius v)*radius a+8*dot v a^2 := by
  rw [conditional,add_mul,add_mul,add_mul,mul_assoc (C 4),mul_assoc (C (4-6*radius v)),
    map_add,map_add,map_add,RRY,mean_scale,RY,mean_scale,Y2,mean_scale,cross,P]
  ring

theorem conditional_radius (v : V) :
    mean (conditional v * R)=4*P (radius v)+8*radius v := by
  rw [conditional,add_mul,add_mul,add_mul,←pow_succ,mul_assoc (C 4),mul_comm (Y v^2),
    mul_assoc (C (4-6*radius v)),←sq,map_add,map_add,map_add,R3,mean_scale,R2,
    mean_scale,R1,mean_scale,RY,P]
  ring

end UV.ClosedSquare
