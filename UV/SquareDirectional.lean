import UV.SquareMoments

/-! Euler and directional differentiation reduce all moments needed for the conditional spin trace and oriented area. -/

noncomputable section
open Real Set Filter MeasureTheory
open scoped ENNReal Topology RealInnerProductSpace
namespace UV.ClosedSquare
open UV.MarkedPhoton MvPolynomial



def contraction (b : Fin 4 → Poly) (p : Poly) := ∑ i,b i*pderiv i p
def Euler := contraction X
def diff (x : V) := contraction (fun i => C (x i))

theorem con_mul (b : Fin 4 → Poly) (p q : Poly) :
    contraction b (p*q) = contraction b p*q+p*contraction b q := by
  simp only [contraction,pderiv_mul,Finset.sum_mul,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring
theorem Euler_mul (p q : Poly) : Euler (p*q)=Euler p*q+p*Euler q := con_mul _ _ _
theorem diff_mul (x : V) (p q : Poly) : diff x (p*q)=diff x p*q+p*diff x q := con_mul _ _ _

theorem Euler_Y (x : V) : Euler (Y x)=Y x := by
  unfold Euler contraction
  simp_rw [dY]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem Euler_R : Euler R=2*R := by
  unfold Euler contraction
  simp_rw [dR]
  rw [R,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem diff_Y (x y : V) : diff x (Y y)=C (dot x y) := by
  unfold diff contraction
  simp_rw [dY]
  simp [dot]

theorem signed (x y : V) : mean (Y x*Y y)=dot x y := by
  rw [show mean (Y x*Y y)=mean (diff x (Y y)) from linear_stein x _,diff_Y,mean_scalar]

theorem cross (x y : V) :
    mean (Y x^2 * Y y^2)=radius x*radius y+2*(dot x y)^2 := by
  have hd : diff x (Y x*(Y y*Y y)) =
      C (radius x)*(Y y*Y y)+C (2*dot x y)*(Y x*Y y) := by
    simp only [diff_mul,diff_Y,map_mul,radius,map_ofNat]
    ring
  rw [sq,sq,mul_assoc,show mean (Y x*(Y x*(Y y*Y y)))=mean (diff x (Y x*(Y y*Y y)))
    from linear_stein _ _,hd,map_add,mean_scale,mean_scale,signed,signed,radius]
  unfold radius
  ring

theorem recur {p : Poly} {d : ℝ} (e : Euler p=C d*p) :
    mean (R*p)=(4+d)*mean p := by
  rw [radial_stein,show (∑ i,X i*pderiv i p)=_ from e,mean_scale,add_mul]

theorem R1 : mean R=4 := by
  have h := radial_stein 1
  simpa [mean1] using h

theorem R2 : mean (R^2)=24 := by
  rw [sq,recur (d:=2) (by simpa using Euler_R),R1]
  norm_num

theorem R3 : mean (R^3)=192 := by
  have e : Euler (R^2) = C 4*R^2 := by
    rw [sq,Euler_mul,Euler_R,map_ofNat]
    ring
  rw [pow_succ',recur e,R2]
  norm_num

theorem Y2 (x : V) : mean (Y x^2)=radius x := by rw [sq,signed,radius]
theorem RY (x : V) : mean (R*Y x^2)=6*radius x := by
  have e : Euler (Y x^2) = C 2 * Y x^2 := by
    rw [sq,Euler_mul,Euler_Y,map_ofNat];ring
  rw [recur e,Y2];norm_num
theorem RRY (x : V) : mean (R^2*Y x^2)=48*radius x := by
  have e : Euler (R*Y x^2) = C 4 * (R*Y x^2) := by
    rw [sq,Euler_mul,Euler_R,Euler_mul,Euler_Y,map_ofNat];ring
  rw [sq,mul_assoc,recur e,RY];ring

end UV.ClosedSquare
