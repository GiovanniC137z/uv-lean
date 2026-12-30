import UV.SquareClifford

/-! The three orthogonal closure coordinates of the four-step bridge. Restoring the scale fixes both the oriented area and the normalization of the ordered trace. -/

noncomputable section
open Real Set Filter MeasureTheory
open scoped ENNReal Topology RealInnerProductSpace
namespace UV.ClosedSquare
open UV.MarkedPhoton MvPolynomial



def z1 (σ : ℝ) (u v w : V) : V := (σ/2) • (u-v+w)
def z2 (σ : ℝ) (u v w : V) : V := (σ/2) • (u+v-w)
def z3 (σ : ℝ) (u v w : V) : V := (σ/2) • (-u+v+w)
def z4 (σ : ℝ) (u v w : V) : V := (σ/2) • (-u-v-w)

theorem close (σ : ℝ) (u v w : V) :
    z1 σ u v w + z2 σ u v w + z3 σ u v w + z4 σ u v w=0 := by
  ext i
  simp [z1,z2,z3,z4]; ring

theorem recover (σ : ℝ) (u v w : V) :
    z1 σ u v w + z2 σ u v w=σ • u ∧
    z2 σ u v w + z3 σ u v w=σ • v ∧
    z1 σ u v w - z2 σ u v w + z3 σ u v w - z4 σ u v w=(2*σ) • w := by
  refine ⟨?_,?_,?_⟩ <;> ext i <;> simp [z1,z2,z3,z4] <;> ring

def edge (x z : V) := (x 0+z 0/2)*z 1
def area (x y z t : V) := edge 0 x + edge x y + edge (x+y) z + edge (x+y+z) t
def oriented (u v : V) := u 0*v 1 - u 1*v 0

theorem area_chart (σ : ℝ) (u v w : V) :
    area (z1 σ u v w) (z2 σ u v w) (z3 σ u v w) (z4 σ u v w)=σ^2/2*oriented u v := by
  simp [area,edge,oriented,z1,z2,z3,z4]
  ring

theorem dot_add (x y z : V) : dot x (y+z)=dot x y+dot x z := by
  simp [dot,mul_add,Finset.sum_add_distrib]
theorem dot_sub (x y z : V) : dot x (y-z)=dot x y-dot x z := by
  simp [dot,mul_sub,Finset.sum_sub_distrib]
theorem dot_neg (x y : V) : dot x (-y)= - dot x y := by simp [dot]
theorem dot_mul (x y : V) (c : ℝ) : dot x (c • y)=c*dot x y := by
  simp [dot,Finset.mul_sum,mul_left_comm]

def spin (σ : ℝ) (u v w : V) :=
  ordered (z1 σ u v w) (z2 σ u v w) (z3 σ u v w) (z4 σ u v w)
def bare (u v : V) := radius u^2+radius v^2-6*radius u*radius v+4*dot u v^2
def relative (u v w : V) :=
  bare u v + radius w^2 + 2*(radius u+radius v)*radius w - 4*(dot u w^2+dot v w^2)
def F (u v : V) := bare u v+4*radius u+4*radius v+24

theorem spin_chart (σ : ℝ) (u v w : V) :
    spin σ u v w = σ^4/4*relative u v w := by
  have da (x y z : V) : dot (x+y) z=dot x z+dot y z :=
    by rw [dot_comm,dot_add,dot_comm z x,dot_comm z y]
  have ds (x y z : V) : dot (x-y) z=dot x z-dot y z :=
    by rw [dot_comm,dot_sub,dot_comm z x,dot_comm z y]
  have dn (x y : V) : dot (-x) y= -dot x y := by rw [dot_comm,dot_neg,dot_comm]
  have dm (x y : V) (c : ℝ) : dot (c • x) y=c*dot x y := by rw [dot_comm,dot_mul,dot_comm]
  simp only [spin,ordered,z1,z2,z3,z4,relative,bare,radius,dot_mul,dot_add,dot_sub,dot_neg,
    dm,da,ds,dn,dot_comm w v,dot_comm w u,dot_comm v u]
  ring

end UV.ClosedSquare
