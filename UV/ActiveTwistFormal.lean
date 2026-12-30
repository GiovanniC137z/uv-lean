import UV.ActiveTwistCorrection

/-! Two independent source directions in the formal expansion, with no
operator-norm smoothness required. Work modulo u² and v². Each component
is the coefficient of 1, u, v or uv, in that order. -/
noncomputable section
namespace UV.ActiveTwist
variable {A : Type*} [Ring A] [Algebra ℝ A]

structure PairJet (A : Type*) where
  base : A
  first : A
  second : A
  mixed : A

def ordered (a b : PairJet A) : PairJet A :=
  ⟨a.base*b.base, a.first*b.base+a.base*b.first, a.second*b.base+a.base*b.second,
   a.mixed*b.base+a.first*b.second+a.second*b.first+a.base*b.mixed⟩

def expTwo (x : PairJet A) : PairJet A :=
  ⟨1,x.first,x.second,x.mixed+(1/2:ℝ) • (ordered x x).mixed⟩

/-- A lifted insertion with no constant or linear term squares to zero in
the quotient. The exponential therefore terminates at the linear term in X. -/
theorem formal_change (D : PairJet A) (X : A) :
    let x : PairJet A := ⟨0,0,0,(1/2:ℝ) • X⟩
    let y := expTwo x
    let F := ordered (ordered y D) y
    ordered x x = ⟨0,0,0,0⟩ ∧ F.base=D.base ∧ F.first=D.first ∧ F.second=D.second ∧
      F.mixed-D.mixed=(1/2:ℝ) • (X*D.base+D.base*X) := by
  simp only [expTwo,ordered,zero_mul,mul_zero,one_mul,mul_one,add_zero,zero_add,smul_zero,
    smul_mul_assoc,mul_smul_comm,smul_add]
  exact ⟨trivial,trivial,trivial,trivial,by abel⟩

end UV.ActiveTwist
