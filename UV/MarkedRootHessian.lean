import UV.MarkedRootCarrier

/-! Fourier vertices of the marked Cartan root Hessian on a fixed Euclidean
carrier. The flat connection and all momentum shifts appear before taking
the two probe variations. -/
noncomputable section
open MeasureTheory Real Set UV.SectorPlane
open scoped RealInnerProductSpace
namespace UV.MarkedRoot

/-- Fourier coefficient of Dⱼ/i in two marked plane waves. The real probe
parameters include the root sign and electric charge. -/
def derivativeMode {b : NormalReciprocalBasis} (a : OSFourSpace) (p q : NormalReciprocalLattice b)
    (v w : UnitVector OSFourSpace) (z y : ℝ) (i : Fin 4)
    (f : NormalReciprocalLattice b → ℝ) (k : NormalReciprocalLattice b) :=
  ((k:OSFourSpace) i+a i)*f k+z*v.val i*f (k-p)+y*w.val i*f (k-q)

def covariantSquare {b : NormalReciprocalBasis} (a : OSFourSpace) (p q : NormalReciprocalLattice b)
    (v w : UnitVector OSFourSpace) (z y : ℝ) (f : NormalReciprocalLattice b → ℝ) (k : NormalReciprocalLattice b) :=
  ∑ i,derivativeMode a p q v w z y i (derivativeMode a p q v w z y i f) k

/-- Actual two-probe polynomial of the covariant kinetic square. It
includes both orderings of the mixed contact and the diagonal contact
from either probe. Equal and opposite momenta are allowed. -/
theorem covariant_square_marks {b : NormalReciprocalBasis} (a : OSFourSpace) (p q : NormalReciprocalLattice b)
    (v w : UnitVector OSFourSpace) (z y : ℝ) (f : NormalReciprocalLattice b → ℝ) (k : NormalReciprocalLattice b) :
    covariantSquare a p q v w z y f k =
      ‖(k:OSFourSpace)+a‖^2*f k +
      z*⟪(k:OSFourSpace)+a+((k:OSFourSpace)+a)-(p:OSFourSpace),v.val⟫*f (k-p) +
      y*⟪(k:OSFourSpace)+a+((k:OSFourSpace)+a)-(q:OSFourSpace),w.val⟫*f (k-q) +
      z^2*f (k-p-p)+y^2*f (k-q-q)+2*z*y*⟪v.val,w.val⟫*f (k-p-q) := by
  have unit_sum (v : UnitVector OSFourSpace) : ∑ i,v.val i^2=1 := by
    calc _ = ‖v.val‖^2 := by simp [EuclideanSpace.norm_sq_eq,Real.norm_eq_abs]
         _ = 1 := by rw [v.property,one_pow]
  rw [show z^2*f (k-p-p)=z^2*((∑ i,v.val i^2)*f (k-p-p)) by rw [unit_sum v,one_mul],
      show y^2*f (k-q-q)=y^2*((∑ i,w.val i^2)*f (k-q-q)) by rw [unit_sum w,one_mul]]
  simp only [covariantSquare,EuclideanSpace.norm_sq_eq,Real.norm_eq_abs,sq_abs,PiLp.inner_apply,RCLike.inner_apply,
    conj_trivial,Finset.mul_sum,Finset.sum_mul,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  simp only [derivativeMode,PiLp.sub_apply,PiLp.add_apply,Submodule.coe_sub,show k-q-p=k-p-q by abel]
  ring

/-- none is the normal vector component, which has zero external
tangential momentum and zero external polarization. -/
def component (x : OSFourSpace) : Option (Fin 4) → ℝ
  | none => 0
  | some i => x i

private theorem component_bound (x : OSFourSpace) (i : Option (Fin 4)) : |component x i| ≤ ‖x‖ := by
  cases i with
  | none => simp [component]
  | some j =>
    have h : (x j)^2 ≤ ‖x‖^2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp only [Real.norm_eq_abs,sq_abs]
      exact Finset.single_le_sum (fun i _ => sq_nonneg (x i)) (Finset.mem_univ j)
    change |x j|≤‖x‖
    nlinarith only [h,sq_abs (x j),norm_nonneg x,abs_nonneg (x j)]

/-- Vector spin vertex from the Fourier curl. The normal component has
no spin transfer, and the scalar ghost has no spin vertex. -/
def spinEntry (p : OSFourSpace) (v : UnitVector OSFourSpace) (i j : Option (Fin 4)) :=
  2*(component p i*component v.val j-component p j*component v.val i)

private theorem spin_entry_bound (p : OSFourSpace) (v : UnitVector OSFourSpace) (i j : Option (Fin 4)) :
    |spinEntry p v i j|≤4*‖p‖ := by
  have hu (i) : |component v.val i|≤1 := (component_bound ..).trans_eq v.property
  have ht (i j) : |component p i*component v.val j|≤‖p‖ := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hu j)).trans (component_bound ..)
  unfold spinEntry
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith only [abs_sub (component p i*component v.val j) (component p j*component v.val i),ht i j,ht j i]

/-- Ordered linear entry: scalar kinetic variation on the diagonal, with
the curvature-spin variation included only for the vector Hessian. l is
the charged momentum entering the vertex, p the photon momentum. -/
def linearEntry (vector : Bool) (i j : Option (Fin 4)) (l p : OSFourSpace) (v : UnitVector OSFourSpace) :=
  (if i=j then ⟪l+l+p,v.val⟫ else 0) + (if vector then spinEntry p v i j else 0)

def contactEntry (i j : Option (Fin 4)) (v w : UnitVector OSFourSpace) :=
  if i=j then 2*⟪v.val,w.val⟫ else 0

theorem contact_entry_bound (i j : Option (Fin 4)) (v w : UnitVector OSFourSpace) :
    |contactEntry i j v w|≤2 := by
  unfold contactEntry
  split
  · rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    have h := abs_real_inner_le_norm v.val w.val
    rw [v.property,w.property,one_mul] at h; linarith
  · norm_num

theorem linear_entry_bound (vector : Bool) (i j : Option (Fin 4)) (k a c p : OSFourSpace)
    (v : UnitVector OSFourSpace) {P : ℝ} (hc : ‖c‖≤P) (hp : ‖p‖≤P) :
    |linearEntry vector i j (k+a+c) p v| ≤ (7+2*‖a‖)*(1+P+‖k‖) := by
  let l := k+a+c
  have h : |⟪l+l+p,v.val⟫|≤2*‖l‖+‖p‖ := by
    have H := abs_real_inner_le_norm (l+l+p) v.val
    rw [v.property,mul_one] at H
    exact H.trans ((norm_add_le ..).trans (by linarith only [norm_add_le l l]))
  have hd : |(if i=j then ⟪l+l+p,v.val⟫ else 0)|≤2*‖l‖+‖p‖ := by split <;> first | exact h | simp only [abs_zero]; positivity
  have hs : |(if vector then spinEntry p v i j else 0)|≤4*‖p‖ := by split <;> first | exact spin_entry_bound .. | simp only [abs_zero]; positivity
  have hl : ‖l‖≤‖k‖+‖a‖+P := (norm_add_le ..).trans (add_le_add (norm_add_le k a) hc)
  unfold linearEntry
  apply (abs_add_le ..).trans
  nlinarith only [hd,hs,hl,hp,norm_nonneg k,norm_nonneg p,mul_nonneg (norm_nonneg a) (norm_nonneg k),
    mul_nonneg (norm_nonneg a) ((norm_nonneg p).trans hp)]

end UV.MarkedRoot
