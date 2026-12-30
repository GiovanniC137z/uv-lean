import UV.PairDiracMaxwell

/-! A global choice of three real unit polarizations over the unit sphere in a four-dimensional Euclidean sector chart. The three vectors are the products of the unit direction with the imaginary quaternion basis. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology InnerProductSpace RealInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.PairPlane.Diagonal.Screen

set_option maxHeartbeats 1500000

open UV.SectorPlane
local notation "Q" => OSFourSpace

def quad (a b c d : ℝ) : Q := (WithLp.toLp 2 ![a,b,c,d] : Q)

def leg (e:Direction) (i:Fin 3) : Q :=
  match i with
  | 0 => quad (-e.val 1) (e.val 0) (e.val 3) (-e.val 2)
  | 1 => quad (-e.val 2) (-e.val 3) (e.val 0) (e.val 1)
  | 2 => quad (-e.val 3) (e.val 2) (-e.val 1) (e.val 0)

theorem quad_pair (a b c d u v w z:ℝ) : ⟪quad a b c d,quad u v w z⟫ = u*a+v*b+w*c+z*d := by
  simp [quad,PiLp.inner_apply,RCLike.inner_apply,Fin.sum_univ_four]


theorem array_pair (x : Q) (u v w z : ℝ) : ⟪x,quad u v w z⟫ = u*x 0+v*x 1+w*x 2+z*x 3 := by
  simp [quad,PiLp.inner_apply,RCLike.inner_apply,Fin.sum_univ_four]

theorem leg_dot (e : Direction) (j : Fin 3) : ⟪e.val,leg e j⟫ = 0 := by
  fin_cases j <;> simp only [leg,array_pair] <;> ring

theorem leg_orthonormal (e : Direction) : Orthonormal ℝ (leg e) := by
  have a : ⟪e.val,e.val⟫ = 1 := by rw [real_inner_self_eq_norm_sq,e.property,one_pow]
  simp only [PiLp.inner_apply,RCLike.inner_apply,conj_trivial,Fin.sum_univ_four] at a
  apply orthonormal_iff_ite.mpr
  intro i j
  fin_cases i <;> fin_cases j <;> simp [leg,quad_pair] <;> linarith only [a]

def tetrad (e : Direction) : Fin 4 → Q := Fin.cases e.val (leg e)

theorem tetrad_orthogonal (e : Direction) : Orthonormal ℝ (tetrad e) := by
  apply orthonormal_iff_ite.mpr
  intro i j
  refine Fin.cases ?_ (fun i => ?_) i
  · refine Fin.cases ?_ (fun j => ?_) j
    · change ⟪e.val,e.val⟫ = _
      rw [real_inner_self_eq_norm_sq,e.property,one_pow,if_pos rfl]
    unfold tetrad; rw [Fin.cases_zero,Fin.cases_succ,leg_dot,if_neg (Fin.succ_ne_zero j).symm]
  refine Fin.cases ?_ (fun j => ?_) j
  · unfold tetrad; rw [Fin.cases_zero,Fin.cases_succ,real_inner_comm,leg_dot,if_neg (Fin.succ_ne_zero i)]
  unfold tetrad; rw [Fin.cases_succ,Fin.cases_succ,orthonormal_iff_ite.mp (leg_orthonormal e)]
  simp

def basis (e : Direction) : OrthonormalBasis (Fin 4) ℝ Q :=
  OrthonormalBasis.mk (tetrad_orthogonal e)
    ((tetrad_orthogonal e).linearIndependent.span_eq_top_of_card_eq_finrank
      finrank_euclideanSpace.symm).ge

theorem basis_eq (e : Direction) : ⇑(basis e) = tetrad e := OrthonormalBasis.coe_mk ..

theorem axis (e : Direction) : basis e 0 = e.val := by rw [basis_eq]; rfl

theorem leg_at (e : Direction) (j : Fin 3) : basis e j.succ = leg e j := by
  rw [basis_eq,tetrad,Fin.cases_succ]

def transverse (e : Direction) (j : Fin 3) : Direction :=
  ⟨basis e j.succ, (basis e).orthonormal.norm_eq_one _⟩


theorem quad_cont {X : Type} [TopologicalSpace X] {a b c d : X → ℝ}
    (ha : Continuous a) (hb : Continuous b) (hc : Continuous c) (hd : Continuous d) :
    Continuous (fun x => quad (a x) (b x) (c x) (d x)) := by
  have k : Continuous (fun x => ![a x,b x,c x,d x]) := by
    apply continuous_pi
    intro i
    fin_cases i <;> first | exact ha | exact hb | exact hc | exact hd
  exact (PiLp.continuous_toLp 2 _).comp k

theorem leg_cont (i : Fin 3) : Continuous (fun e => leg e i) := by
  have h (j : Fin 4) : Continuous (fun e : Direction => e.val j) :=
    (PiLp.continuous_apply 2 _ j).comp continuous_subtype_val
  fin_cases i <;> simp only [leg] <;> apply quad_cont <;> first | exact h _ | exact (h _).neg

theorem transverse_cont (i : Fin 3) : Continuous (fun e => transverse e i) := by
  apply Continuous.subtype_mk
  simp_rw [leg_at]
  exact leg_cont i

end UV.PairPlane.Diagonal.Screen
