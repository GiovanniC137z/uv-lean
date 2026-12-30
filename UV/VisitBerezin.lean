import UV.VisitSource
import UV.ContinueOrderedTorusBerezin

/-! The normalized finite mark is literally a derivative of an ordered
exterior-algebra integral, with the same normalization at every cutoff. -/
noncomputable section
namespace UV.VisitCycle
open Filter UV.ThermalPair.Duhamel
open scoped ComplexInnerProductSpace Topology
variable {V : Type*} {H : V → Type*} [∀ i, NormedAddCommGroup (H i)]
  [∀ i, InnerProductSpace ℂ (H i)] [∀ i, CompleteSpace (H i)]
  {X : Type*} {l : Filter X} {o : X} {r : ℝ} {w : Budget V}

open UV.SectorPlane
variable [Fintype V] [DecidableEq V] (S : ∀ i, SectionSpace (H i))
variable (A : Table H) (u : ∀ i,H i) (f : ∀ i,H i →L[ℂ] ℂ)

/-- Top-degree integration using the repository's paired Berezin orientation. -/
def gaussian (z : ℂ) : ℂ :=
  let e := (Fintype.equivFin (Coords S)).symm
  let M := system S (cut S A) Finset.univ + startCol S u * (z • endRow S f)
  orderedBerezinIntegral _ (orderedBerezinGaussian (M.submatrix e e))

omit [∀ i, CompleteSpace (H i)] in
theorem gaussian_eq (z : ℂ) : gaussian S A u f z = marked S A u f z := by
  unfold gaussian marked
  rw [ordered_torus_berezin_gaussian,Matrix.det_submatrix_equiv_self]

omit [∀ i, CompleteSpace (H i)] in
theorem gaussian_zero : gaussian S A u f 0 = bare A S := by
  rw [gaussian_eq,marked,zero_smul,Matrix.mul_zero,add_zero]
  rfl

variable {A}

/-- At every cutoff the source derivative and the unmarked normalization
come from the very same finite Grassmann integral. -/
theorem Ready.derivative (a : Ready w A r) (nn : 0 ≤ r) :
    gaussian S A u f 0 ≠ 0 ∧
    (∀ z, gaussian S A u f z = bare A S * (1 + z * twoPoint S A u f)) ∧
    HasDerivAt (fun z => gaussian S A u f z / gaussian S A u f 0) (twoPoint S A u f) 0 := by
  choose J b _ using fun k => exists_hilbertBasis ℂ (H k)
  have hs : FullOrder (Finset.univ.toList : List V) :=
    ⟨Finset.nodup_toList _,Finset.toList_toFinset _⟩
  obtain ⟨nz,aff,_⟩ := a.normalized u f nn S b _ hs
  have line (z : ℂ) : gaussian S A u f z = bare A S * (1 + z * twoPoint S A u f) :=
    (gaussian_eq S A u f z).trans (aff z)
  refine ⟨by rw [gaussian_zero]; exact nz,line,?_⟩
  have iden : (fun z => gaussian S A u f z / gaussian S A u f 0) =
      (fun z => 1 + z * twoPoint S A u f) := by
    funext z
    rw [gaussian_zero,line,mul_div_cancel_left₀ _ nz]
  rw [iden]
  simpa using ((hasDerivAt_id (0:ℂ)).mul_const (twoPoint S A u f)).const_add 1

end UV.VisitCycle
