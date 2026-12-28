import UV.PairDiracLogDet

/-! All mixed variations of the integrated determinant source.
First vary Hermitian backgrounds on the real axis. Complex plane
waves then follow from the two Hermitian components at each label. -/

noncomputable section
open MeasureTheory Filter Set Complex
open scoped Topology ComplexConjugate
namespace UV.PairPlane.Diagonal

set_option maxHeartbeats 1500000

open Matrix
open scoped Matrix.Norms.L2Operator
variable {ι J : Type} [Fintype J] [DecidableEq J] [DecidableEq ι]
    {L m : ℝ} (d : ℕ) (hL : 0<L) (hm : 0<m)
    {B : Mat J} (h : IsHermitian B) (V : ι → Mat J)

theorem evolved_local (L m : ℝ) {U : ι → Mat J} {S : Finset ι} (he : ∀ i∈S,V i=U i) :
    evolved d V S L m B=evolved d U S L m B := by
  funext t
  rw [evolved_eq,evolved_eq,source_local .closed V he]

variable [Nonempty J]
include h
theorem evolved_polar (L m : ℝ) {S : Finset ι} {i : ι} (hi : i∈S) (t : ℝ) :
    evolved d V S L m B t=evolved d (Function.update V i (cosPart (V i))) S L m B t+
      Complex.I • evolved d (Function.update V i (sinPart (V i))) S L m B t := by
  simp only [evolved_eq]
  rw [polarization .closed (hermitian_scale h _) (V:=V) hi,smul_add,smul_comm _ Complex.I]

include hL hm
theorem evolved_variation {S : Finset ι} {i : ι} (hi : i∉S)
    {A : Mat J} (hA : IsHermitian A) :
    HasDerivAt (fun r : ℝ => ∫ t,evolved d V S L m (B+r • A) t ∂dt)
      (∫ t,evolved d (Function.update V i A) (insert i S) L m B t ∂dt) 0 := by
  have e (j) (hj : j∈S) : Function.update V i A j=V j :=
    Function.update_of_ne (by rintro rfl;contradiction) _ _
  have hh := duration_step d hL hm (Function.update V i A) S h hi
    (by rw [Function.update_self];exact hA)
  simp only [Function.update_self,evolved_local d _ _ _ e] at hh
  exact hh

theorem mixed_action (l : List ι) (hl : l.Nodup) :
    mixed V (closedAction d V L m) l B=(∫ t,evolved d V l.toFinset L m B t ∂dt) := by
  induction l generalizing B with
  | nil => rfl
  | cons i l ih =>
    obtain ⟨hi,hl⟩ := List.nodup_cons.mp hl
    have hn : i∉l.toFinset := by simpa using hi
    have hd {A : Mat J} (ha : IsHermitian A) :
        deriv (fun r : ℝ => mixed V (closedAction d V L m) l (B+r • A)) 0 =
          (∫ t,evolved d (Function.update V i A) (insert i l.toFinset) L m B t ∂dt) := by
      have heq (r : ℝ) := ih (real_vary h ha r) hl
      simp_rw [heq]
      exact (evolved_variation d hL hm h V hn ha).deriv
    rw [mixed,List.toFinset_cons,hd (cos_hermitian _),hd (sin_hermitian _)]
    have hp := evolved_polar d h V L m (Finset.mem_insert_self i l.toFinset)
    simp_rw [hp]
    have hi : Integrable (fun t => Complex.I • evolved d (Function.update V i (sinPart (V i)))
        (insert i l.toFinset) L m B t) dt :=
      (evolved_int d hL hm (Function.update V i (sinPart (V i))) (insert i l.toFinset) h).smul Complex.I
    rw [integral_add (evolved_int d hL hm _ _ h) hi,integral_smul]

end UV.PairPlane.Diagonal
