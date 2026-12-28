import UV.PairDiracPolarize
import UV.PairDiracExponential

/-! Iterate genuine real derivatives on Hermitian sections and
complexify independently in each labelled direction. This fixes
the meaning of arbitrary plane-wave source variations. -/

noncomputable section
open MeasureTheory Filter Set Complex
open scoped Topology ComplexConjugate
namespace UV.PairPlane.Diagonal

set_option maxHeartbeats 1500000

open Matrix
open scoped Matrix.Norms.L2Operator
variable {J ι : Type} [Fintype J] [DecidableEq J] [DecidableEq ι] {B : Mat J}
    (D : Rule) (V : ι → Mat J)

def mixed (G : Mat J → Mat J) : List ι → Mat J → Mat J
  | [],B => G B
  | i::l,B =>
    deriv (fun r : ℝ => mixed G l (B+r • cosPart (V i))) 0+
      Complex.I • deriv (fun r : ℝ => mixed G l (B+r • sinPart (V i))) 0

theorem source_local {U : ι → Mat J} {S : Finset ι} (he : ∀ i∈S,V i=U i) :
    coefficient D B V S=coefficient D B U S := by
  unfold coefficient part
  simp_rw [response_local he]

variable [Nonempty J]

theorem single_label {S : Finset ι} {i : ι} (hi : i∉S) {A : Mat J}
    (h : IsHermitian B) (hA : IsHermitian A) :
    HasDerivAt (fun r : ℝ => coefficient D (B+r • A) V S)
      (coefficient D B (Function.update V i A) (insert i S)) 0 := by
  have e (j) (hj : j∈S) : Function.update V i A j=V j :=
    Function.update_of_ne (by rintro rfl;contradiction) _ _
  have hh := coefficient_step D h (Function.update V i A) S hi
    (by rw [Function.update_self];exact hA)
  simp only [Function.update_self,source_local D _ e] at hh
  exact hh

theorem mixed_identification {G : Mat J → Mat J}
    (he : ∀ B : Mat J,IsHermitian B → G B=coefficient D B V ∅)
    (l : List ι) (hl : l.Nodup) (h : IsHermitian B) :
    mixed V G l B=coefficient D B V l.toFinset := by
  induction l generalizing B with
  | nil => exact he B h
  | cons i l ih =>
    obtain ⟨hi,hl⟩ := List.nodup_cons.mp hl
    have hn : i∉l.toFinset := by simpa using hi
    have hd {A : Mat J} (ha : IsHermitian A) :
        deriv (fun r : ℝ => mixed V G l (B+r • A)) 0 =
          coefficient D B (Function.update V i A) (insert i l.toFinset) := by
      have heq (r : ℝ) := ih hl (real_vary h ha r)
      simp_rw [heq]
      exact (single_label D V hn h ha).deriv
    rw [mixed,List.toFinset_cons,hd (cos_hermitian _),hd (sin_hermitian _)]
    exact (polarization D h (Finset.mem_insert_self i l.toFinset)).symm

theorem mixed_heat (l : List ι) (hl : l.Nodup) (h : IsHermitian B) :
    mixed V (fun A => NormedSpace.exp ℂ (-(A*A))) l B=
      coefficient .closed B V l.toFinset :=
  mixed_identification .closed V (fun _ h => (heat_zero h V).symm) l hl h

end UV.PairPlane.Diagonal
