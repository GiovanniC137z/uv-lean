import UV.PairDiracGrid
import UV.PairDiracCoefficients

/-! The required Fourier sector contains the subset sums, with
no assumption of generic transfers. This finite sector always
exists, including when several routes coincide. -/

noncomputable section
open MeasureTheory Filter Set Complex
open scoped Topology ComplexConjugate
namespace UV.PairPlane.Diagonal

set_option maxHeartbeats 1500000

open Classical
variable {K ι : Type} [DecidableEq ι] {p : K → Momentum} {q : ι → Momentum}
    {S : Finset ι} {i : K}

def Contains (p : K → Momentum) (q : ι → Momentum) (i : K) (S : Finset ι) :=
  ∀ T⊆S, ∃ j,p j=p i+∑ a∈T,q a

omit [DecidableEq ι] in
theorem sector_exists (k : Momentum) (q : ι → Momentum) (S : Finset ι) :
    ∃ P : Finset Momentum,∃ i : P,i.val=k ∧ Contains (fun j : P => j.val) q i S := by
  let P := S.powerset.image (fun T => k+∑ a∈T,q a)
  have h (T : Finset ι) (ht : T⊆S) : k+(∑ a∈T,q a)∈P :=
    Finset.mem_image.mpr ⟨T,Finset.mem_powerset.mpr ht,rfl⟩
  have hk : k∈P := by simpa using h ∅ (Finset.empty_subset S)
  exact ⟨P,⟨k,hk⟩,rfl,fun T ht => ⟨⟨_,h T ht⟩,rfl⟩⟩

omit [DecidableEq ι] in
theorem next_site (h : Contains p q i S) {a : ι} (ha : a∈S) :
    ∃ l,p l=p i+q a := by
  simpa using h {a} (Finset.singleton_subset_iff.mpr ha)

theorem rest_sites (h : Contains p q i S) {a : ι} (ha : a∈S) {l : K}
    (he : p l=p i+q a) : Contains p q l (S.erase a) := by
  intro T ht
  have hn : a∉T := fun h' => Finset.notMem_erase a S (ht h')
  obtain ⟨j,hj⟩ := h (insert a T) (Finset.insert_subset ha
    (ht.trans (Finset.erase_subset _ _)))
  rw [Finset.sum_insert hn,← add_assoc,←he] at hj
  exact ⟨j,hj⟩

variable [Fintype K]
open scoped Matrix.Norms.L2Operator

def project (i j : K) : Grid K →L[ℂ] Spin :=
  LinearMap.toContinuousLinearMap {
    toFun := fun A => slot A i j
    map_add' := by intros;rfl
    map_smul' := by intros;rfl }

theorem project_eq (A : Grid K) (i j : K) : project i j A=slot A i j := rfl

end UV.PairPlane.Diagonal
