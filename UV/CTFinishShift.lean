import UV.CTFinishRestriction

/-! Arbitrary ambient mode sets. At any fixed electric order a row
only needs finitely many successors for each elementary contact.
The required finite restriction is computed recursively from those
successors and the marked resolvent expansion, not postulated. -/

noncomputable section
open MeasureTheory Matrix Finset
open scoped Matrix.Norms.L2Operator ContDiff

namespace UV.SectorPlane

variable {Q P ι K : Type*} [MeasurableSpace Q] [NormedAddCommGroup P] [NormedSpace ℝ P]
  [Fintype ι] [DecidableEq ι] [DecidableEq K]
local notation "Mat" => Matrix ι ι ℂ

/-- An infinite Fourier mode family. Labels may be transfer histories.
Physical shifts may vary with the photon and interpolation parameters.
Support is required only for a fixed differentiated contact at a fixed
incoming mode. No operator determinant over the ambient set is assumed. -/
structure CTShift (H : RootedHopping ι) (m : ℝ) (r : Q → ℝ)
    (P K : Type*) [NormedAddCommGroup P] [NormedSpace ℝ P] [DecidableEq K] where
  shift : K → Q → RootMomentum
  measurable : ∀ i, Measurable (shift i)
  D : K → K → Q → RootMomentum → P → Mat
  T : K → K → Q → RootMomentum → P → Mat
  smoothD : ∀ i j s x, ContDiff ℝ ∞ (D i j s x)
  smoothT : ∀ i j s x, ContDiff ℝ ∞ (T i j s x)
  free : ∀ i j s x, D i j s x 0 = if i=j then
    ((H.data (x+shift i s).2).scale (r s)).symbol m (x+shift i s).1 else 0
  steps : P → List P → K → Finset K
  support : ∀ v vs i j, j ∉ steps v vs i → ∀ s x, ctJet (v::vs) (D i j s x) 0 = 0
  contact : ∀ v vs i j, CTCombination (ctVertex H) (fun s x => ctJet (v::vs) (D i j s x) 0)
  hopping : ∀ vs i j, CTCombination (ctRoot H) (fun s x => ctJet vs (T i j s x) 0)

variable {H : RootedHopping ι} {m : ℝ} {r : Q → ℝ}

namespace CTShift

variable (U : CTShift H m r P K)

def green (i : K) : CTField Q Mat :=
  fun s x => H.inverse m (r s) (x+U.shift i s)

def restrictD (S : Finset K) (s : Q) (x : RootMomentum) :=
  ctMerge (fun i j : ↥S => U.D i j s x)

def restrictT (S : Finset K) (s : Q) (x : RootMomentum) :=
  ctMerge (fun i j : ↥S => U.T i j s x)

theorem inverse (hm : 0 < m) (S : Finset K) (s : Q) (x : RootMomentum) :
    IsUnit (U.restrictD S s x 0) ∧
      (U.restrictD S s x 0)⁻¹ = Matrix.blockDiagonal (fun i : ↥S => U.green i s x) := by
  let d := fun i : ↥S => U.shift i
  have he : U.restrictD S s x 0 = ctDiagonal H m r d s x := by
    ext ⟨a,i⟩ ⟨b,j⟩
    change U.D i j s x 0 a b = _
    rw [U.free,ctDiagonal,Matrix.blockDiagonal_apply']
    by_cases hij : i=j
    · subst j; simp [d]
    · simp [hij,show (i:K) ≠ (j:K) from fun h => hij (Subtype.ext h)]
  rw [he]
  refine ⟨(ct_diagonal_inverse H hm r d (fun i => U.measurable i)).1 s x,Matrix.inv_eq_left_inv ?_⟩
  unfold ctDiagonal green RootedHopping.inverse d
  rw [← Matrix.blockDiagonal_mul]
  simp only [(GradedHopping.resolvent_inverse _ hm _).2]
  exact Matrix.blockDiagonal_one

def needed : CTVariation P → K → Finset K
  | .root _, i => {i}
  | .insert v vs a, i => insert i (U.steps v vs i ∪ (U.steps v vs i).biUnion (needed a))
  | .add a b, i => needed a i ∪ needed b i
  | .neg a, i => needed a i

/-- Expand the free resolvent on the row of the current mode. The
sum ranges only over the elementary outgoing transfers at this step. -/
def route (s : Q) (x : RootMomentum) : CTVariation P → K → K → Mat
  | .root vs, i, j => U.green i s x * ctJet vs (U.T i j s x) 0
  | .insert v vs a, i, j =>
    ∑ k ∈ U.steps v vs i, U.green i s x * ctJet (v::vs) (U.D i k s x) 0 * route s x a k j
  | .add a b, i, j => route s x a i j + route s x b i j
  | .neg a, i, j => -route s x a i j

theorem route_words (w : CTVariation P) (i j : K) :
    CTCombination (CTChain.value H m r) (fun s x => U.route s x w i j) := by
  have hg (l : K) : CTCombination (ctCarrier H m r) (U.green l) :=
    CTCombination.atom (F := ctCarrier H m r) ⟨[],U.shift l,U.measurable l⟩
  induction w generalizing i with
  | root vs => exact ct_root_product (hg i) (U.hopping vs i j)
  | add a b ha hb => exact (ha i).add (hb i)
  | neg a ha => exact (ha i).neg
  | insert v vs a ha =>
    simp only [route]
    exact CTCombination.sum (U.steps v vs i)
      (f := fun k s x => U.green i s x * ctJet (v::vs) (U.D i k s x) 0 * U.route s x a k j)
      (fun k => ct_prepend (ct_slot_product (hg i) (U.contact v vs i k)) (ha k))

/-- Once the finite restriction contains the reachable modes, taking a
block of the genuine restricted variation gives the same matrix as the
unrestricted routing formula. -/
theorem stabilize (hm : 0 < m) (S : Finset K) (s : Q) (x : RootMomentum)
    (w : CTVariation P) (i j : ↥S) (hs : U.needed w i ⊆ S) :
    ctBlock (w.eval (U.restrictD S s x) (U.restrictT S s x) 0) i j =
      U.route s x w i j := by
  have hd := (U.inverse hm S s x).2
  induction w generalizing i with
  | root vs =>
    rw [CTVariation.eval,hd,ct_block_left,restrictT,
      ct_merge_block (M := fun a b : ↥S => U.T a b s x) (fun a b => U.smoothT a b s x),route]
  | neg a ha => exact congrArg Neg.neg (ha i hs)
  | add a b ha hb =>
    rw [needed,Finset.union_subset_iff] at hs
    exact congrArg₂ (· + ·) (ha i hs.1) (hb i hs.2)
  | insert v vs a ha =>
    rw [needed,Finset.insert_subset_iff,Finset.union_subset_iff] at hs
    rw [CTVariation.eval,ct_block_mul,route]
    let F := fun k => U.green i s x * ctJet (v::vs) (U.D i k s x) 0 * U.route s x a k j
    have hz (k : K) (hk : k ∉ U.steps v vs i) : ctJet (v::vs) (U.D i k s x) 0 = 0 :=
      U.support v vs i k hk s x
    have he : ∑ k ∈ U.steps v vs i, F k = ∑ k ∈ S, F k :=
      Finset.sum_subset hs.2.1 fun k _ hk => by simp only [F,hz k hk,mul_zero,zero_mul]
    rw [he,Finset.sum_subtype S (p := fun k => k ∈ S) (fun _ => Iff.rfl)]
    apply Finset.sum_congr rfl
    intro k _
    rw [hd,ct_block_left]
    have hb : ctBlock (ctJet (v::vs) (U.restrictD S s x) 0) i k =
        ctJet (v::vs) (U.D i k s x) 0 :=
      ct_merge_block (M := fun a b : ↥S => U.D a b s x) (fun a b => U.smoothD a b s x) _ _ i k
    rw [hb]
    by_cases hk : (k:K) ∈ U.steps v vs i
    · have hs' : U.needed a k ⊆ S := fun _ h => hs.2.2 (Finset.mem_biUnion.mpr ⟨k,hk,h⟩)
      rw [ha k hs']
    · simp only [F,hz k hk,mul_zero,zero_mul]

end CTShift

end UV.SectorPlane
