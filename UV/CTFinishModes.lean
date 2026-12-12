import UV.CTFinishChains

/-! From a determinant in a finite family of Fourier modes to charged
loop words. Distinct modes may have distinct translations. All products
are expanded over the intermediate modes before taking the slot trace. -/

noncomputable section
open MeasureTheory Matrix Finset
open scoped Matrix.Norms.L2Operator ContDiff

namespace UV.SectorPlane

variable {Q P ι κ : Type*} [MeasurableSpace Q] [NormedAddCommGroup P] [NormedSpace ℝ P]
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
local notation "Mat" => Matrix ι ι ℂ
local notation "Big" => Matrix (ι × κ) (ι × κ) ℂ

def ctBlock (M : Big) (i j : κ) : Mat :=
  M.submatrix (fun a => (a,i)) (fun b => (b,j))

omit [DecidableEq ι] [DecidableEq κ] in
theorem ct_block_mul (M N : Big) (i j : κ) :
    ctBlock (M*N) i j = ∑ l, ctBlock M i l * ctBlock N l j := by
  ext a b
  simp only [ctBlock,Matrix.submatrix_apply,Matrix.mul_apply, Fintype.sum_prod_type,Matrix.sum_apply]
  rw [Finset.sum_comm]

omit [DecidableEq ι] [DecidableEq κ] in
theorem ct_block_trace (M : Big) : M.trace = ∑ l, (ctBlock M l l).trace := by
  simp only [Matrix.trace,Matrix.diag_apply, Fintype.sum_prod_type,ctBlock,Matrix.submatrix_apply]
  rw [Finset.sum_comm]

def CTBlocks {A : Type*} (F : A → CTField Q Mat) (M : CTField Q Big) : Prop :=
  ∀ i j, CTCombination F (fun s x => ctBlock (M s x) i j)

omit [DecidableEq ι] [DecidableEq κ] in
theorem CTBlocks.mul {A B C : Type*} {F : A → CTField Q Mat} {G : B → CTField Q Mat}
    {L : C → CTField Q Mat} {M N : CTField Q Big} (hM : CTBlocks F M) (hN : CTBlocks G N)
    (h : ∀ {f g}, CTCombination F f → CTCombination G g →
      CTCombination L (fun s x => f s x * g s x)) :
    CTBlocks L (fun s x => M s x * N s x) := by
  intro i j
  simp only [ct_block_mul]
  exact CTCombination.sum univ (f := fun l s x => ctBlock (M s x) i l * ctBlock (N s x) l j)
    (fun l => h (hM i l) (hN l j))

/-- The free diagonal inverse is derived from the translated graded
symbols, with no smallness assumption on the hopping. -/
def ctDiagonal (H : RootedHopping ι) (m : ℝ) (r : Q → ℝ) (d : κ → Q → RootMomentum) :
    CTField Q Big :=
  fun s x => Matrix.blockDiagonal fun j =>
    ((H.data (x + d j s).2).scale (r s)).symbol m (x + d j s).1

theorem ct_diagonal_inverse (H : RootedHopping ι) {m : ℝ} (hm : 0 < m) (r : Q → ℝ)
    (d : κ → Q → RootMomentum) (hd : ∀ i, Measurable (d i)) :
    (∀ s x, IsUnit (ctDiagonal H m r d s x)) ∧
      CTBlocks (ctCarrier H m r) (fun s x => (ctDiagonal H m r d s x)⁻¹) := by
  let R := fun s x => Matrix.blockDiagonal fun j => H.inverse m (r s) (x + d j s)
  have hr (s x) : ctDiagonal H m r d s x * R s x = 1 := by
    unfold ctDiagonal R RootedHopping.inverse
    rw [← Matrix.blockDiagonal_mul]
    simp only [(GradedHopping.resolvent_inverse _ hm _).1]
    exact Matrix.blockDiagonal_one
  have hl (s x) : R s x * ctDiagonal H m r d s x = 1 := by
    unfold ctDiagonal R RootedHopping.inverse
    rw [← Matrix.blockDiagonal_mul]
    simp only [(GradedHopping.resolvent_inverse _ hm _).2]
    exact Matrix.blockDiagonal_one
  refine ⟨fun s x => ⟨⟨_,_,hr s x,hl s x⟩,rfl⟩,?_⟩
  intro i j
  simp only [fun s x => Matrix.inv_eq_left_inv (hl s x)]
  by_cases hij : i = j
  · subst j
    convert CTCombination.atom (F := ctCarrier H m r) ⟨[],d i,hd i⟩ using 1
    funext s x
    ext a b
    simp [ctBlock,R,ctCarrier,RootCarrierRoute.value,rootedDirectional]
  · convert CTCombination.zero (F := ctCarrier H m r) using 1
    funext s x
    ext a b
    simp [ctBlock,R,Matrix.blockDiagonal_apply',hij]

/-- Hypotheses on the linear operator and hopping alone, before
forming or differentiating a determinant. The zero-field resolvent
also allows the ordered carrier jets used in the radial gauge. -/
structure CTModeSource (H : RootedHopping ι) (m : ℝ) (r : Q → ℝ)
    (P κ : Type*) [NormedAddCommGroup P] [NormedSpace ℝ P] [Fintype κ] [DecidableEq κ] where
  D : Q → RootMomentum → P → Matrix (ι × κ) (ι × κ) ℂ
  T : Q → RootMomentum → P → Matrix (ι × κ) (ι × κ) ℂ
  smoothD : ∀ s x, ContDiff ℝ ∞ (D s x)
  smoothT : ∀ s x, ContDiff ℝ ∞ (T s x)
  unit : ∀ s x, IsUnit (D s x 0)
  carrier : CTBlocks (ctCarrier H m r) (fun s x => (D s x 0)⁻¹)
  contact : ∀ v vs, CTBlocks (ctVertex H) (fun s x => ctJet (v::vs) (D s x) 0)
  hopping : ∀ vs, CTBlocks (ctRoot H) (fun s x => ctJet vs (T s x) 0)

variable {H : RootedHopping ι} {m : ℝ} {r : Q → ℝ}

theorem CTModeSource.variation (U : CTModeSource H m r P κ) (w : CTVariation P) :
    CTBlocks (CTChain.value H m r) (fun s x => w.eval (U.D s x) (U.T s x) 0) := by
  induction w with
  | root vs => exact U.carrier.mul (U.hopping vs) ct_root_product
  | insert v vs _ ih => exact (U.carrier.mul (U.contact v vs) ct_slot_product).mul ih ct_prepend
  | add _ _ ha hb => exact fun i j => (ha i j).add (hb i j)
  | neg _ ha => exact fun i j => (ha i j).neg

def CTModeSource.density (U : CTModeSource H m r P κ) (us : List P) : CTField Q ℂ :=
  fun s x => ctJet us (ctJacobi (U.D s x) (U.T s x)) 0

theorem CTModeSource.expansion (U : CTModeSource H m r P κ) (us : List P) :
    CTCombination (ctLoop H m r) (U.density us) := by
  let w := CTVariation.mixed us
  let F := fun j s x => (ctBlock (w.eval (U.D s x) (U.T s x) 0) j j).trace
  have h : U.density us = fun s x => ∑ j, F j s x := by
    funext s x
    rw [density,ctJacobi_mixed (U.smoothD s x) (U.smoothT s x) us (U.unit s x),ct_block_trace]
  rw [h]
  exact CTCombination.sum univ (f := F) (fun j => ct_chain_trace (U.variation w j j))

end UV.SectorPlane
