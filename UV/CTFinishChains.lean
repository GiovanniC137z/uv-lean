import UV.CTFinishJets

/-! Finite superpositions of continuum rooted words. Scalar coefficients
can depend on all photon and interpolation variables, with a common
bound for each coefficient, but never on the charged circulation. -/

noncomputable section
open MeasureTheory Matrix Finset
open scoped Matrix.Norms.L2Operator

namespace UV.SectorPlane

variable {Q : Type*} [MeasurableSpace Q] {A B C : Type*}
  {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "Mat" => Matrix ι ι ℂ

abbrev CTField (Q E : Type*) := Q → RootMomentum → E

inductive CTCombination {E : Type*} [AddCommGroup E] [Module ℂ E]
    (F : A → CTField Q E) : CTField Q E → Prop where
  | zero : CTCombination F (fun _ _ => 0)
  | atom (a : A) : CTCombination F (F a)
  | add {f g} : CTCombination F f → CTCombination F g → CTCombination F (fun s x => f s x + g s x)
  | scale {f} (u : Q → ℂ) (hu : Measurable u) (K : ℝ) (hK : ∀ s, ‖u s‖ ≤ K) :
      CTCombination F f → CTCombination F (fun s x => u s • f s x)

variable {E : Type*} [AddCommGroup E] [Module ℂ E]

theorem CTCombination.neg {F : A → CTField Q E} {f} (hf : CTCombination F f) :
    CTCombination F (fun s x => -f s x) := by
  simpa only [neg_one_smul] using hf.scale (fun _ => -1) measurable_const 1 (by simp)

theorem CTCombination.sum {F : A → CTField Q E} {J : Type*} (t : Finset J)
    {f : J → CTField Q E} (hf : ∀ j, CTCombination F (f j)) :
    CTCombination F (fun s x => ∑ j ∈ t, f j s x) := by
  classical
  induction t using Finset.induction with
  | empty => simpa only [sum_empty] using (CTCombination.zero (F := F))
  | insert i t hi ih =>
    simp only [sum_insert hi]
    exact (hf i).add ih

omit [DecidableEq ι] in
theorem CTCombination.mul {F : A → CTField Q Mat} {G : B → CTField Q Mat} {L : C → CTField Q Mat}
    {f g} (hf : CTCombination F f) (hg : CTCombination G g)
    (h : ∀ i j, CTCombination L (fun s x => F i s x * G j s x)) :
    CTCombination L (fun s x => f s x * g s x) := by
  induction hf with
  | zero => simpa only [zero_mul] using (CTCombination.zero (F := L))
  | add _ _ ha hb => simp only [add_mul]; exact ha.add hb
  | scale u hu K hK _ ih => simp only [smul_mul_assoc]; exact ih.scale u hu K hK
  | atom i =>
    induction hg with
    | zero => simpa only [mul_zero] using (CTCombination.zero (F := L))
    | add _ _ ha hb => simp only [mul_add]; exact ha.add hb
    | scale u hu K hK _ ih => simp only [mul_smul_comm]; exact ih.scale u hu K hK
    | atom j => exact h i j

/-- A nonempty sequence of carriers ending in an obligatory hopping.
The list records all carrier/vertex pairs before the last carrier. -/
structure CTChain (Q : Type*) [MeasurableSpace Q] where
  slots : List (RootWordSlot Q)
  last : RootCarrierRoute Q
  root : RootWilsonRoute Q

def CTChain.value (H : RootedHopping ι) (m : ℝ) (r : Q → ℝ) (w : CTChain Q) : CTField Q Mat :=
  fun s x => rootWordTail H m (r s) s x w.slots *
    (w.last.value H m (r s) s x * w.root.value H.symbol s x.2)

def CTChain.close (w : CTChain Q) : RootedClosedWord Q :=
  match w.slots with
  | [] => .one w.root w.last
  | [a] => .many w.root a ⟨w.last,none⟩ []
  | a::b::cs => .many w.root a b (cs ++ [⟨w.last,none⟩])

theorem CTChain.trace (H : RootedHopping ι) (m : ℝ) (r : Q → ℝ) (w : CTChain Q) (s : Q) (x : RootMomentum) :
    (w.value H m r s x).trace = w.close.value H m (r s) s x := by
  rcases w with ⟨_|⟨a,_|⟨b,cs⟩⟩,j,v⟩ <;>
    simp [value,close,RootedClosedWord.value,rootWordTail,RootWordSlot.value,RootWordSlot.vertex,mul_assoc]

def ctCarrier (H : RootedHopping ι) (m : ℝ) (r : Q → ℝ) (j : RootCarrierRoute Q) : CTField Q Mat :=
  fun s x => j.value H m (r s) s x

def ctRoot (H : RootedHopping ι) (w : RootWilsonRoute Q) : CTField Q Mat :=
  fun s x => w.value H.symbol s x.2

def ctVertex (H : RootedHopping ι) : Option (RootWilsonRoute Q) → CTField Q Mat
  | none => fun _ _ => 1
  | some w => ctRoot H w

def ctSlot (H : RootedHopping ι) (m : ℝ) (r : Q → ℝ) (j : RootWordSlot Q) : CTField Q Mat :=
  fun s x => j.value H m (r s) s x

theorem ct_root_product {H : RootedHopping ι} {m : ℝ} {r : Q → ℝ} {f g}
    (hf : CTCombination (ctCarrier H m r) f) (hg : CTCombination (ctRoot H) g) :
    CTCombination (CTChain.value H m r) (fun s x => f s x * g s x) := by
  apply hf.mul hg
  intro j v
  convert (CTCombination.atom (F := CTChain.value H m r) ⟨[],j,v⟩) using 1
  funext s x
  simp [CTChain.value,ctCarrier,ctRoot,rootWordTail]

theorem ct_slot_product {H : RootedHopping ι} {m : ℝ} {r : Q → ℝ} {f g}
    (hf : CTCombination (ctCarrier H m r) f) (hg : CTCombination (ctVertex H) g) :
    CTCombination (ctSlot H m r) (fun s x => f s x * g s x) := by
  apply hf.mul hg
  intro j v
  cases v with
  | none => exact CTCombination.atom (F := ctSlot H m r) ⟨j,none⟩
  | some w => exact CTCombination.atom (F := ctSlot H m r) ⟨j,some w⟩

theorem ct_prepend {H : RootedHopping ι} {m : ℝ} {r : Q → ℝ} {f g}
    (hf : CTCombination (ctSlot H m r) f) (hg : CTCombination (CTChain.value H m r) g) :
    CTCombination (CTChain.value H m r) (fun s x => f s x * g s x) := by
  apply hf.mul hg
  intro j w
  convert (CTCombination.atom (F := CTChain.value H m r) ⟨j::w.slots,w.last,w.root⟩) using 1
  funext s x
  simp [CTChain.value,ctSlot,rootWordTail,mul_assoc]

def ctLoop (H : RootedHopping ι) (m : ℝ) (r : Q → ℝ) (w : RootedClosedWord Q) : CTField Q ℂ :=
  fun s x => w.value H m (r s) s x

theorem ct_chain_trace {H : RootedHopping ι} {m : ℝ} {r : Q → ℝ} {f}
    (hf : CTCombination (CTChain.value H m r) f) :
    CTCombination (ctLoop H m r) (fun s x => (f s x).trace) := by
  induction hf with
  | zero => simp only [Matrix.trace_zero]; exact .zero
  | atom w => simp only [CTChain.trace]; exact .atom w.close
  | add _ _ ha hb => simp only [Matrix.trace_add]; exact ha.add hb
  | scale u hu K hK _ ih => simp only [Matrix.trace_smul]; exact ih.scale u hu K hK

end UV.SectorPlane
