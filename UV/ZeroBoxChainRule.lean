import UV.ZeroBoxClosure

/-! Closure of the actual ordered tracings under every spatial derivative, including the single-propagator word. Scalar coefficients may vary with the external data. -/

noncomputable section
open MeasureTheory Filter Set UV.SectorPlane
open scoped Topology
namespace UV.BoxLimit

set_option maxHeartbeats 1200000

local notation "V" => OSFourSpace

open scoped SchwartzMap Matrix.Norms.L2Operator
variable {Q ι : Type*} [MeasurableSpace Q] [Fintype ι] [DecidableEq ι]
local notation "Mat" => Matrix ι ι ℂ
attribute [local instance] rootedSlotMeasurable rootedSlotBorel
variable {A B C : Type*} (v : UnitVector Spatial) (H : RootedHopping ι)
  {m : ℝ} (hm : 0<m) (r : Q → ℝ)

def suffix (l : List (RootWordSlot Q)) : CTField Q Mat :=
  fun s x => rootWordTail H m (r s) s x l

include hm

theorem suffix_stable (l : List (RootWordSlot Q)) :
    Stable v (suffix H r (m:=m)) (suffix H r l (m:=m)) := by
  induction l with
  | nil => exact ⟨.atom [],_,.zero,fun _ _ t => hasDerivAt_const t _⟩
  | cons j l ih =>
    exact (slot_stable H hm r j (v:=v)).product ih (L:=suffix H r (m:=m))
      (fun i k => CTCombination.atom (F:=suffix H r (m:=m)) (i::k))

theorem word_derivative (W : RootedClosedWord Q) :
    ∃ g,CTCombination (ctLoop H m r) g ∧ Along v (ctLoop H m r W) g := by
  cases W with
  | one w j =>
    have h := (carrier_stable H hm r j (v:=v)).tensor (root_stable H w)
    exact h.traced (U:=ctLoop H m r) (fun p => .one p.2 p.1) (fun _ _ _ => rfl)
  | many w j k js =>
    have h := (((slot_stable H hm r j (v:=v)).tensor (slot_stable H hm r k)).tensor
      (suffix_stable v H hm r js)).tensor (root_stable H w)
    exact h.traced (U:=ctLoop H m r)
      (fun p => .many p.2 p.1.1.1 p.1.1.2 p.1.2) (fun _ _ _ => rfl)

theorem loop_derivative {F : CTField Q ℂ} (h : CTCombination (ctLoop H m r) F) :
    ∃ g,CTCombination (ctLoop H m r) g ∧ Along v F g := by
  induction h with
  | zero => exact ⟨_,.zero,fun _ _ t => hasDerivAt_const t _⟩
  | atom w => exact word_derivative v H hm r w
  | add _ _ h₁ h₂ =>
    obtain ⟨g,hg,hu⟩ := h₁
    obtain ⟨k,hk,hv⟩ := h₂
    exact ⟨_,hg.add hk,fun s x t => (hu s x t).add (hv s x t)⟩
  | scale u hu K hK _ ih =>
    obtain ⟨g,hg,hh⟩ := ih
    exact ⟨_,hg.scale u hu K hK,fun s x t => (hh s x t).const_smul (u s)⟩

end UV.BoxLimit