import UV.ZeroBoxBend
import UV.ZeroBoxChainRule

/-! Mixed translations of marked momenta stay in the same closed-word family. This includes repeated directions and contacts on the root. -/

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
variable {I : Type*} {τ : I → ℝ → Q → Q} (H : RootedHopping ι)
  {m : ℝ} (hm : 0<m) {r : Q → ℝ} (hr : ∀ i t s,r (τ i t s)=r s)

def SlotAffine (τ : I → ℝ → Q → Q) (j : RootWordSlot Q) :=
  CarrierAffine τ j.carrier ∧ ∀ w,j.mark=some w → HopAffine τ w

def LoopAffine (τ : I → ℝ → Q → Q) : RootedClosedWord Q → Prop
  | .one w j => HopAffine τ w ∧ CarrierAffine τ j
  | .many w j k l => HopAffine τ w ∧ SlotAffine τ j ∧ SlotAffine τ k ∧
      ∀ u∈l,SlotAffine τ u

variable {A B C : Type*} {n : ℕ}

omit [DecidableEq ι] in
theorem variable_tensor {M : A → CTField Q Mat} {N : B → CTField Q Mat}
    {f g : CTField Q Mat} (hf : Varies τ M n f) (hg : Varies τ N n g) :
    Varies τ (times M N) n (fun s x => f s x * g s x) :=
  variable_product hf hg (fun i j => CTCombination.atom (F:=times M N) (i,j))

theorem variable_trace {M : A → CTField Q Mat} {U : B → CTField Q ℂ} {f : CTField Q Mat}
    (hf : Varies τ M n f) (j : A → B) (he : ∀ a s x,(M a s x).trace = U (j a) s x) :
    Varies τ U n (fun s x => (f s x).trace) := by
  induction n generalizing f with
  | zero => exact trace_map j he hf.base
  | succ n ih =>
    refine ⟨trace_map j he hf.base,fun i => ?_⟩
    obtain ⟨g,hg,h⟩ := hf.2 i
    let T := (Matrix.traceLinearMap ι ℝ ℂ).toContinuousLinearMap
    exact ⟨_,ih hg,fun s x t => T.hasFDerivAt.comp_hasDerivAt t (h s x t)⟩

theorem no_vertex (τ : I → ℝ → Q → Q) (n : ℕ) :
    Varies τ (ctVertex H) n (ctVertex H none) := by
  cases n with
  | zero => exact CTCombination.atom none
  | succ n => exact ⟨.atom none,fun _ =>
      ⟨_,Varies.zero _ _ _,fun _ _ t => hasDerivAt_const t _⟩⟩

include hm hr

theorem slot_varies (n : ℕ) {j : RootWordSlot Q} (h : SlotAffine τ j) :
    Varies τ (ctSlot H m r) n (ctSlot H m r j) := by
  have hc := carrier_varies H hm hr n h.1
  have hv : Varies τ (ctVertex H) n (ctVertex H j.mark) := by
    cases he : j.mark with
    | none => exact no_vertex H _ _
    | some w => exact variable_map (root_varies H n (h.2 w he)) some (fun _ => rfl)
  have hh := variable_product hc hv (L:=ctSlot H m r)
    (fun i k => ct_slot_product (.atom i) (.atom k))
  cases j with
  | mk w u => cases u <;> exact hh

theorem tail_varies (n : ℕ) {l : List (RootWordSlot Q)} (h : ∀ j∈l,SlotAffine τ j) :
    Varies τ (suffix H r (m:=m)) n (suffix H r l (m:=m)) := by
  induction l with
  | nil =>
    cases n with
    | zero => exact CTCombination.atom []
    | succ n => exact ⟨.atom [],fun _ =>
        ⟨_,Varies.zero _ _ _,fun _ _ t => hasDerivAt_const t _⟩⟩
  | cons j l ih =>
    have h₁ := slot_varies H hm hr n (h j (List.mem_cons_self ..))
    have h₂ := ih (fun k hk => h k (List.mem_cons_of_mem _ hk))
    exact variable_product h₁ h₂ (L:=suffix H r (m:=m))
      (fun i k => CTCombination.atom (F:=suffix H r (m:=m)) (i::k))

theorem loop_varies (n : ℕ) {W : RootedClosedWord Q} (h : LoopAffine τ W) :
    Varies τ (ctLoop H m r) n (ctLoop H m r W) := by
  cases W with
  | one w j =>
    have h' := variable_tensor (carrier_varies H hm hr n h.2) (root_varies H n h.1)
    exact variable_trace h' (U:=ctLoop H m r) (fun p => .one p.2 p.1) (fun _ _ _ => rfl)
  | many w j k js =>
    have h' := variable_tensor (variable_tensor (variable_tensor
      (slot_varies H hm hr n h.2.1) (slot_varies H hm hr n h.2.2.1))
      (tail_varies H hm hr n h.2.2.2)) (root_varies H n h.1)
    exact variable_trace h' (U:=ctLoop H m r)
      (fun p => .many p.2 p.1.1.1 p.1.1.2 p.1.2) (fun _ _ _ => rfl)

end UV.BoxLimit