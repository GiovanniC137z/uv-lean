import UV.ZeroBoxDerivedAssembly
import UV.ZeroBoxExpression

/-! Convert the completely evaluated blocks to the affine closed-word
calculus. The carrier shifts, the chord fractions and the location
of the final marked hopping are all constructed from the word. -/

noncomputable section
open MeasureTheory Filter Set UV.SectorPlane
open scoped Topology
namespace UV.BoxLimit.Source

set_option maxHeartbeats 1200000

open scoped Matrix.Norms.L2Operator
local notation "V" => OSFourSpace
variable {L ι : Type} [Fintype ι] [DecidableEq ι]
local notation "Mat" => Matrix ι ι ℂ

variable [Fintype L] [DecidableEq L] (u : Kind L)
  (H : RootedHopping ι) (m r : ℝ)

def wire (a b : Multiset L) : RootWilsonRoute (Args L) :=
  (linkPath b a).hop (dirs u a.toList)

open Classical in
def slot (a b : Multiset L) : RootWordSlot (Args L) :=
  ⟨(carrierPath (a+b)).carrier,if spatial u a then some (wire u a b) else none⟩

theorem wire_value (a b : Multiset L) (s : Aux L) (q : L → V) (x : Spatial) :
    (wire u a b).value H.symbol (s,q) x =
      (frozen u a (position s q a b)).value H.symbol () x := by
  rw [wire,frozen_hop,link_vec,frozen_value,symbol_eq]
  rfl

theorem carrier_value (a b : Multiset L) (s : Aux L) (q : L → V) (x : RootMomentum) :
    (carrierPath (a+b)).carrier.value H m r (s,q) x =
      H.inverse m r (x+drift q a b) := by
  change H.inverse m r (x+orderedPhotonChart ((carrierPath (a+b)).vec (s,q)))=_
  rw [carrier_vec]
  rfl

theorem slot_value (a b : Multiset L) (s : Aux L) (q : L → V) (x : RootMomentum) :
    (slot u a b).value H m r (s,q) x=blockValue H m r (cell u s q a b) x := by
  classical
  by_cases ha : spatial u a
  · simp only [slot,RootWordSlot.value,RootWordSlot.vertex,cell,ha,if_true,blockValue,
      Block.vtx,wire_value,carrier_value]
  simp only [slot,RootWordSlot.value,RootWordSlot.vertex,cell,if_neg ha,blockValue,
    Block.vtx,carrier_value]

theorem slot_ok (a b : Multiset L) : SlotAffine step (slot u a b) := by
  refine ⟨carrier_affine _,?_⟩
  intro w hw
  by_cases ha : spatial u a
  · simp only [slot,if_pos ha,Option.some.injEq] at hw
    subst w
    exact hop_affine _ _
  simp [slot,ha] at hw

def RoutedChain (w : CTChain (Args L)) :=
  HopAffine step w.root ∧ CarrierAffine step w.last ∧ ∀ j∈w.slots,SlotAffine step j

omit [Fintype L] in
theorem close_ok {w : CTChain (Args L)} (h : RoutedChain w) : LoopAffine step w.close := by
  rcases w with ⟨l,c,t⟩
  obtain ⟨ht,hc,hl⟩ := h
  have hu : SlotAffine step (⟨c,none⟩ : RootWordSlot (Args L)) :=
    ⟨hc,by simp⟩
  change ∀ j∈l,SlotAffine step j at hl
  rcases l with _|⟨j,_|⟨k,l⟩⟩
  · exact ⟨ht,hc⟩
  · exact ⟨ht,hl j (by simp),hu,by simp⟩
  refine ⟨ht,hl j (by simp),hl k (by simp),?_⟩
  intro v hv
  rcases List.mem_append.mp hv with h|h
  · exact hl v (by simp [h])
  rw [List.mem_singleton.mp h]
  exact hu

theorem route_closed {l : Word L} {b} (h : Valid l b) {r₀ : ℝ} (hb : bill u r₀ l≠0) :
    ∃ w : CTChain (Args L),RoutedChain w ∧
      ∀ s q x,CTChain.value H m (lapse ∘ Prod.fst) w (s,q) x =
        concatenate H m (lapse s) (layout u s q l) x := by
  induction h with
  | root a =>
    have ha : spatial u a := by
      by_contra hn
      exact hb (by simp [bill,factor,hn])
    refine ⟨⟨[],(carrierPath (a+0)).carrier,wire u a 0⟩,
      ⟨hop_affine _ _,carrier_affine _,by simp⟩,?_⟩
    intro s q x
    simp only [layout,concatenate,List.sum_nil,List.map_cons,List.map_nil,List.prod_cons,
      List.prod_nil,mul_one,CTChain.value,rootWordTail,Function.comp_apply,one_mul,
      carrier_value,wire_value,blockValue,cell,if_pos ha,Block.vtx]
  | @insert a l b _ hl ih =>
    rw [bill] at hb
    obtain ⟨w,⟨hr,hw,hj⟩,he⟩ := ih (right_ne_zero_of_mul hb)
    refine ⟨⟨slot u a b::w.slots,w.last,w.root⟩,⟨hr,hw,?_⟩,?_⟩
    · intro j h
      rcases List.mem_cons.mp h with rfl|h
      · exact slot_ok _ _ _
      exact hj _ h
    intro s q x
    have he' := he s q x
    simp only [CTChain.value,rootWordTail,Function.comp_apply] at he'
    simp only [CTChain.value,rootWordTail,Function.comp_apply,List.map_cons,List.prod_cons,
      mul_assoc,he',slot_value]
    rw [layout,hl.mass]
    rfl

end UV.BoxLimit.Source
