import UV.CTFinishChains

/-! A closed word before inserting a distinguished photon, written cyclically with the mandatory root hopping last. All background interpolations and all other external transfers are fixed here. -/

noncomputable section
open MeasureTheory Filter Set UV.SectorPlane
open scoped Topology
namespace UV.BoxLimit

set_option maxHeartbeats 1200000

local notation "V" => OSFourSpace

open scoped Matrix.Norms.L2Operator
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  (H : RootedHopping ι) {m : ℝ} (hm : 0<m) (r : ℝ)
local notation "Mat" => Matrix ι ι ℂ

structure Block where
  shift : RootMomentum
  contact : Option (RootWilsonRoute Unit)

def plain (z : RootMomentum) : RootCarrierRoute Unit :=
  ⟨[],fun _ => z,measurable_const⟩

def Block.slot (b : Block) : RootWordSlot Unit :=
  ⟨plain b.shift,b.contact⟩

def Block.vtx (b : Block) (p : Spatial) : Mat :=
  match b.contact with
  | none => 1
  | some w => w.value H.symbol () p

def blockValue (m r : ℝ) (b : Block) (z : RootMomentum) : Mat :=
  H.inverse m r (z+b.shift) * b.vtx H z.2

def concatenate (m r : ℝ) (l : List Block) (z : RootMomentum) : Mat :=
  (l.map fun b => blockValue H m r b z).prod

structure Cycle where
  blocks : List Block
  last : RootMomentum
  root : RootWilsonRoute Unit

def Cycle.pieces (w : Cycle) :=
  w.blocks ++ [⟨w.last,some w.root⟩]

def Cycle.chain (w : Cycle) : CTChain Unit :=
  ⟨w.blocks.map Block.slot,plain w.last,w.root⟩

theorem block_slot (m : ℝ) (b : Block) (x : RootMomentum) :
    b.slot.value H m r () x = blockValue H m r b x := by
  rcases b with ⟨z,_|w⟩ <;> rfl

theorem cycle_trace (m : ℝ) (w : Cycle) (z : RootMomentum) :
    (concatenate H m r w.pieces z).trace = w.chain.close.value H m r () z := by
  rw [←CTChain.trace H m (fun _ => r) w.chain () z]
  simp only [CTChain.value,Cycle.chain,rootWordTail,List.map_map,Function.comp_def,block_slot,
    concatenate,Cycle.pieces,List.map_append,List.prod_append,List.map_cons,List.map_nil,
    List.prod_cons,List.prod_nil,mul_one]
  rfl

variable [Nonempty ι]

include hm in
theorem cycle_integrable (hr : |r|≤1) (w : Cycle) :
    Integrable (fun z => (concatenate H m r w.pieces z).trace) := by
  obtain ⟨_,_,h⟩ := w.chain.close.uniform H hm
  simp only [cycle_trace]
  exact (h _ hr ()).1

end UV.BoxLimit