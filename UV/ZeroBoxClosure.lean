import UV.ZeroBoxWilsonLine
import UV.CTFinishContacts

/-! At fixed external data the spatial derivative of a matrix product is a sum of products at the same shifted momenta. The ordered matrix factors stay in their original order. -/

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

def Along {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] (f g : CTField Q D) :=
  ∀ s x (t : ℝ), HasDerivAt (fun b : ℝ => f s (x+b • ((0,v.val) : RootMomentum)))
    (g s (x+t • ((0,v.val) : RootMomentum))) t

def Stable (F : A → CTField Q Mat) (f : CTField Q Mat) :=
  CTCombination F f ∧ ∃ g,CTCombination F g ∧ Along v f g

def times (F : A → CTField Q Mat) (G : B → CTField Q Mat) (p : A × B) :
    CTField Q Mat := fun s x => F p.1 s x * G p.2 s x

variable {v}

theorem Stable.product {F : A → CTField Q Mat} {G : B → CTField Q Mat}
    {L : C → CTField Q Mat} {f g : CTField Q Mat} (hf : Stable v F f) (hg : Stable v G g)
    (h : ∀ i j, CTCombination L (fun s x => F i s x * G j s x)) :
    Stable v L (fun s x => f s x*g s x) := by
  obtain ⟨ha,F',hb,hh⟩ := hf
  obtain ⟨hc,G',hd,hi⟩ := hg
  exact ⟨ha.mul hc h,_,(hb.mul hc h).add (ha.mul hd h),
    fun s x t => (hh s x t).mul (hi s x t)⟩

theorem Stable.tensor {F : A → CTField Q Mat} {G : B → CTField Q Mat}
    {f g : CTField Q Mat} (hf : Stable v F f) (hg : Stable v G g) :
    Stable v (times F G) (fun s x => f s x*g s x) :=
  hf.product hg (fun i j => CTCombination.atom (F:=times F G) (i,j))

theorem Stable.relabel {F : A → CTField Q Mat} {G : B → CTField Q Mat}
    {f : CTField Q Mat} (hf : Stable v F f) (j : A → B) (hj : ∀ a,F a = G (j a)) :
    Stable v G f := by
  obtain ⟨ha,g,hb,hg⟩ := hf
  exact ⟨ha.map j hj,g,hb.map j hj,hg⟩

omit [DecidableEq ι] in
theorem trace_map {F : A → CTField Q Mat} {f : CTField Q Mat}
    {U : B → CTField Q ℂ} (j : A → B)
    (he : ∀ a s x,(F a s x).trace = U (j a) s x) (hf : CTCombination F f) :
    CTCombination U (fun s x => (f s x).trace) := by
  induction hf with
  | zero => simp only [Matrix.trace_zero];exact .zero
  | atom w => simp only [he];exact .atom (j w)
  | add _ _ ha hb => simp only [Matrix.trace_add];exact ha.add hb
  | scale u hu K hK _ ih => simp only [Matrix.trace_smul];exact ih.scale u hu K hK

theorem Stable.traced {F : A → CTField Q Mat} {f : CTField Q Mat}
    {U : B → CTField Q ℂ} (hf : Stable v F f) (j : A → B)
    (he : ∀ a s x,(F a s x).trace = U (j a) s x) :
    ∃ g,CTCombination U g ∧ Along v (fun s x => (f s x).trace) g := by
  obtain ⟨_,g,hg,hd⟩ := hf
  let T := (Matrix.traceLinearMap ι ℝ ℂ).toContinuousLinearMap
  exact ⟨_,trace_map j he hg,fun s x t => T.hasFDerivAt.comp_hasDerivAt t (hd s x t)⟩

theorem root_stable (w : RootWilsonRoute Q) :
    Stable v (ctRoot H) (ctRoot H w) :=
  ⟨.atom w,_,.atom (more w v),fun s x t => along_wilson w H.symbol s v x.2 t⟩

theorem vertex_stable (w : Option (RootWilsonRoute Q)) :
    Stable v (ctVertex H) (ctVertex H w) := by
  cases w with
  | none => exact ⟨.atom none,_,.zero,fun _ _ t => hasDerivAt_const t _⟩
  | some w => exact (root_stable H w (v:=v)).relabel some (fun _ => rfl)

include hm

theorem carrier_stable (j : RootCarrierRoute Q) :
    Stable v (ctCarrier H m r) (ctCarrier H m r j) :=
  ⟨.atom j,_,.atom (advance v j),fun s x t => along_carrier H hm j (r s) s v x t⟩

theorem slot_stable (j : RootWordSlot Q) :
    Stable v (ctSlot H m r) (ctSlot H m r j) := by
  have h := (carrier_stable H hm r j.carrier (v:=v)).product
    (vertex_stable H j.mark) (L:=ctSlot H m r)
      (fun i k => ct_slot_product (.atom i) (.atom k))
  cases j with
  | mk w u => cases u <;> exact h

end UV.BoxLimit