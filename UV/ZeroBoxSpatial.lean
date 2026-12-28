import UV.ZeroBoxCycle
import UV.ZeroBoxWinding

/-! Sum spatial insertions at zero four-momentum on each carrier and each Wilson contact, including the mandatory root. The resulting ordered trace is an exact circulation derivative with absolutely integrable derivative. -/

noncomputable section
open MeasureTheory Filter Set UV.SectorPlane UV.CommonSink
open scoped Topology
namespace UV.BoxLimit

set_option maxHeartbeats 1200000

local notation "V" => OSFourSpace

open scoped Matrix.Norms.L2Operator
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  (H : RootedHopping ι) {m : ℝ} (hm : 0<m) (r : ℝ)
local notation "Mat" => Matrix ι ι ℂ

variable (v : UnitVector Spatial)

def Block.fresh (b : Block) (p : Spatial) : Mat :=
  match b.contact with
  | none => 0
  | some w => (more w v).value H.symbol () p

def vectorBlock (m r : ℝ) (b : Block) (x : RootMomentum) : Mat :=
  let y := x+b.shift
  let G := H.inverse m r y
  G*(H.negativeSymbolDerivative (0,v.val)).eval r y*G*b.vtx H x.2 +
    G*b.fresh H v x.2

def vectorInsert (m r : ℝ) : List Block → RootMomentum → Mat
  | [],_ => 0
  | b::l,x => vectorBlock H v m r b x * concatenate H m r l x +
      blockValue H m r b x * vectorInsert m r l x

theorem fresh_derivative (b : Block) (p : Spatial) (t : ℝ) :
    HasDerivAt (fun a : ℝ => b.vtx H (p+a • v.val)) (b.fresh H v (p+t • v.val)) t := by
  rcases b with ⟨_,_|w⟩
  · exact hasDerivAt_const _ _
  · exact along_wilson w H.symbol () v p t

include hm

theorem vector_block_derivative (b : Block) (x : RootMomentum) (t : ℝ) :
    HasDerivAt (fun a : ℝ => blockValue H m r b (x+a • ((0,v.val) : RootMomentum)))
      (vectorBlock H v m r b (x+t • ((0,v.val) : RootMomentum))) t := by
  have h := (H.inverse_derivative hm r (x+b.shift) (0,v.val) t).mul
    (fresh_derivative H v b x.2 t)
  simpa only [blockValue,vectorBlock,add_right_comm x b.shift,Prod.snd_add,Prod.smul_snd] using h

theorem ordered_derivative (l : List Block) (x : RootMomentum) (t : ℝ) :
    HasDerivAt (fun a : ℝ => concatenate H m r l (x+a • ((0,v.val) : RootMomentum)))
      (vectorInsert H v m r l (x+t • ((0,v.val) : RootMomentum))) t := by
  induction l with
  | nil => exact hasDerivAt_const _ _
  | cons b l ih =>
    exact (vector_block_derivative H hm r v b x t).mul ih

variable [Nonempty ι]

theorem spatial_cancellation (hr : |r|≤1) (i : Fin 3) (w : Cycle) :
    let f := fun z => (vectorInsert H (axis i) m r w.pieces z).trace
    Integrable f ∧ (∫ z,f z)=0 := by
  intro f
  let W := w.chain.close
  let R := fun _ : Unit => r
  have hr' : ∀ s,|R s|≤1 := fun _ => hr
  obtain ⟨b,hb,he⟩ := word_derivative (axis i) H hm R W
  obtain ⟨B,hB⟩ := raw_control H hm hr' hb
  obtain ⟨A,hA⟩ := raw_control H hm hr' (CTCombination.atom W)
  have h : f = b () := by
    funext z
    let T := (Matrix.traceLinearMap ι ℝ ℂ).toContinuousLinearMap
    have hd := T.hasFDerivAt.comp_hasDerivAt 0
      (ordered_derivative H hm r (axis i) w.pieces z 0)
    change HasDerivAt (fun t : ℝ => (concatenate H m r w.pieces
      (z+t • ((0,(axis i).val) : RootMomentum))).trace)
      (f (z+(0:ℝ) • ((0,(axis i).val) : RootMomentum))) 0 at hd
    have hh := he () z 0
    simp only [cycle_trace,zero_smul,add_zero] at hd
    simp only [zero_smul,add_zero] at hh
    exact hd.unique hh
  rw [h]
  refine ⟨(hB ()).joint,?_⟩
  apply (show (∫ z,b () z)=∫ p,freq (b ()) p from integral_prod_symm _ (hB ()).joint).trans
  exact slope_zero (hA ()).sampled.1 (hB ()).sampled.1 (hB ()).sampled.2
    ((hA ()).continuous_slope (hB ()) i (he ()))

end UV.BoxLimit