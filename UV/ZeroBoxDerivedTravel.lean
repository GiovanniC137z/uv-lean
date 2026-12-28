import UV.ZeroBoxDerivedElementary

/-! Exact travel of every marked inverse and contact through the
actual Fourier action. The induction follows the operator product
from the input column. Its index is the sum of the downstream
momenta, including temporal components. -/

noncomputable section
open MeasureTheory Filter Set UV.SectorPlane
open scoped Topology
namespace UV.BoxLimit.Source

set_option maxHeartbeats 1200000

open scoped Matrix.Norms.L2Operator
open Classical
local notation "V" => OSFourSpace
variable {L ι : Type} [Fintype ι] [DecidableEq ι]
local notation "Mat" => Matrix ι ι ℂ
variable (H : RootedHopping ι) (m : ℝ) (u : Kind L) (r : Time)
  (q : L → V) (x : RootMomentum)

def lead (a b : Multiset L) : Mat :=
  H.inverse m r.val (x+drift q a b) * (factor u r.val a [0] • link H u q x a b)

theorem step_coeff (a : Multiset L) {l : Word L} {b} (h : Valid l b) :
    lead H m u r q x a b * coefficient H m u r q x l=coefficient H m u r q x (a::l) := by
  have hf : factor u r.val a [0]=factor u r.val a l := by simp [factor,h.ne]
  rw [lead,hf,coefficient,coefficient,bill,integrated,h.mass]
  simp only [smul_mul_assoc,mul_smul_comm,←mul_smul,mul_comm (bill u r.val l) (factor u r.val a l)]

theorem step_collect (a : Multiset L) {p : CTVariation L} {b} (h : Uses p b) :
    lead H m u r q x a b * collect (coefficient H m u r q x) p =
      collect (before a (coefficient H m u r q x)) p :=
  h.map (act (lead H m u r q x a b)) _ _ fun _ hl => step_coeff H m u r q x a hl

variable [Fintype L] [DecidableEq L]

def pencil := (action H u q).source m (r:=fun _ => r.val) measurable_const
  (fun _ => abs_le.mpr r.property)

theorem route_start {ks : List L} (hn : ks.Nodup) :
    (pencil H m u r q).route () x (tag pulse (.root ks)) (momentum q ks) 0 =
      coefficient H m u r q x [ks] := by
  rw [tag,CTShift.route]
  change H.inverse m r.val (x+momentum q ks) *
    ctJet (ks.map pulse) ((action H u q).hop (momentum q ks) 0 () x) 0=_
  rw [root_step H u q x r.val hn]
  simp [coefficient,bill,integrated,mul_smul_comm,drift,momentum]

theorem route_insert {ks : List L} {k : L} (hn : (k::ks).Nodup) (b : Multiset L)
    (p : CTVariation L) :
    (pencil H m u r q).route () x (tag pulse (.insert k ks p))
      (momentum q ((↑(k::ks):Multiset L)+b)) 0 =
      lead H m u r q x (↑(k::ks)) b *
        (pencil H m u r q).route () x (tag pulse p) (momentum q b) 0 := by
  let a : Multiset L := ↑(k::ks)
  let i := momentum q (a+b)
  have hs : incoming q i a=momentum q b := suffix q a b
  have hj (j : RootMomentum) : ctJet (pulse k::ks.map pulse)
      ((pencil H m u r q).D i j () x) 0 =
      if momentum q b=j then factor u r.val a [0] • valueAt H u q a j x else 0 := by
    rw [←hs]
    exact operator_step H m u q x r.val i j hn (l:=[0]) (by simp)
  rw [tag,CTShift.route,Finset.sum_eq_single (momentum q b)]
  · rw [hj,if_pos rfl,valueAt_link]
    rfl
  · intro j _ h
    rw [hj,if_neg h.symm,mul_zero,zero_mul]
  intro h
  exact False.elim (h (hs ▸ reached q i (a:=a) hn))

theorem routed_variation {p : CTVariation L} {b} (h : Uses p b) (hn : b.Nodup) :
    (pencil H m u r q).route () x (tag pulse p) (momentum q b) 0 =
      collect (coefficient H m u r q x) p := by
  induction h with
  | root vs => exact route_start H m u r q x hn
  | insert v vs h ih =>
    obtain ⟨ha,hb,_⟩ := Multiset.nodup_add.mp hn
    rw [collect,←step_collect H m u r q x _ h,←ih hb]
    exact route_insert H m u r q x (k:=v) (ks:=vs) ha _ _
  | add _ _ ih hk => rw [tag,CTShift.route,collect,ih hn,hk hn]
  | neg _ ih => rw [tag,CTShift.route,collect,ih hn]

end UV.BoxLimit.Source
