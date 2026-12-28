import UV.ZeroBoxDerivedAverage
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-! For the periodized source each spatial contact has an independent
lift. A time contact has just the zero lift. The joint sum is
absolutely convergent at fixed charged momentum, before any
interpolation or charged trace. -/

noncomputable section
open MeasureTheory Filter Set UV.SectorPlane
open scoped Topology
namespace UV.BoxLimit.Source

set_option maxHeartbeats 1200000

open UV.CommonSink
open scoped Matrix.Norms.L2Operator
local notation "V" => OSFourSpace
variable {L ι : Type} [Fintype ι] [DecidableEq ι]
local notation "Mat" => Matrix ι ι ℂ
attribute [local instance] rootedSlotMeasurable rootedSlotBorel
variable (H : RootedHopping ι) (m : ℝ) (u : Kind L) (r : Time)
  (q : L → V) (x : RootMomentum) {d : ℝ}

open Classical in
def lifted (d : ℝ) (a b : Multiset L) (j : Mode) : Mat :=
  if spatial u a then ∫ y : Spatial,
      (twoBandDisplacementWave (x.2+point (flux q b)) y *
        twoBandLinkVariations (List.ofFn (fun k =>
          twoBandLineMode (dirs u a.toList k) (point (q (coord a k)))
            (y+node (period d) j))) 0) •
        gradedDisplacementKernel H.symbol (y+node (period d) j) ∂tileMass (period d)
  else if j=0 then 1 else 0

def Lifts : Word L → Type
  | [] => Unit
  | _::l => Mode × Lifts l

def windingTerm (d : ℝ) : (l : Word L) → Lifts l → Mat
  | [],_ => 1
  | a::l,j => H.inverse m r.val (x+drift q a l.sum) *
      lifted H u q x d a l.sum j.1 * windingTerm d l j.2

theorem total_grid (hq : ∀ i,Grid d (point (q i))) (b : Multiset L) :
    Grid d (point (flux q b)) := by
  induction b using Multiset.induction_on with
  | empty =>
    rw [show flux q 0=0 by simp [flux],show point 0=0 from map_zero spaceProjection]
    exact grid_zero _
  | @cons i b ih =>
    rw [flux_cons,show point (q i+flux q b)=point (q i)+point (flux q b) from
      map_add spaceProjection _ _]
    exact (hq i).add ih

variable (hd : 0<d) (hq : ∀ i,Grid d (point (q i))) (hx : Grid d x.2)
include hd hq hx

theorem lifted_sum (a b : Multiset L) :
    HasSum (lifted H u q x d a b) (link H u q x a b) := by
  classical
  by_cases ha : spatial u a
  · simp only [lifted,link,if_pos ha]
    exact periodized_contact hd H.symbol (dirs u a.toList) (point (flux q b))
      (fun i => point (q (coord a i))) (hx.add (total_grid q hq b))
  simp only [lifted,link,if_neg ha]
  exact hasSum_ite_eq (0:Mode) (1:Mat)

theorem word_images (l : Word L) :
    HasSum (windingTerm H m u r q x d l) (integrated H m u r q x l) := by
  induction l with
  | nil =>
    change HasSum (fun _ : Unit => (1:Mat)) 1
    simpa using (hasSum_fintype (fun _ : Unit => (1:Mat)))
  | cons a l ih =>
    let F := fun j => H.inverse m r.val (x+drift q a l.sum) * lifted H u q x d a l.sum j
    let G := windingTerm H m u r q x d l
    have hf : HasSum F (H.inverse m r.val (x+drift q a l.sum)*link H u q x a l.sum) :=
      (lifted_sum H u q x hd hq hx a l.sum).mul_left _
    have hs : Summable (fun i => ‖F i‖) := summable_norm_iff.mpr hf.summable
    have ht : Summable (fun i => ‖G i‖) := summable_norm_iff.mpr ih.summable
    rw [integrated,←hf.tsum_eq,←ih.tsum_eq,tsum_mul_tsum_of_summable_norm hs ht]
    exact (summable_mul_of_summable_norm hs ht).hasSum

variable [Fintype L]

theorem simultaneous_contacts {l : Word L} (hn : l.sum.Nodup) :
    Summable (fun j => ‖bill u r.val l • windingTerm H m u r q x d l j‖) ∧
    HasSum (fun j => bill u r.val l • windingTerm H m u r q x d l j)
      (∫ t,raw H m r.val u (r,t) q x l ∂cube L) := by
  have h := (word_images H m u r q x hd hq hx l).const_smul (bill u r.val l)
  rw [raw_average H m u r q x hn]
  exact ⟨summable_norm_iff.mpr h.summable,h⟩

end UV.BoxLimit.Source
