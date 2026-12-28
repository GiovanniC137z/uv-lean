import UV.ZeroBoxDerivedMonomials

/-! All derivative orders of a given labelled source are obtained
from a single smooth pencil. Repeated labels are absent from the
square-free source projection, whereas repeated transfers are allowed. -/

noncomputable section
open MeasureTheory Filter Set UV.SectorPlane
open scoped Topology
namespace UV.BoxLimit.Source

set_option maxHeartbeats 1200000

open scoped ContDiff Matrix.Norms.L2Operator
variable {L ι : Type} [Fintype L] [DecidableEq L] [Fintype ι] [DecidableEq ι]
local notation "Mat" => Matrix ι ι ℂ

def mon₀ (A : Finset L) (y : L → ℝ) := mon A y-mon A 0

omit [DecidableEq L] in
theorem mon₀_smooth (A : Finset L) : ContDiff ℝ ∞ (mon₀ A) :=
  (mon_smooth A).sub contDiff_const

theorem mon₀_jet (i : L) (l : List L) (A : Finset L) :
    ctJet ((i::l).map pulse) (mon₀ A) 0 =
      if (↑(i::l):Multiset L)=A.val then 1 else 0 := by
  rw [←mon_jet]
  have he : mon₀ A=fun y => mon A y+(-mon A 0) := funext fun _ => sub_eq_add_neg _ _
  rw [he,ctJet_add (mon_smooth A) contDiff_const,List.map_cons,ctJet_const,add_zero]

def series (C : Multiset L → Mat) (y : L → ℝ) : Mat :=
  ∑ A : Finset L,mon₀ A y • C A.val

theorem series_jet (C : Multiset L → Mat) {i : L} {l : List L} (hn : (i::l).Nodup) :
    ctJet ((i::l).map pulse) (series C) 0 = C (↑(i::l)) := by
  let B : Finset L := ⟨↑(i::l),hn⟩
  let f := fun (A : Finset L) (y : L → ℝ) => mon₀ A y • C A.val
  have h (A : Finset L) : ContDiff ℝ ∞ (f A) :=
    ((ContinuousLinearMap.toSpanSingleton ℂ (C A.val)).restrictScalars ℝ).contDiff.comp
      (mon₀_smooth A)
  unfold series
  rw [ctJet_sum Finset.univ f h,Finset.sum_eq_single B]
  · dsimp only [f]
    rw [ctJet_amp (mon₀_smooth B),mon₀_jet,if_pos (show (↑(i::l):Multiset L)=B.val from rfl),one_smul]
  · intro A _ he
    dsimp only [f]
    rw [ctJet_amp (mon₀_smooth A),mon₀_jet,if_neg (show (↑(i::l):Multiset L)≠A.val from
      fun hh => he (Finset.val_inj.mp hh.symm)),zero_smul]
  simp

omit [DecidableEq L] in
theorem series_contacts {B : Type} {F : B → CTField Unit (Matrix ι ι ℂ)}
    (C : Multiset L → RootMomentum → Mat)
    (hc : ∀ a,(∀ x,C a x=0) ∨ ∃ b z,∀ x,C a x=(z:ℂ) • F b () x) :
    CTContacts F (fun _ x => series (fun a => C a x)) := by
  apply CTContacts.finite_sum Finset.univ
    (fun (A : Finset L) _ x y => mon₀ A y • C A.val x)
  intro A
  rcases hc A.val with h|⟨b,z,h⟩
  · simp only [h,smul_zero];exact .zero
  have he : (fun (_ : Unit) x y => mon₀ A y • C A.val x)=
      fun (s : Unit) x y => z • (mon₀ A y • F b s x) := by
    funext s x y
    rw [h,smul_comm]
  rw [he]
  exact (CTContacts.mark b _ (mon₀_smooth A) (sub_self _)).scale
    (fun _ => z) measurable_const ‖z‖ (fun _ => le_rfl)

end UV.BoxLimit.Source
