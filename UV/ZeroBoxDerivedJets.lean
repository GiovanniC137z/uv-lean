import UV.ZeroBoxDerivedOrder
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! Replacing the labels of a contact by a multiset is exact for
smooth sources. This does not permute different inverse factors. -/

noncomputable section
open MeasureTheory Filter Set UV.SectorPlane
open scoped Topology
namespace UV.BoxLimit.Source

set_option maxHeartbeats 1200000

open scoped ContDiff
open private ct_smooth_line from UV.CTFinishJets

variable {P E L : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] {f : P → E}

theorem jet_first (hf : ContDiff ℝ ∞ f) (v : P) (l : List P) :
    ctJet (v::l) f = fun x => fderiv ℝ (ctJet l f) x v := by
  funext x
  exact (ct_smooth_line (ctJet_smooth hf l) x v).deriv

theorem jet_two (hf : ContDiff ℝ ∞ f) (v w : P) (l : List P) (x : P) :
    ctJet (v::w::l) f x = fderiv ℝ (fderiv ℝ (ctJet l f)) x v w := by
  let D := ContinuousLinearMap.apply ℝ E w
  have hh : ContDiff ℝ ∞ (fderiv ℝ (ctJet l f)) :=
    (ctJet_smooth hf l).fderiv_right (by simp)
  have h := D.hasFDerivAt.comp x ((hh.differentiable (by simp)) x).hasFDerivAt
  rw [jet_first hf,jet_first hf]
  change fderiv ℝ (D ∘ fderiv ℝ (ctJet l f)) x v=_
  rw [h.fderiv]
  rfl

theorem jet_perm (hf : ContDiff ℝ ∞ f) {l k : List P} (hp : l.Perm k) :
    ctJet l f=ctJet k f := by
  induction hp with
  | nil => rfl
  | cons v _ ih => rw [jet_first hf,jet_first hf,ih]
  | swap v w l =>
    funext x
    rw [jet_two hf,jet_two hf]
    exact ((ctJet_smooth hf l).contDiffAt (x:=x)).isSymmSndFDerivAt (by
      simp
      exact (WithTop.coe_le_coe.mpr (le_top : (2:ℕ∞) ≤ ⊤))) w v
  | trans _ _ ih hi => exact ih.trans hi

def moment (f : P → E) (x : P) (z : L → P) (a : Multiset L) :=
  ctJet (a.toList.map z) f x

theorem moment_list (hf : ContDiff ℝ ∞ f) (x : P) (z : L → P) (l : List L) :
    moment f x z (↑l)=ctJet (l.map z) f x := by
  have hp : (l:Multiset L).toList.Perm l :=
    Multiset.coe_eq_coe.mp (Multiset.coe_toList _)
  exact congrFun (jet_perm hf (hp.map z)) x

theorem moment_add_mark (hf : ContDiff ℝ ∞ f) (x : P) (z : L → P) (i : L)
    (a : Multiset L) :
    moment f x z (i ::ₘ a)=fderiv ℝ (fun y => moment f y z a) x (z i) := by
  induction a using Quotient.inductionOn with
  | h l =>
    change moment f x z (↑(i::l))=fderiv ℝ (fun y => moment f y z (↑l)) x (z i)
    simp only [moment_list hf,List.map_cons,jet_first hf]

end UV.BoxLimit.Source
