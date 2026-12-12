import UV.CTFinishContacts

/-! A common source for the on-site normalization, full charged operator
and marked root. The hopping variation is exactly the coefficient of λ
in the same action, including all the multi-mark Wilson contacts. -/

noncomputable section
open MeasureTheory Matrix Finset
open scoped Matrix.Norms.L2Operator ContDiff

namespace UV.SectorPlane

variable {Q P ι K : Type*} [MeasurableSpace Q] [NormedAddCommGroup P] [NormedSpace ℝ P]
  [Fintype ι] [DecidableEq ι] [DecidableEq K]
local notation "Mat" => Matrix ι ι ℂ

def ctTemporal (H : RootedHopping ι) (_ : Unit) : CTField Q Mat :=
  ctVertex H none

/-- At fixed electric order one can use the Taylor polynomial of each
elementary coupling. The finite support is on the transfers possible
from one row, without any cardinality bound on the ambient mode set. -/
structure CTAction (H : RootedHopping ι) (Q P K : Type*) [MeasurableSpace Q]
    [NormedAddCommGroup P] [NormedSpace ℝ P] where
  shift : K → Q → RootMomentum
  measurable : ∀ i, Measurable (shift i)
  V : K → K → CTField Q (P → Mat)
  W : K → K → CTField Q (P → Mat)
  temporal : ∀ i j, CTContacts (ctTemporal H) (V i j)
  spatial : ∀ i j, CTContacts (ctRoot H) (W i j)
  steps : K → Finset K
  support : ∀ i j, j ∉ steps i → ∀ s x y, V i j s x y = 0 ∧ W i j s x y = 0

namespace CTAction

variable {H : RootedHopping ι} (A : CTAction H Q P K)

def hop (i j : K) (s : Q) (x : RootMomentum) (y : P) : Mat :=
  (if i=j then H.symbol (x+A.shift i s).2 else 0) + A.W i j s x y

def onsite (m : ℝ) (i j : K) (s : Q) (x : RootMomentum) (y : P) : Mat :=
  (if i=j then (Complex.I*((x+A.shift i s).1:ℂ)) • (1:Mat) + (m:ℂ) • H.beta else 0) + A.V i j s x y

def operator (m : ℝ) (r : Q → ℝ) (i j : K) (s : Q) (x : RootMomentum) (y : P) : Mat :=
  A.onsite m i j s x y + (r s:ℂ) • A.hop i j s x y

theorem hop_smooth (i j : K) (s : Q) (x : RootMomentum) :
    ContDiff ℝ ∞ (A.hop i j s x) :=
  contDiff_const.add ((A.spatial i j).smooth _ _)

theorem onsite_smooth (m : ℝ) (i j : K) (s : Q) (x : RootMomentum) :
    ContDiff ℝ ∞ (A.onsite m i j s x) :=
  contDiff_const.add ((A.temporal i j).smooth _ _)

theorem zero_field (m : ℝ) (r : Q → ℝ) (i j : K) (s : Q) (x : RootMomentum) :
    A.operator m r i j s x 0 = if i=j then
      ((H.data (x+A.shift i s).2).scale (r s)).symbol m (x+A.shift i s).1 else 0 := by
  simp only [operator,onsite,hop,(A.spatial i j).unmarked,(A.temporal i j).unmarked,add_zero]
  by_cases h : i = j
  · simp [h,GradedHopping.symbol,GradedHopping.hamiltonian,GradedHopping.scale,H.grading,H.hopping,add_assoc]
  · simp [h]

theorem hop_jet (v : P) (vs : List P) (i j : K) (s : Q) (x : RootMomentum) :
    ctJet (v::vs) (A.hop i j s x) 0 = ctJet (v::vs) (A.W i j s x) 0 := by
  unfold hop
  rw [ctJet_add contDiff_const ((A.spatial i j).smooth s x),ctJet_const,zero_add]

theorem operator_jet (m : ℝ) (r : Q → ℝ) (v : P) (vs : List P) (i j : K) (s : Q) (x : RootMomentum) :
    ctJet (v::vs) (A.operator m r i j s x) 0 =
      ctJet (v::vs) (A.V i j s x) 0 + (r s:ℂ) • ctJet (v::vs) (A.W i j s x) 0 := by
  unfold operator
  rw [ctJet_add (A.onsite_smooth m i j s x) ((A.hop_smooth i j s x).const_smul (r s:ℂ)),
    ctJet_factor,A.hop_jet]
  unfold onsite
  rw [ctJet_add contDiff_const ((A.temporal i j).smooth s x),ctJet_const,zero_add]

theorem hopping (vs : List P) (i j : K) :
    CTCombination (ctRoot H) (fun s x => ctJet vs (A.hop i j s x) 0) := by
  cases vs with
  | nil =>
    simp only [ctJet,hop,(A.spatial i j).unmarked,add_zero]
    by_cases h : i=j
    · simp only [if_pos h]; exact ct_unmarked_hopping H _ (A.measurable i)
    · simp only [if_neg h]; exact .zero
  | cons v vs =>
    simp only [A.hop_jet]
    exact (A.spatial i j).jets _

def source (m : ℝ) {r : Q → ℝ} (hr : Measurable r) (hI : ∀ s, |r s| ≤ 1) :
    CTShift H m r P K where
  shift := A.shift
  measurable := A.measurable
  D := A.operator m r
  T := A.hop
  smoothD := fun i j s x => (A.onsite_smooth m i j s x).add ((A.hop_smooth i j s x).const_smul (r s:ℂ))
  smoothT := A.hop_smooth
  free := A.zero_field m r
  steps := fun _ _ => A.steps
  support := by
    intro v vs i j h s x
    have hV : A.V i j s x = fun _ => 0 := funext fun y => (A.support i j h s x y).1
    have hW : A.W i j s x = fun _ => 0 := funext fun y => (A.support i j h s x y).2
    rw [A.operator_jet,hV,hW,ctJet_const,smul_zero,add_zero]
  contact := by
    intro v vs i j
    simp only [A.operator_jet]
    have hV : CTContacts (ctVertex H) (A.V i j) := (A.temporal i j).map (fun _ => none) (fun _ => rfl)
    have hW : CTContacts (ctVertex H) (A.W i j) := (A.spatial i j).map some (fun _ => rfl)
    exact (hV.jets _).add ((hW.jets _).scale (fun s => (r s:ℂ)) (Complex.continuous_ofReal.measurable.comp hr)
      1 (fun s => by simpa using hI s))
  hopping := A.hopping

end CTAction
end UV.SectorPlane
