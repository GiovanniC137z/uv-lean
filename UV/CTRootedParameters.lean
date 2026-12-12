import UV.CTRootedTorusWords

/-! Pull a source back along a measurable parameter map. This permits
independent integration over each interpolation interval while keeping
the physical external and photon momenta fixed. -/

noncomputable section
open Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator ContDiff

namespace UV.SectorPlane

variable {Q R P ι K : Type*} [MeasurableSpace Q] [MeasurableSpace R]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [Fintype ι] [DecidableEq ι] [DecidableEq K]
local notation "Mat" => Matrix ι ι ℂ

def RootWilsonRoute.pull (w : RootWilsonRoute Q) {g : R → Q} (hg : Measurable g) : RootWilsonRoute R :=
  ⟨w.order,w.direction,w.base ∘ g,fun i => w.photon i ∘ g,w.base_measurable.comp hg,
    fun i => (w.photon_measurable i).comp hg⟩

omit [Fintype ι] [DecidableEq ι] in
theorem CTCombination.pull {A B : Type*} {F : A → CTField Q Mat} {G : B → CTField R Mat}
    {f : CTField Q Mat} (h : CTCombination F f) {g : R → Q} (hg : Measurable g)
    (j : A → B) (hj : ∀ a s x, F a (g s) x = G (j a) s x) :
    CTCombination G (fun s => f (g s)) := by
  induction h with
  | zero => exact .zero
  | atom a =>
    change CTCombination G (fun s x => F a (g s) x)
    simp only [hj]
    exact .atom (j a)
  | add _ _ ha hb => exact ha.add hb
  | scale u hu M hm _ ih => exact ih.scale (u ∘ g) (hu.comp hg) M (fun s => hm (g s))

namespace CTAction
variable {H : RootedHopping ι} (A : CTAction H Q P K) {g : R → Q} {r : R → ℝ}

def pulled (m : ℝ) (hg : Measurable g) (hr : Measurable r) (hI : ∀ s, |r s| ≤ 1) :
    CTShift H m r P K where
  shift := fun i s => A.shift i (g s)
  measurable := fun i => (A.measurable i).comp hg
  D := fun i j s => A.operator m (fun _ => r s) i j (g s)
  T := fun i j s => A.hop i j (g s)
  smoothD := fun i j s x => (A.onsite_smooth m i j (g s) x).add
    ((A.hop_smooth i j (g s) x).const_smul (r s:ℂ))
  smoothT := fun i j s x => A.hop_smooth i j (g s) x
  free := fun i j s x => A.zero_field m (fun _ => r s) i j (g s) x
  steps := fun _ _ => A.steps
  support := by
    intro v vs i j h s x
    have hV : A.V i j (g s) x = fun _ => 0 := funext fun y => (A.support i j h (g s) x y).1
    have hW : A.W i j (g s) x = fun _ => 0 := funext fun y => (A.support i j h (g s) x y).2
    rw [A.operator_jet,hV,hW,ctJet_const,smul_zero,add_zero]
  contact := by
    intro v vs i j
    simp only [A.operator_jet]
    have hV : CTCombination (ctVertex H) (fun s x => ctJet (v::vs) (A.V i j (g s) x) 0) :=
      ((A.temporal i j).jets (v::vs)).pull hg (fun _ => none) (fun _ _ _ => rfl)
    have hW : CTCombination (ctVertex H) (fun s x => ctJet (v::vs) (A.W i j (g s) x) 0) :=
      ((A.spatial i j).jets (v::vs)).pull hg (fun w => some (w.pull hg)) (fun _ _ _ => rfl)
    exact hV.add (hW.scale (fun s => (r s:ℂ)) (Complex.continuous_ofReal.measurable.comp hr)
      1 (fun s => by simpa using hI s))
  hopping := fun vs i j => (A.hopping vs i j).pull hg (fun w => w.pull hg) (fun _ _ _ => rfl)

theorem pulled_route (m : ℝ) (hg : Measurable g) (hr : Measurable r) (hI : ∀ s, |r s| ≤ 1)
    (s : R) (x : RootMomentum) (w : CTVariation P) (i j : K) :
    (A.pulled m hg hr hI).route s x w i j =
      (A.source m (r := fun _ => r s) measurable_const (fun _ => hI s)).route (g s) x w i j := by
  induction w generalizing i with
  | root vs => rfl
  | add _ _ ha hb => exact congrArg₂ (· + ·) (ha i) (hb i)
  | neg _ ha => exact congrArg Neg.neg (ha i)
  | insert v vs a ha =>
    rw [CTShift.route,CTShift.route]
    exact Finset.sum_congr rfl (fun l _ => congrArg (fun M => _ * M) (ha l))

end CTAction
end UV.SectorPlane
