import UV.CTRootedSea
import UV.ContinueTwoBandGradedFourierLink

/-! Build the source from ordinary temporal marks and the actual
straight-link displacement integrals. The radial coordinate form keeps
the link fractions fixed while differentiating the Fourier translations.
Coincident transfers are summed, preserving their multiplicities. -/

noncomputable section
open Matrix MeasureTheory Filter
open scoped Matrix.Norms.L2Operator ContDiff RealInnerProductSpace

namespace UV.SectorPlane

variable {Q P ι K : Type*} [MeasurableSpace Q] [NormedAddCommGroup P] [NormedSpace ℝ P]
  [Fintype ι] [DecidableEq ι] [DecidableEq K]
local notation "Mat" => Matrix ι ι ℂ

/-- A smooth amplitude may contain any finite product of source
coordinates. The constant value is removed from the perturbation. -/
inductive CTRootedVertex (Q P : Type*) [MeasurableSpace Q] [NormedAddCommGroup P] [NormedSpace ℝ P] where
  | temporal (a : P → ℂ) (ha : ContDiff ℝ ∞ a)
  | straight (w : RootWilsonRoute Q) (a : P → ℂ) (ha : ContDiff ℝ ∞ a)
  | translated (L : CTTranslation Q P) {d : ℕ} (u : Fin d → UnitVector Spatial)
      (a : P → ℝ) (ha : ContDiff ℝ ∞ a)

namespace CTRootedVertex

variable (H : RootedHopping ι)

/-- The unaveraged Fourier integral of the displacement moments
for a mark at an interpolated position on a straight segment. -/
def displaced (L : CTTranslation Q P) {d : ℕ} (u : Fin d → UnitVector Spatial)
    (a : P → ℝ) (s : Q) (x : RootMomentum) (y : P) : Mat :=
  a y • ∫ z, (twoBandDisplacementWave (L.point s x y) z *
    (∏ j, Complex.I * (⟪z,(u j).val⟫:ℂ))) • gradedDisplacementKernel H.symbol z

theorem displaced_eq (L : CTTranslation Q P) {d : ℕ} (u : Fin d → UnitVector Spatial)
    (a : P → ℝ) (s : Q) (x : RootMomentum) (y : P) :
    displaced H L u a s x y = L.mark H u a s x y := by
  rw [displaced,graded_displacement_moments]
  rfl

def V : CTRootedVertex Q P → CTField Q (P → Mat)
  | .temporal a _ => fun _ _ y => (a y-a 0) • 1
  | _ => fun _ _ _ => 0

def W : CTRootedVertex Q P → CTField Q (P → Mat)
  | .temporal _ _ => fun _ _ _ => 0
  | .straight w a _ => fun s x y =>
    (a y-a 0) • ∫ z, gradedFourierWilsonKernel H.symbol w.direction (w.base s) (fun j => w.photon j s) x.2 z
  | .translated L u a _ => fun s x y =>
    displaced H L u a s x y - displaced H L u a s x 0

theorem temporal_contacts (v : CTRootedVertex Q P) :
    CTContacts (ctTemporal H) (v.V (ι := ι)) := by
  cases v with
  | temporal a ha => exact .mark () (fun y => a y-a 0) (ha.sub contDiff_const) (sub_self _)
  | straight => exact .zero
  | translated => exact .zero

theorem spatial_contacts (v : CTRootedVertex Q P) :
    CTContacts (ctRoot H) (v.W H) := by
  cases v with
  | temporal => exact .zero
  | straight w a ha =>
    have he : (straight w a ha).W H =
        fun s x y => (a y-a 0) • ctRoot H w s x := by
      funext s x y
      simp only [W,(graded_fourier_wilson_contact H.symbol w.direction (w.base s)
        (fun j => w.photon j s) x.2).2]
      rfl
    rw [he]
    exact .mark w _ (ha.sub contDiff_const) (sub_self _)
  | translated L u a ha =>
    have he : (translated L u a ha).W H =
        fun s x y => L.mark H u a s x y + -L.mark H u a s x 0 := by
      funext s x y
      simp only [W,displaced_eq,sub_eq_add_neg]
    rw [he]
    exact .moving H L u a ha id (fun _ => rfl)

end CTRootedVertex

theorem CTContacts.finite_sum {J B : Type*} (t : Finset J) {F : B → CTField Q Mat}
    (f : J → CTField Q (P → Mat)) (h : ∀ i, CTContacts F (f i)) :
    CTContacts F (fun s x y => ∑ i ∈ t, f i s x y) := by
  classical
  induction t using Finset.induction with
  | empty => simp only [Finset.sum_empty]; exact .zero
  | insert j t hj ih => simp only [Finset.sum_insert hj]; exact (h j).add ih

/-- Arbitrary finite contact alphabet at each mode. An incidence map,
not a set of distinct outgoing momenta, labels the alternatives. -/
structure CTRootedSource (Q P K : Type*) [MeasurableSpace Q]
    [NormedAddCommGroup P] [NormedSpace ℝ P] where
  shift : K → Q → RootMomentum
  measurable : ∀ k, Measurable (shift k)
  count : K → ℕ
  target : (i : K) → Fin (count i) → K
  vertex : (i : K) → Fin (count i) → CTRootedVertex Q P
  weight : (i : K) → Fin (count i) → Q → ℂ
  measurable_weight : ∀ i j, Measurable (weight i j)
  bounded : ∀ i j, ∃ M, ∀ s, ‖weight i j s‖ ≤ M

namespace CTRootedSource

variable (U : CTRootedSource Q P K) (H : RootedHopping ι)

def edges (i j : K) := Finset.univ.filter fun l => U.target i l = j

def action : CTAction H Q P K where
  shift := U.shift
  measurable := U.measurable
  V := fun i j s x y => ∑ l ∈ U.edges i j, U.weight i l s • (U.vertex i l).V s x y
  W := fun i j s x y => ∑ l ∈ U.edges i j, U.weight i l s • (U.vertex i l).W H s x y
  temporal := by
    intro i j
    apply CTContacts.finite_sum _ (fun l s x y => U.weight i l s • (U.vertex i l).V s x y)
    intro l
    obtain ⟨M,hM⟩ := U.bounded i l
    exact ((U.vertex i l).temporal_contacts H).scale _ (U.measurable_weight i l) M hM
  spatial := by
    intro i j
    apply CTContacts.finite_sum _ (fun l s x y => U.weight i l s • (U.vertex i l).W H s x y)
    intro l
    obtain ⟨M,hM⟩ := U.bounded i l
    exact ((U.vertex i l).spatial_contacts H).scale _ (U.measurable_weight i l) M hM
  steps := fun i => Finset.univ.image (U.target i)
  support := by
    intro i j h s x y
    have he : U.edges i j = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro l hl
      exact h (Finset.mem_image.mpr ⟨l,Finset.mem_filter.mp hl⟩)
    simp only [he,Finset.sum_empty,and_self]

end CTRootedSource
end UV.SectorPlane
