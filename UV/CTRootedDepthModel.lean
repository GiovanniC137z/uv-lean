import UV.CTRootedTorus
import UV.CTDepthCost

/-! A shared positive depth labels the *entire* matter graph. Extend
the routed source expansion to functions of this depth so that a
different finite list of contacts cannot be chosen at each scale. -/

noncomputable section
open Matrix MeasureTheory Finset
open scoped Matrix.Norms.L2Operator ContDiff

namespace UV.SectorPlane

variable {Q P ι K : Type*} [MeasurableSpace Q] [NormedAddCommGroup P] [NormedSpace ℝ P]
  [Fintype ι] [DecidableEq ι] [DecidableEq K]
local notation "Mat" => Matrix ι ι ℂ

structure CTDepthModel (ι : Type*) [Fintype ι] [DecidableEq ι] where
  M : CTDepth → GradedMatterModel ι
  m : ℝ
  mass : ∀ r, (M r).mass = m
  pos : 0 < m
  bounds : ∀ d, ∃ C : ℝ, 0 ≤ C ∧ ∀ (r : CTDepth) (u : Fin d → UnitVector Spatial)
    (b : Spatial) (q : Fin d → Spatial),
    (∀ k, ‖gradedWilsonMark (M r).symbol u b q k‖ ≤ C*r.val⁻¹^6) ∧
    Summable (fun k => ‖gradedWilsonMark (M r).symbol u b q ((M r).momentum k)‖) ∧
    (∑' k, ‖gradedWilsonMark (M r).symbol u b q ((M r).momentum k)‖) ≤ C*r.val⁻¹^6

def CTRootedVertex.fixed : CTRootedVertex Q P → Prop
  | .temporal _ _ => True
  | .straight _ _ _ => True
  | .translated _ _ _ _ => False

def CTRootedSource.straight (U : CTRootedSource Q P K) : Prop :=
  ∀ i j, (U.vertex i j).fixed

namespace CTDepthModel

variable (D : CTDepthModel ι)

def root (w : RootWilsonRoute Q) : CTField Q (CTDepth → Mat) :=
  fun s x r => ctRoot (D.M r).rooted w s x

def vertex (w : Option (RootWilsonRoute Q)) : CTField Q (CTDepth → Mat) :=
  fun s x r => ctVertex (D.M r).rooted w s x

theorem temporal (a : CTRootedVertex Q P) (us : List P) :
    CTCombination D.vertex (fun s x _r => ctJet us (a.V (ι := ι) s x) 0) := by
  cases a with
  | temporal f hf =>
    simp only [CTRootedVertex.V,ctJet_amp (hf.sub contDiff_const)]
    exact (CTCombination.atom (F := D.vertex) none).scale (fun _ => ctJet us (fun y => f y-f 0) 0)
      measurable_const _ (fun _ => le_rfl)
  | straight | translated =>
    cases us with
    | nil => exact .zero
    | cons => simp only [CTRootedVertex.V,ctJet_const]; exact .zero

theorem spatial (a : CTRootedVertex Q P) (ha : a.fixed) (us : List P) :
    CTCombination D.root (fun s x r => ctJet us (a.W (D.M r).rooted s x) 0) := by
  cases a with
  | temporal =>
    cases us with
    | nil => exact .zero
    | cons => simp only [CTRootedVertex.W,ctJet_const]; exact .zero
  | translated => contradiction
  | straight w f hf =>
    have he (s : Q) (x : RootMomentum) (r : CTDepth) :
        ctJet us ((CTRootedVertex.straight w f hf).W (D.M r).rooted s x) 0 =
          (ctJet us (fun y => f y-f 0) 0) • D.root w s x r := by
      simp only [CTRootedVertex.W,ctJet_amp (hf.sub contDiff_const),
        (graded_fourier_wilson_contact (D.M r).rooted.symbol w.direction (w.base s)
          (fun j => w.photon j s) x.2).2]
      rfl
    simp only [he]
    exact (CTCombination.atom w).scale (fun _ => ctJet us (fun y => f y-f 0) 0)
      measurable_const _ (fun _ => le_rfl)

end CTDepthModel

namespace CTRootedSource

variable (U : CTRootedSource Q P K) (D : CTDepthModel ι)

theorem spatial_depth (hU : U.straight) (us : List P) (i j : K) :
    CTCombination D.root (fun s x r => ctJet us ((U.action (D.M r).rooted).W i j s x) 0) := by
  let f := fun l s x r => U.weight i l s •
    ctJet us ((U.vertex i l).W (D.M r).rooted s x) 0
  have h (l) : CTCombination D.root (f l) := by
    obtain ⟨M,hM⟩ := U.bounded i l
    exact (D.spatial _ (hU i l) us).scale (U.weight i l) (U.measurable_weight i l) M hM
  convert CTCombination.sum (U.edges i j) h using 1
  funext s x r
  let g := fun l y => U.weight i l s • (U.vertex i l).W (D.M r).rooted s x y
  have hg (l) : ContDiff ℝ ∞ (g l) :=
    (((U.vertex i l).spatial_contacts (D.M r).rooted).smooth s x).const_smul _
  simp only [action,Finset.sum_apply]
  rw [ctJet_sum _ g hg]
  simp only [g,ctJet_factor,f]

theorem temporal_depth (us : List P) (i j : K) :
    CTCombination D.vertex (fun s x r => ctJet us ((U.action (D.M r).rooted).V i j s x) 0) := by
  let f := fun l s x (_r : CTDepth) => U.weight i l s •
    ctJet us ((U.vertex i l).V (ι := ι) s x) 0
  have h (l) : CTCombination D.vertex (f l) := by
    obtain ⟨M,hM⟩ := U.bounded i l
    exact (D.temporal _ us).scale (U.weight i l) (U.measurable_weight i l) M hM
  convert CTCombination.sum (U.edges i j) h using 1
  funext s x r
  let g := fun l y => U.weight i l s • (U.vertex i l).V (ι := ι) s x y
  have hg (l) : ContDiff ℝ ∞ (g l) :=
    (((U.vertex i l).temporal_contacts (D.M r).rooted).smooth s x).const_smul _
  simp only [action,Finset.sum_apply]
  rw [ctJet_sum _ g hg]
  simp only [g,ctJet_factor,f]

theorem hopping_depth (hU : U.straight) (us : List P) (i j : K) :
    CTCombination D.root (fun s x r => ctJet us ((U.action (D.M r).rooted).hop i j s x) 0) := by
  cases us with
  | nil =>
    have he (s : Q) (x : RootMomentum) (r : CTDepth) :
        (U.action (D.M r).rooted).W i j s x 0 = 0 :=
      ((U.action (D.M r).rooted).spatial i j).unmarked s x
    simp only [ctJet,CTAction.hop,he,add_zero]
    by_cases h : i=j
    · simp only [if_pos h]
      let w : RootWilsonRoute Q :=
        ⟨0,Fin.elim0,fun s => (U.shift i s).2,Fin.elim0,measurable_snd.comp (U.measurable i),fun j => Fin.elim0 j⟩
      convert CTCombination.atom (F := D.root) w using 1
      funext s x r
      simp [CTDepthModel.root,ctRoot,w,RootWilsonRoute.value,gradedWilsonMark,iteratedFDeriv_zero_apply,action]
    · simp only [if_neg h]; exact .zero
  | cons v vs =>
    simp only [CTAction.hop_jet]
    exact U.spatial_depth D hU _ i j

end CTRootedSource
end UV.SectorPlane
