import UV.CTRootedAverage

/-! Fixed torus including the normalized, prepared charged loops.
Open endpoints can be supplied as any of the uniformly bounded
open-line amplitudes. Tree edges, including bridges, retain the
actual harmonic projection. -/

noncomputable section
open Matrix MeasureTheory Finset
open scoped Matrix.Norms.L2Operator

namespace UV.SectorPlane

variable {P ι K J C O : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [Fintype ι] [DecidableEq ι] [DecidableEq K] [Fintype J] [Fintype C] [Fintype O]

def ctTorusGraph {n : ℕ} {v₀ : ℝ} (M : GradedMatterModel ι) (c : GradedGaugeCutoff v₀) (a : ℝ)
    (src dst : Fin n → Option (Fin n)) (u v : J → Option (Fin n)) (b : Fin n → OrderedTorusTransfer)
    (tree : Fin n → GradedPhotonLine) (chord : J → GradedPhotonLine)
    (A : C → CTAction M.rooted (GradedChordSpace J) P K) (us : C → List P) (k : C → K)
    (g : O → GradedChordSpace J → ℂ) :=
  UV.wilsonJointFactors (fun q => gradedPhotonWord c M.spacing a src dst u v b tree chord q *
    ∏ j, g j q) (fun j => (A j).torusCoefficient (us j) (k j))

theorem ct_torus_graph_absolute [Nonempty ι] {n : ℕ} {v₀ a : ℝ}
    (M : GradedMatterModel ι) (c : GradedGaugeCutoff v₀) (hν : 0<v₀) (ha : 0<a)
    (src dst : Fin n → Option (Fin n)) (u v : J → Option (Fin n)) (b : Fin n → OrderedTorusTransfer)
    (tree : Fin n → GradedPhotonLine) (chord : J → GradedPhotonLine)
    (A : C → CTAction M.rooted (GradedChordSpace J) P K) (us : C → List P) (k : C → K)
    (g : O → GradedChordSpace J → ℂ)
    (hg : ∀ i, Measurable (g i) ∧ ∃ B : ℝ, ∀ q, ‖g i q‖ ≤ B) :
    Integrable (ctTorusGraph M c a src dst u v b tree chord A us k g)
      ((Measure.pi fun _ : J => orderedTorusTransferMeasure).prod
        (Measure.pi fun _ : C => gradedChargedMeasure)) := by
  let H := gradedPhotonWord c M.spacing a src dst u v b tree chord
  let W := fun q => H q * ∏ j, g j q
  let μ := Measure.pi fun _ : J => orderedTorusTransferMeasure
  let d := min (M.spacing 0) (min (M.spacing 1) (M.spacing 2))
  have hd : 0<d := lt_min (M.spacing_pos _) (lt_min (M.spacing_pos _) (M.spacing_pos _))
  have hδ (i) : d ≤ M.spacing i := by fin_cases i <;> simp [d]
  have hH := graded_photon_graph_integrable c hν ha hd M.spacing hδ src dst u v b tree chord
  have hW : Measurable W := hH.1.mul (Finset.measurable_prod _ (fun j _ => (hg j).1))
  choose R hR using fun i => (hg i).2
  have hi : Integrable W μ := by
    apply (hH.2.norm.mul_const (∏ j,R j)).mono' hW.aestronglyMeasurable
    apply ae_of_all
    intro q
    rw [show ‖W q‖=‖H q‖*∏ j,‖g j q‖ by simp [W,norm_prod]]
    exact mul_le_mul_of_nonneg_left (prod_le_prod (fun _ _ => norm_nonneg _)
      (fun j _ => hR j q)) (norm_nonneg _)
  have hc (i) := (A i).torus_bounds (us i) (k i)
  choose L hL using fun i => (hc i).2
  exact (UV.wilson_joint_factors_measure (fun _ : C => gradedChargedMeasure) μ hW hi
    (fun i => (hc i).1) (fun i q => (hL i q).1) L (fun i q => (hL i q).2)).1

end UV.SectorPlane
