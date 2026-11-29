import UV.ContinueTwoBandGradedOpen
import UV.ContinueTwoBandGradedPhoton
import UV.ContinueWilsonJointTraces
import UV.ContinueFourierHoppingTorusSum

/-! Fixed-torus joint graph integrals at arbitrary hopping strength.
The photon flow is solved by integer incidence on lattice momenta and
by real incidence on carrier frequencies. Every closed word has its
own full charged loop, whereas every open word starts at its root. -/

noncomputable section
open MeasureTheory Matrix Finset
open scoped Matrix.Norms.L2Operator

namespace UV.SectorPlane

variable {J C O ι : Type*} [Fintype J] [Fintype ι] [DecidableEq ι] [Nonempty ι]

abbrev GradedChordSpace (J : Type*) := J → OrderedTorusTransfer
abbrev GradedSpatialLabels (J : Type*) := J → OrderedHopWinding

def gradedSpatialLabels (q : GradedChordSpace J) : GradedSpatialLabels J := fun j => (q j).1

omit [Fintype J] in
theorem graded_labels_measurable : Measurable (gradedSpatialLabels (J := J)) :=
  measurable_pi_iff.mpr (fun j => measurable_fst.comp (measurable_pi_apply j))

def gradedPhotonWord {n : ℕ} {v₀ : ℝ} (c : GradedGaugeCutoff v₀) (δ : Fin 3 → ℝ) (a : ℝ)
    (src dst : Fin n → Option (Fin n)) (u v : J → Option (Fin n)) (b : Fin n → OrderedTorusTransfer)
    (tree : Fin n → GradedPhotonLine) (chord : J → GradedPhotonLine) (q : GradedChordSpace J) : ℂ :=
  ((∏ i, (tree i).value c δ a (orderedTorusTreeFlow src dst u v b q i)) *
    ∏ j, (chord j).value c δ a (q j) : ℝ)

theorem graded_photon_graph_integrable {n : ℕ} {v₀ a d : ℝ} (c : GradedGaugeCutoff v₀)
    (hv₀ : 0<v₀) (ha : 0<a) (hd : 0<d) (δ : Fin 3 → ℝ) (hδ : ∀ i,d≤δ i)
    (src dst : Fin n → Option (Fin n)) (u v : J → Option (Fin n)) (b : Fin n → OrderedTorusTransfer)
    (tree : Fin n → GradedPhotonLine) (chord : J → GradedPhotonLine) :
    let W := gradedPhotonWord c δ a src dst u v b tree chord
    Measurable W ∧ Integrable W (Measure.pi fun _ : J => orderedTorusTransferMeasure) := by
  intro W
  let I := fun (q : GradedChordSpace J) i => orderedTorusTreeFlow src dst u v b q i
  have hW : Measurable W := Complex.continuous_ofReal.measurable.comp
    ((Finset.measurable_prod _ (fun i _ => ((tree i).measurable c δ a).comp (UV.measurable_ordered_torus_tree src dst u v b i))).mul
    (Finset.measurable_prod _ (fun j _ => ((chord j).measurable c δ a).comp (measurable_pi_apply j))))
  let K := max 1 ((((1+2*v₀)+(1+v₀⁻¹))*(1+(a/2)⁻¹))^2)
  have hK : 0≤K := zero_le_one.trans (le_max_left _ _)
  refine ⟨hW,ordered_torus_tree_chord_integrable src dst u v b (fun i => (tree i).kind) (fun j => (chord j).kind)
    hd hδ (half_pos ha) W hW.aestronglyMeasurable (K := K^n*K^(Fintype.card J)) (by positivity) ?_⟩
  apply ae_of_all
  intro q
  let T := fun i => (tree i).kind.torusLine δ (a/2) (I q i)
  let D := fun j => (chord j).kind.torusLine δ (a/2) (q j)
  have ht := prod_le_prod (s := univ) (fun i _ => abs_nonneg ((tree i).value c δ a (I q i)))
    (fun i _ => (tree i).domination c hv₀ ha δ (I q i))
  have hc := prod_le_prod (s := univ) (fun j _ => abs_nonneg ((chord j).value c δ a (q j)))
    (fun j _ => (chord j).domination c hv₀ ha δ (q j))
  change (∏ i, |(tree i).value c δ a (I q i)|) ≤ ∏ i, K*T i at ht
  change (∏ j, |(chord j).value c δ a (q j)|) ≤ ∏ j, K*D j at hc
  simp only [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin] at ht hc
  dsimp only [W,gradedPhotonWord]
  rw [Complex.norm_real,Real.norm_eq_abs,abs_mul,Finset.abs_prod,Finset.abs_prod]
  apply (mul_le_mul ht hc (prod_nonneg fun _ _ => abs_nonneg _) (mul_nonneg (pow_nonneg hK _)
    (prod_nonneg fun _ _ => OrderedPhotonKind.torusLine_nonneg _ _ _ _))).trans_eq
  change (K^n*∏ i,T i)*(K^(Fintype.card J)*∏ j,D j)=_
  dsimp only [T,D,I]
  ring

variable [Fintype C] [Fintype O]

def gradedRoutedGraph {n : ℕ} {v₀ : ℝ} (M : GradedMatterModel ι) (c : GradedGaugeCutoff v₀) (a : ℝ)
    (src dst : Fin n → Option (Fin n)) (u v : J → Option (Fin n)) (b : Fin n → OrderedTorusTransfer)
    (tree : Fin n → GradedPhotonLine) (chord : J → GradedPhotonLine)
    (L : C → GradedClosedWord (GradedChordSpace J) (GradedSpatialLabels J))
    (P : O → GradedOpenWord ι (GradedChordSpace J) (GradedSpatialLabels J)) :=
  wilsonJointFactors (fun q => gradedPhotonWord c M.spacing a src dst u v b tree chord q *
    ∏ j, (P j).value M q (gradedSpatialLabels q))
    (fun j q => (L j).value M q (gradedSpatialLabels q))

/-- The joint absolute integral in every independent photon and charged
loop variable is finite, for the actual dressed words and gauge-completed
photon ends above. The tree may contain a bridge or force a harmonic
line; a harmonic photon line contributes zero. -/
theorem graded_routed_graph_absolute {n : ℕ} {v₀ a : ℝ} (M : GradedMatterModel ι) (c : GradedGaugeCutoff v₀)
    (hν : 0<v₀) (ha : 0<a) (src dst : Fin n → Option (Fin n)) (u v : J → Option (Fin n))
    (b : Fin n → OrderedTorusTransfer) (tree : Fin n → GradedPhotonLine) (chord : J → GradedPhotonLine)
    (L : C → GradedClosedWord (GradedChordSpace J) (GradedSpatialLabels J))
    (P : O → GradedOpenWord ι (GradedChordSpace J) (GradedSpatialLabels J)) :
    Integrable (gradedRoutedGraph M c a src dst u v b tree chord L P)
      ((Measure.pi fun _ : J => orderedTorusTransferMeasure).prod (Measure.pi fun _ : C => gradedChargedMeasure)) := by
  let H := gradedPhotonWord c M.spacing a src dst u v b tree chord
  let U := fun j q => (P j).value M q (gradedSpatialLabels q)
  let W := fun q => H q * ∏ j, U j q
  let F := fun j q => (L j).value M q (gradedSpatialLabels q)
  let μ := Measure.pi fun _ : J => orderedTorusTransferMeasure
  let d := min (M.spacing 0) (min (M.spacing 1) (M.spacing 2))
  have hd : 0<d := lt_min (M.spacing_pos _) (lt_min (M.spacing_pos _) (M.spacing_pos _))
  have hδ (i) : d ≤ M.spacing i := by fin_cases i <;> simp [d]
  have hH := graded_photon_graph_integrable c hν ha hd M.spacing hδ src dst u v b tree chord
  have hU (j) : Measurable (U j) := (P j).measurable_value M graded_labels_measurable
  have hW : Measurable W := hH.1.mul (Finset.measurable_prod _ (fun j _ => hU j))
  let B := fun j => ∏ i ∈ range (P j).length, M.mass⁻¹*(P j).vertices.cap M.symbol i
  have hB (j q) : ‖U j q‖ ≤ B j := (P j).uniform M q (gradedSpatialLabels q)
  have hW' : Integrable W μ := by
    apply (hH.2.norm.mul_const (∏ j,B j)).mono' hW.aestronglyMeasurable
    apply ae_of_all
    intro q
    rw [show ‖W q‖=‖H q‖*∏ j,‖U j q‖ by simp [W,norm_prod]]
    exact mul_le_mul_of_nonneg_left (prod_le_prod (fun _ _ => norm_nonneg _) (fun j _ => hB j q)) (norm_nonneg _)
  choose K hK hL using fun j => (L j).uniform M
  exact (wilson_joint_factors_measure (fun _ : C => gradedChargedMeasure) μ hW hW' (F := F)
    (fun j => (L j).measurable M graded_labels_measurable) (fun j q => (hL j q (gradedSpatialLabels q)).1)
    K (fun j q => (hL j q (gradedSpatialLabels q)).2)).1

end UV.SectorPlane
