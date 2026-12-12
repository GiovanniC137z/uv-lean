import UV.CTDepthOpen
import UV.CTPhotonDepth

/-! Common-depth graph estimate. At each depth all independent loop
variables are integrated jointly. The order of the final inverse moment
is determined before taking the shared depth average. -/
noncomputable section
open MeasureTheory Matrix Filter
open scoped Matrix.Norms.L2Operator ContDiff Topology ComplexInnerProductSpace

namespace UV.SectorPlane
variable {Q P ι K : Type*} [MeasurableSpace Q] [NormedAddCommGroup P] [NormedSpace ℝ P]
  [Fintype ι] [DecidableEq ι] [DecidableEq K]
local notation "Mat" => Matrix ι ι ℂ

open Finset
variable {J C O : Type*} [Fintype J] [Fintype C] [Fintype O] {n : ℕ} {v₀ : ℝ}
    (c : GradedGaugeCutoff v₀)
    (src dst : Fin n → Option (Fin n)) (u v : J → Option (Fin n)) (b : Fin n → OrderedTorusTransfer)
    (tree : Fin n → GradedPhotonLine) (chord : J → GradedPhotonLine)
    (A : C → CTRootedSource (GradedChordSpace J) P K) (us : C → List P) (k : C → K)
    (B : O → CTRootedSource (GradedChordSpace J) P K) (e : O → CTExternal ι (GradedChordSpace J) P K)

def ctDepthGraph (D : CTDepthModel ι) (r : CTDepth) :=
  ctTorusGraph (D.M r) c r.val src dst u v b tree chord
    (fun i => (A i).action (D.M r).rooted) us k
    (fun i => ((B i).action (D.M r).rooted).openRow (e i))

abbrev ctDepthMeasure (J C : Type*) [Fintype J] [Fintype C] :=
  (Measure.pi fun _ : J => orderedTorusTransferMeasure).prod
    (Measure.pi fun _ : C => gradedChargedMeasure)

set_option maxHeartbeats 650000 in
theorem ct_depth_graph_cost [Nonempty ι] (hv : 0<v₀)
    (D : CTDepthModel ι) (δ : Fin 3 → ℝ) (hs : ∀ i,0<δ i) (hδ : ∀ r, (D.M r).spacing=δ)
    (hA : ∀ i, CTBudget (fun r q =>
      ∫ x, ‖((A i).action (D.M r).rooted).torusCoefficient (us i) (k i) q x‖ ∂gradedChargedMeasure))
    (hB : ∀ i, (B i).straight) :
    let F := ctDepthGraph c src dst u v b tree chord A us k B e D
    (∀ r, Integrable (F r) (ctDepthMeasure J C)) ∧
    CTCost (fun r => ∫ z, ‖F r z‖ ∂ctDepthMeasure J C) := by
  intro F
  let μ := Measure.pi fun _ : J => orderedTorusTransferMeasure
  let H := fun (r : CTDepth) => gradedPhotonWord c δ r.val src dst u v b tree chord
  let d := min (δ 0) (min (δ 1) (δ 2))
  have hd : 0<d := lt_min (hs _) (lt_min (hs _) (hs _))
  have hd' (i) : d ≤ δ i := by fin_cases i <;> simp [d]
  let G := fun j (r : CTDepth) => ((B j).action (D.M r).rooted).openRow (e j)
  let L := fun i (r : CTDepth) => ((A i).action (D.M r).rooted).torusCoefficient (us i) (k i)
  have hg (i r) : CTBound (G i r) := CTAction.open_row_bound _ _
  choose P₁ c₁ n₁ b₁ using fun i => (hA i).cap
  choose P₂ c₂ n₂ b₂ using fun i => ((B i).open_budget D (e i) (hB i)).cap
  have qH := ct_photon_word_cost c hv hd hd' src dst u v b tree chord
  have q₁ := CTCost.prod univ c₁ n₁
  have q₂ := CTCost.prod univ c₂ n₂
  let f := fun r => ∫ q, ‖H r q‖ ∂μ
  have nf (r) : 0 ≤ f r := integral_nonneg fun _ => norm_nonneg _
  have np₁ (r) : 0 ≤ ∏ i, P₁ i r := prod_nonneg fun i _ => n₁ i r
  have np₂ (r) : 0 ≤ ∏ i, P₂ i r := prod_nonneg fun i _ => n₂ i r
  refine ⟨fun r => ct_torus_graph_absolute (D.M r) c hv r.2.1 src dst u v b tree chord
    _ us k (fun i => G i r) (fun i => hg i r),?_⟩
  refine ((qH.mul q₂ nf np₂).mul q₁ (fun r => mul_nonneg (nf r) (np₂ r)) np₁).mono ?_
  intro r
  have ph := graded_photon_graph_integrable c hv r.2.1 hd δ hd' src dst u v b tree chord
  let W := fun q => H r q * ∏ i, G i r q
  have mw : Measurable W := ph.1.mul (Finset.measurable_prod _ fun i _ => (hg i r).1)
  have dom (q) : ‖W q‖ ≤ ‖H r q‖ * ∏ i, P₂ i r := by
    rw [show ‖W q‖ = ‖H r q‖ * ∏ i, ‖G i r q‖ by simp [W,norm_prod]]
    exact mul_le_mul_of_nonneg_left (prod_le_prod (fun _ _ => norm_nonneg _) (fun i _ => b₂ i r q))
      (norm_nonneg _)
  have iw : Integrable W μ := (ph.2.norm.mul_const _).mono' mw.aestronglyMeasurable
    (.of_forall dom)
  have cw : (∫ q, ‖W q‖ ∂μ) ≤ f r * ∏ i, P₂ i r :=
    (integral_mono iw.norm (ph.2.norm.mul_const _) dom).trans_eq (integral_mul_const _ _)
  have l (i) := ((A i).action (D.M r).rooted).torus_bounds (us i) (k i)
  have h := UV.wilson_joint_factors_measure (fun _ : C => gradedChargedMeasure) μ mw iw
    (F:=fun i => L i r) (fun i => (l i).1) (fun i q => ((l i).2.choose_spec q).1)
    (fun i => P₁ i r) (fun i => b₁ i r)
  change (∫ z, ‖F r z‖ ∂ctDepthMeasure J C) ≤ _
  unfold F ctDepthGraph ctTorusGraph
  rw [hδ r]
  exact h.2.trans (mul_le_mul_of_nonneg_right cw (np₁ r))

theorem ct_shared_depth {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
    (ν : Measure CTDepth) [IsFiniteMeasure ν]
    (mom : ∀ n : ℕ, Integrable (fun r => r.val⁻¹^n) ν)
    {F : CTDepth → X → ℂ} (meas : Measurable (Function.uncurry F))
    (fixed : ∀ r, Integrable (F r) μ) (cost : CTCost (fun r => ∫ x, ‖F r x‖ ∂μ)) :
    Integrable (Function.uncurry F) (ν.prod μ) := by
  obtain ⟨C,n,_,bd⟩ := cost
  apply (integrable_prod_iff meas.aestronglyMeasurable).mpr
  refine ⟨.of_forall fixed,?_⟩
  apply ((mom n).const_mul C).mono' meas.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
  refine .of_forall fun r => ?_
  rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  exact bd r

end UV.SectorPlane
