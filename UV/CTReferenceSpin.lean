import UV.CTDepthContinuous
import UV.CTRootedDepth
import UV.SpinDepthMeasurable

/-! Stationary spinor graphs at fixed and shared geometric depth.
A single law integrates the full graph, with arbitrary fixed open
momenta and no smallness restriction on the real hopping strength. -/
noncomputable section
namespace UV.SectorPlane
open MeasureTheory
variable {P K : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [DecidableEq K]
    (S : SpinClifford) (speed : ℝ) {κ m : ℝ} (hκ : 0<κ) (hm : 0<m)
    (δ : Fin 3 → ℝ) (hs : ∀ i,0<δ i)
    {J C O : Type*} [Fintype J] [Fintype C] [Fintype O] {n : ℕ} {v₀ : ℝ}
    (c : GradedGaugeCutoff v₀)
    (src dst : Fin n → Option (Fin n)) (u v : J → Option (Fin n)) (b : Fin n → OrderedTorusTransfer)
    (tree : Fin n → GradedPhotonLine) (chord : J → GradedPhotonLine)
    (A : C → CTRootedSource (GradedChordSpace J) P K) (us : C → List P) (k : C → K)
    (B : O → CTRootedSource (GradedChordSpace J) P K) (e : O → CTExternal (Fin 4) (GradedChordSpace J) P K)

set_option maxHeartbeats 1200000 in
theorem reference_spin_uv (hv₀ : 0<v₀) (hA : ∀ i, (A i).straight) (hB : ∀ i, (B i).straight) :
    let D := spinDepthModel S speed hκ hm δ hs
    let F := ctDepthGraph c src dst u v b tree chord A us k B e D
    (∀ r, Integrable (F r) (ctDepthMeasure J C)) ∧
    (∃ (L : ℝ) (N : ℕ), 0 ≤ L ∧ ∀ r : CTDepth,
      (∫ z, ‖F r z‖ ∂ctDepthMeasure J C) ≤ L*r.val⁻¹^N) ∧
    ∀ (ν : Measure CTDepth) [IsFiniteMeasure ν],
      (∀ n : ℕ, Integrable (fun r => r.val⁻¹^n) ν) →
      Integrable (Function.uncurry F) (ν.prod (ctDepthMeasure J C)) := by
  intro D F
  have cost := ct_depth_graph_cost c src dst u v b tree chord A us k B e hv₀ D δ hs
    (fun _ => rfl) (fun i => (A i).depth_bound D (hA i) (us i) (k i)) hB
  refine ⟨cost.1,cost.2,?_⟩
  intro ν _ mom
  apply ct_shared_depth _ _ mom _ cost.1 cost.2
  have mp := photon_depth_measurable δ hs c hv₀ src dst u v b tree chord
  have ml (i) := spin_torus_measurable S speed hκ hm δ hs (A i) (hA i) (us i) (k i)
  have mg (j) := spin_open_measurable S speed hκ hm δ hs (B j) (hB j) (e j)
  let Z := GradedChordSpace J × (C → GradedChargedLoop)
  have p : Measurable (fun z : CTDepth × Z => (z.1,z.2.1)) :=
    measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  have l (i : C) : Measurable (fun z : CTDepth × Z => (z.1,z.2.1,z.2.2 i)) :=
    measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk
      ((measurable_pi_apply i).comp (measurable_snd.comp measurable_snd)))
  have mh := ((mp.comp p).mul (Finset.measurable_prod Finset.univ fun i _ => (mg i).comp p)).mul
    (Finset.measurable_prod Finset.univ fun i _ => (ml i).comp (l i))
  simp only [Function.comp_def] at mh
  exact mh

end UV.SectorPlane
