import UV.CTDepthIntegral
import UV.SpinDepthContinuous

/-! Joint dependence of the open and photon factors on the readout.
Continuity is only used in the depth direction, leaving discrete
and coincident momentum routings completely unrestricted. -/
noncomputable section
open Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexInnerProductSpace
namespace UV.SectorPlane

variable {P K : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [DecidableEq K]
    (S : SpinClifford) (speed : ℝ) {κ m : ℝ} (hκ : 0<κ) (hm : 0<m)
    (δ : Fin 3 → ℝ) (hs : ∀ i,0<δ i)

section Open
variable {Q : Type*} [MeasurableSpace Q] (U : CTRootedSource Q P K) (hU : U.straight)
  (e : CTExternal (Fin 4) Q P K)

include hU in
theorem spin_open_continuous (w : CTVariation P) (i : K) (s : Q) :
    let D := spinDepthModel S speed hκ hm δ hs
    Continuous (fun r => U.openDepthRoute D e w i r s) := by
  intro D
  let A := U.opened D
  have hg (l : K) : Continuous (fun r => (A r).green l s (e.root s)) :=
    spin_inverse_continuous S speed hκ hm δ hs 1 (e.root s + U.shift l s)
  unfold CTRootedSource.openDepthRoute
  induction w generalizing i with
  | root us =>
    simp only [CTShift.openRoute]
    exact (hg i).mul continuous_const
  | add _ _ ha hb =>
    simp only [CTShift.openRoute]
    exact (ha i).add (hb i)
  | neg _ ha =>
    simp only [CTShift.openRoute]
    exact (ha i).neg
  | insert a us w ih =>
    simp only [CTShift.openRoute]
    change Continuous (fun r => ∑ k ∈ Finset.univ.image (U.target i),
      (A r).green i s (e.root s) * ctJet (a::us) ((A r).D i k s (e.root s)) 0 *
        (A r).openRoute (e.ends.reducedPhase s) s (e.root s) w k e.column)
    exact continuous_finset_sum _ fun k _ =>
      ((hg i).mul (spin_operator_continuous S speed hκ hm δ hs U hU a us i k s (e.root s) 1)).mul (ih k)

include hU in
theorem spin_open_measurable :
    let D := spinDepthModel S speed hκ hm δ hs
    Measurable (fun z : CTDepth × Q => (U.action (D.M z.1).rooted).openRow e z.2) := by
  intro D
  let A := fun r => (U.action (D.M r).rooted).openRow e
  apply measurable_uncurry_of_continuous_of_measurable (u:=A) _ fun r =>
    ((U.action (D.M r).rooted).open_row_bound e).1
  intro q
  let L := (Matrix.toEuclideanCLM (n:=Fin 4) (𝕜:=ℂ)).toAlgEquiv.toLinearEquiv.toContinuousLinearEquiv
  have ht := spin_open_continuous S speed hκ hm δ hs U hU e (.mixed e.labels) e.row q
  exact continuous_const.inner ((L.continuous.comp ht).clm_apply continuous_const)
end Open

include hs in
theorem photon_depth_measurable {J : Type*} [Fintype J] {n : ℕ} {v₀ : ℝ}
    (c : GradedGaugeCutoff v₀) (hv : 0<v₀)
    (src dst : Fin n → Option (Fin n)) (u v : J → Option (Fin n)) (b : Fin n → OrderedTorusTransfer)
    (tree : Fin n → GradedPhotonLine) (chord : J → GradedPhotonLine) :
    Measurable (fun z : CTDepth × GradedChordSpace J =>
      gradedPhotonWord c δ z.1.val src dst u v b tree chord z.2) := by
  have cont (e : GradedPhotonLine) (x : OrderedTorusTransfer) :
      Continuous (fun r : CTDepth => e.value c δ r.val x) := by
    cases e <;> simp only [GradedPhotonLine.value,orderedTorusTransverse]
    all_goals by_cases h : x.1=0 <;> simp only [h,if_true,if_false] <;> fun_prop
  let d := min (δ 0) (min (δ 1) (δ 2))
  have hd : 0<d := lt_min (hs _) (lt_min (hs _) (hs _))
  have hd' (i) : d ≤ δ i := by fin_cases i <;> simp [d]
  apply measurable_uncurry_of_continuous_of_measurable
    (u:=fun r : CTDepth => gradedPhotonWord c δ r.val src dst u v b tree chord) _
    fun r => (graded_photon_graph_integrable c hv r.2.1 hd δ hd' src dst u v b tree chord).1
  intro q
  exact Complex.continuous_ofReal.comp
    ((continuous_finset_prod _ (fun i _ => cont (tree i) (orderedTorusTreeFlow src dst u v b q i))).mul
      (continuous_finset_prod _ fun j _ => cont (chord j) (q j)))

end UV.SectorPlane
