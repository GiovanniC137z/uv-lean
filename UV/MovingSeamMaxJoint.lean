import UV.MovingSeamMaxPredict

/-! Disintegrate signed tests of the prefix and the next radius. Bounded tests here need no exceptional sets. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology InnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.MovingChargedDepth.Maximal

set_option maxHeartbeats 1300000

variable {s x y z v r R : ℝ}
open ProbabilityTheory
variable {Ω : Type} [MeasurableSpace Ω] {G : Grid Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {K : Kernel ℝ ℝ} [IsMarkovKernel K] {ρ : Measure ℝ} [IsProbabilityMeasure ρ]
    {i : ℕ} {φ σ : ℝ → ℝ}

def fromNow (K : Kernel ℝ ℝ) := K.comap (fun h : History => h 0) (measurable_pi_apply 0)

instance fromNow_prob : IsMarkovKernel (fromNow K) := by unfold fromNow; infer_instance

theorem Predicts.joint (h : Predicts G μ K i) :
    μ.map (fun p => (G.seq i p,G.atTime (i+1) p)) = μ.map (G.seq i) ⊗ₘ fromNow K := by
  apply Measure.ext_of_lintegral
  intro F hF
  have hm := hF.lintegral_kernel_prod_right' (κ:=fromNow K)
  rw [lintegral_map hF ((G.m i).prodMk (G.at_m (i+1))),Measure.lintegral_compProd hF,
    lintegral_map hm (G.m i)]
  exact h F hF

theorem Predicts.signed (h : Predicts G μ K i) {F : History × ℝ → ℝ} (hF : Small F) :
    (∫ p, F (G.seq i p,G.atTime (i+1) p) ∂μ) =
      ∫ p, ∫ y, F (G.seq i p,y) ∂K (G.atTime i p) ∂μ := by
  have hm := hF.m.stronglyMeasurable.integral_kernel_prod_right' (κ:=fromNow K)
  have hi := hF.integrable (μ.map (G.seq i) ⊗ₘ fromNow K)
  rw [←integral_map ((G.m i).prodMk (G.at_m (i+1))).aemeasurable hF.m.aestronglyMeasurable,
    h.joint,Measure.integral_compProd hi,integral_map (G.m i).aemeasurable hm.aestronglyMeasurable]
  rfl

omit [IsProbabilityMeasure μ] in
theorem mean_pair (hm : μ.map (G.atTime i) = ρ)
    {F : ℝ × ℝ → ℝ} (hF : Small F) :
    (∫ p, ∫ y, F (G.atTime i p,y) ∂K (G.atTime i p) ∂μ) =
      ∫ q, F q ∂ρ ⊗ₘ K := by
  have h := hF.m.stronglyMeasurable.integral_kernel_prod_right' (κ:=K)
  rw [Measure.integral_compProd (hF.integrable _),← hm,
    integral_map (G.at_m i).aemeasurable h.aestronglyMeasurable]

end UV.MovingChargedDepth.Maximal
