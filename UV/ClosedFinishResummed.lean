import UV.ClosedFinishSeries

/-! Proposition seam-uv-resummed for the number-conserving comparison
in its vacuum-normalized Gauss-reduced time-ordered realization. -/
noncomputable section
namespace UV.SeamResummed
open UV.OpticalPairVolume UV.ClosedReturn UV.RevisionSpectrum UV.MarkedRoot.OrderedAction
open UV.NeutralTipMaxwell UV.SectorPlane UV.NeutralTipCharge
open MeasureTheory Real Set Filter ProbabilityTheory
open scoped RealInnerProductSpace ENNReal NNReal Topology Asymptotics

/-- At fixed hopping and positive duration the entire active exchange
series, with its own right Taylor polynomial and the stated logarithmic
coefficient. This theorem constructs the source and computes the
transfer from all orders. No kernel comparison, current identification
or equality with an odd series is a premise. -/
theorem seam_uv_resummed {T d κ g M : ℝ} (hT:0<T) (hd:0<d) (hk:0<κ)
    (chart:0 < |g| ∧ |g| < M) (Ms:ℝ) (μ : Vacuum) (vac:IsSlabVacuum μ) :
    let F := neutralComparison μ hT hd hk g M Ms
    let P := fun u : ℝ => ∑ k ∈ Finset.range 10, iteratedDerivWithin k F (Ici 0) 0 * u^k / (k.factorial:ℝ)
    let z := |g| * T
    let mass := exp (-(T*(M+Ms)))*sinh z
    let D := chordConstant κ (neutralTipValue^2)
    let c := exp (-(T*(M+Ms)))*D*z*cosh z/(Nat.factorial 9:ℝ)
    (∀ u,0≤u→Summable (fun h=>‖comparisonTerm μ hT hd hk g u h‖)) ∧
    F 0=mass ∧ (∀ u,0≤u→0≤F u ∧ F u≤mass) ∧ 0<c ∧
    Tendsto (fun u : ℝ => (F u-P u)/(u^10*log (1/u))) (𝓝[>] 0) (𝓝 c) ∧
    ((fun u => F u-P u) ~[𝓝[>] 0] fun u => c*(u^10*log (1/u))) := by
  intro F P z mass D c
  obtain ⟨prob,m,nn,⟨B,hB,bound⟩,tip⟩ := neutral_density_data
  letI := prob
  letI := neutral_reference_probability hT
  obtain ⟨zero,bd,lim,asym⟩ := physical_cubic_slab_charge hd hk chart hT m (fun r _=>nn r)
    hB bound tip (neutralReferenceLaw hT) (fun n => pathKernel hT hd hk (2*n+1))
    (fun n => marks_prepared hT hd hk (2*n+1)) F (comparison_full_transfer μ vac hT hd hk g M Ms)
  have h := actual_neutral_tip.1
  refine ⟨fun _ hu=>comparison_summable μ vac hT hd hk g hu,zero,bd,?_,lim,asym (pow_pos h 2)⟩
  have hg := chart.1
  dsimp only [c,D,z,chordConstant]
  positivity

end UV.SeamResummed
