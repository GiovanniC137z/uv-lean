import UV.WilsonSmoothPhoton
import UV.WilsonSmoothLengths

/-! Both notions of order use one prescribed probability density on
each axis, and the same normalized duration shared by all vertices. -/
noncomputable section
namespace UV.WilsonCharge.Chart
open Finset MeasureTheory Set Filter UV.FurtherCurvatureShell UV.ExtendCurvaturePotential
open scoped ENNReal ContDiff Topology Matrix.Norms.L2Operator

def FixedVisits (d m w : ℝ) (u : Density) :=
  let μ := (normalizedReturn d).map Subtype.val
  let f := fun t => (u.f t : ℂ)
  ∀ {n x t o : ℕ} {s : Fin 4 → ℕ} {r : Fin t → ℕ} {c : Fin o → ℕ}
    (G : VisitGraph n x t o s r c) (a b : VisitGraph.SpinLabel s r c) (C : ℂ),
    (∫⁻ r in Ici (0:ℝ),G.graphSum f m w a b (wilsonVisitedMatrix r) C ∂μ)<⊤ ∧
    ∀ (weight : ℝ→ℂ) (B : ℝ), AEMeasurable weight (μ.restrict (Ici 0)) →
    (∀ r,0≤r → ‖weight r‖≤B) →
      (∀ v, Integrable (fun r => weight r * G.coefficientAt f m w a b (wilsonVisitedMatrix r) C v)
        (μ.restrict (Ici 0))) ∧
      Summable (fun v => ‖∫ r in Ici (0:ℝ),weight r * G.coefficientAt f m w a b (wilsonVisitedMatrix r) C v ∂μ‖)

theorem fixed_visits {d : ℝ} (hd : 0<d) (m w : ℝ) (u : Density) :
    FixedVisits d m w u := by
  unfold FixedVisits
  intro μ f n x t o s r c G a b C
  have smooth : ContDiff ℝ ∞ f := Complex.ofRealCLM.contDiff.comp u.smooth
  have supp : Function.support f ⊆ Icc (1:ℝ) 2 := fun _ h =>
    u.support (Complex.ofReal_ne_zero.mp h)
  have cost := normalized_visit_budget hd n
  exact ⟨G.integrated_graph_budget μ smooth supp m w a b C cost,
    fun weight B mw bd => G.averaged_coefficients μ smooth supp m w a b C weight B mw bd cost⟩

def ElectricOrders (d m w : ℝ) (u : Density) :=
  let ρ := fun _ : Fin 4 => u.f
  let Z := ElectricGraph.normalization m w ρ
  ∀ {ι : Type} [Fintype ι] (G : ι → ElectricGraph) (factor : ι → ℂ),
    let F := electricGraphTerm G factor m w d ρ
    0<Z ∧ Summable (fun z => ‖F z‖) ∧
    (∑' z,F z) =
      ∑ i,(factor i / (Z:ℂ)) •
        (∫ H : VisitDepth,∑' a,(G i).row m w ρ a H ∂normalizedReturn d) ∧
    ∀ (cut : ℕ → ((i : ι) × (G i).Routing) → ℂ) (B : ℝ),
      (∀ n z,‖cut n z‖≤B) → (∀ z,Tendsto (fun n => cut n z) atTop (𝓝 1)) →
      Tendsto (fun n => ∑' z,cut n z • F z) atTop (𝓝 (∑' z,F z))

theorem electric_orders {d m w : ℝ} (hd : 0<d) (hm : 0<m) (hw : 0≤w) (u : Density) :
    ElectricOrders d m w u := by
  unfold ElectricOrders
  intro ρ Z ι _ G factor
  exact wilson_electromagnetic_orders G factor hm hw hd ρ (fun _ => u.smooth)
    (fun _ => u.support) (fun _ => u.nonneg) (fun _ => u.positive)

end UV.WilsonCharge.Chart
