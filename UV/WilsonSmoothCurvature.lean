import UV.WilsonSmoothNormalization
import UV.WilsonSmoothOrders

/-! The two graph bounds and normalized derivative identity for the
specified represented curvature chart. The integral at zero electric
coupling includes the entire hopping determinant. -/
noncomputable section
namespace UV.WilsonCharge.Chart
open Finset MeasureTheory Set Filter UV.DiracArrow UV.FurtherCurvatureShell UV.ExtendCurvaturePotential
open scoped Topology

def Realizes (m w : ℝ) (L : Bare.Law) (W : Bare.Weight) :=
  ∀ᵐ y ∂L.μ, ∀ e : ℝ,
    (∀ (s : Finset TorusMode) (g : ℝ),
      let mode := fun i : s => i.val
      gamma5RowSubstitution (action mode m w g (Bare.h y) (links mode L y e)) =
        quadraticAction (s×Fin 4) (swapBlock (principalSection mode m w *
          (1 + insertions mode L y m w g e))) ∧
      weightAt mode L y m w g e=sampleWeight s m w g (Bare.h y) (preparedPhase e L.Z y)) ∧
    Tendsto (fun s : Finset TorusMode => weightAt (fun i : s => i.val) L y m w 1 e)
      atTop (𝓝 (W e y:ℂ))

theorem induced_graphs {d m w : ℝ} (hd : 0<d) (hm : 0<m) (hw : 0≤w) (u : Density) :
    FixedVisits d m w u ∧ ElectricOrders d m w u ∧
    ∃ (L : Bare.Law) (W : Bare.Weight) (S : Bare.Propagator),
      L.d=d ∧ L.η=u.law ∧ Realizes m w L W ∧ Bare.physical hm hw L W S ∧
      Bare.Agreement m w L W S ∧
      Bare.partition L W 0=u.mass⁻¹*ElectricGraph.normalization m w (fun _ => u.f) ∧
      ∀ e, Integrable (W e) L.μ ∧ 0<Bare.partition L W e := by
  obtain ⟨L,W,S,dep,len,p,agree⟩ := Bare.normalized_source_agreement hd hm hw u.law
  refine ⟨fixed_visits hd m w u,electric_orders hd hm hw u,L,W,S,dep,len,?_,p,agree,
    zero_partition p u len,?_⟩
  · exact (Bare.good L).mono fun y a e =>
      ⟨fun s g => ⟨substituted_action _ L y a hm hw g e,cutoff_eq L y a hm hw g e s⟩,
       limit_weight L y a p e⟩
  · intro e
    refine ⟨?_,agree.1 e⟩
    exact of_not_not fun err => (agree.1 e).ne' (integral_undef err)

end UV.WilsonCharge.Chart
