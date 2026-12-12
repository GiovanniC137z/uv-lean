import UV.HeatLinkLogBridge
import UV.HeatLinkSoftSewing

/-! From the polarized trace of the actual charged logarithm to the
sewn amplitudes. In the Ward argument the mass primitive supplied an
off-conservation extension. At conserved momenta cyclicity identifies
that extension with every choice of distinguished mark. -/
noncomputable section
open MeasureTheory Real Set Filter UV.SectorPlane Asymptotics
open scoped Classical Topology
namespace UV.HeatLinkMarks
open Soft
variable {r : ℕ} {a m : ℝ}

/-- Mixed charged negative log derivative. Choose a first variation i
of the logarithm, giving the trace of the marked source times the inverse.
The subset convolution takes the remaining labelled variations. -/
def polarizedLogVertex (a m e : ℝ) (i : Fin r) (u : Fin r → UnitVector K) (p : Q r) : ℂ :=
  ((e^r * ((2*π)^4)⁻¹ * ∏ j,exp (-(a*‖p j‖)) : ℝ):ℂ) * (-Log.logTrace i a u p m)

theorem polarizedLogVertex_eq (ha : 0<a) (hm : 0<m) (e : ℝ)
    (i : Fin r) (u : Fin r → UnitVector K) (p : Q r) (hp : (∑ j,p j)=0) :
    polarizedLogVertex a m e i u p = heatLogVertex a m e u p := by
  rw [polarizedLogVertex,Log.logTrace_eq_mass i ha hm u p hp]
  rfl

/-- The constant covers all choices of the first logarithmic variation,
all charges and all unit polarizations, hence the transverse ones. -/
theorem polarizedLogVertex_each_leg (hr : 0<r) (ha : 0<a) (hm : 0<m) :
    ∃ C : ℝ, 0≤C ∧ ∀ (e : ℝ) (i : Fin r) (u : Fin r → UnitVector K) (p : Q r),
      (∑ j,p j)=0 →
      ‖polarizedLogVertex a m e i u p‖ ≤ C*|e|^r * ∏ j,softLeg a (p j) := by
  obtain ⟨C,hC,H⟩ := heatLogVertex_each_leg hr ha hm
  refine ⟨C,hC,fun e i u p hp => ?_⟩
  rw [polarizedLogVertex_eq ha hm e i u p hp]
  exact H e u p

namespace HeatSewing
variable {h t : ℕ} {V X : Type} [Fintype X] [DecidableEq V] [Fintype V]
variable (G : HeatSewing h t V X)

/-- The incidence convention counts a self-loop twice with opposite
momenta. Conservation is exactly the support of the removed delta. -/
def Conserves (p : X → K) (tree : Fin t → (Fin h → K) → K) :=
  ∀ (z : Fin h → K) (v : V), (∑ j,G.momenta v (flow tree z) p j)=0

def polarizedSewn (a m e : ℝ) (U : Tests h t X) (p : X→K) (tree : Fin t → (Fin h → K) → K)
    (first : ∀ v,Fin (G.r v)) (z : Fin h → K) : ℂ :=
  (∏ i,(barePhoton (U.left i) (U.right i) (flow tree z i) : ℂ)) *
    ∏ v,polarizedLogVertex a m e (first v) (G.polarizations U v) (G.momenta v (flow tree z) p)

theorem polarizedSewn_eq (ha : 0<a) (hm : 0<m) (e : ℝ) (U : Tests h t X) (p : X→K)
    (tree : Fin t → (Fin h → K) → K) (first : ∀ v,Fin (G.r v)) (hc : G.Conserves p tree) :
    G.polarizedSewn a m e U p tree first = G.sewn a m e U p tree := by
  funext z
  unfold polarizedSewn sewn
  apply congrArg (_ * ·)
  exact Finset.prod_congr rfl fun v _ => polarizedLogVertex_eq ha hm e _ _ _ (hc z v)

theorem polarized_graph_bound (ha : 0<a) (hm : 0<m) :
    ∃ C : V→ℝ, (∀ v, 0 ≤ C v) ∧ ∀ (e : ℝ) (U : Tests h t X) (p : X→K)
      (tree : Fin t → (Fin h → K) → K) (first : ∀ v,Fin (G.r v)),
      (∀ j, Measurable (tree j)) → G.Conserves p tree →
      Integrable (G.polarizedSewn a m e U p tree first) ∧
      (∫ z, ‖G.polarizedSewn a m e U p tree first z‖) ≤
        ((∏ v, C v * |e|^(G.r v)) * (∏ x, softLeg a (p x))) *
          (∫ k : K, exp (-(2*a*‖k‖)))^h := by
  obtain ⟨C,hC,H⟩ := G.determinant_graph_bound ha hm
  refine ⟨C,hC,fun e U p tree first ht hc => ?_⟩
  rw [G.polarizedSewn_eq ha hm e U p tree first hc]
  exact H e U p tree ht

/-- Finite-order sum with a freely chosen logarithmic variation at each
vertex. Routed momenta include all exceptional zero modes. -/
theorem polarized_order_quadratic (ha : 0<a) (hm : 0<m) (e : ℝ)
    {ι : Type*} [Fintype ι] (P : ι → PairGraph) (first : ∀ i v,Fin ((P i).graph.r v))
    (hc : ∀ i k,(P i).graph.Conserves ![k,-k] ((P i).routing k)) :
    (fun k => ∑ i,(P i).weight *
      ∫ z,(P i).graph.polarizedSewn a m e ((P i).tests k) ![k,-k] ((P i).routing k) (first i) z)
        =O[𝓝 0] (fun k : K => ‖k‖^2) := by
  have he (i : ι) (k : K) := (P i).graph.polarizedSewn_eq ha hm e ((P i).tests k)
    ![k,-k] ((P i).routing k) (first i) (hc i k)
  simp_rw [he]
  exact determinant_order_quadratic ha hm e P

end HeatSewing
end UV.HeatLinkMarks
