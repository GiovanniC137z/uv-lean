import UV.HeatLinkSoftDeterminant

/-! Photon-only sewing for the continuum mass-primitive determinant.
Source and target half-edges have opposite momenta, independent unit
polarizations and separate derivative slots, also for a self-loop.
A vertex chart may order its incident slots arbitrarily. -/

noncomputable section
open MeasureTheory Real Set UV.SectorPlane Filter Asymptotics
open scoped Topology
namespace UV.HeatLinkMarks
open Soft

abbrev HeatFiber {V I : Type} [Fintype I] [DecidableEq V] (f : I→V) (v : V) :=
  ↥(Finset.univ.filter fun i => f i = v)

abbrev HeatSlots {V E X : Type} [Fintype E] [Fintype X] [DecidableEq V]
    (src dst : E→V) (ext : X→V) (v : V) :=
  (HeatFiber src v ⊕ HeatFiber dst v) ⊕ HeatFiber ext v

/-- Chords, tree edges and a bijection to the derivative slots of every
complete relative negative log vertex. A positive-order vertex has at
least one incident slot. -/
structure HeatSewing (h t : ℕ) (V X : Type) [Fintype X] [DecidableEq V] where
  src : Fin h ⊕ Fin t → V
  dst : Fin h ⊕ Fin t → V
  ext : X → V
  r : V → ℕ
  positive : ∀ v, 0 < r v
  chart : ∀ v, Fin (r v) ≃ HeatSlots src dst ext v

namespace HeatSewing
variable {h t : ℕ} {V X : Type} [Fintype X] [DecidableEq V]

structure Tests (h t : ℕ) (X : Type) where
  left : Fin h ⊕ Fin t → UnitVector K
  right : Fin h ⊕ Fin t → UnitVector K
  external : X → UnitVector K

variable (G : HeatSewing h t V X)

def incident (v : V) (q : Fin h ⊕ Fin t → K) (p : X→K) :
    HeatSlots G.src G.dst G.ext v → K :=
  Sum.elim (Sum.elim (fun i => q i.val) (fun i => -q i.val)) (fun i => p i.val)

def polarizations (U : Tests h t X) (v : V) : Fin (G.r v) → UnitVector K :=
  (Sum.elim (Sum.elim (fun i : HeatFiber G.src v => U.left i.val)
    (fun i : HeatFiber G.dst v => U.right i.val)) (fun i : HeatFiber G.ext v => U.external i.val))
      ∘ G.chart v

def momenta (v : V) (q : Fin h ⊕ Fin t → K) (p : X→K) : Q (G.r v) :=
  G.incident v q p ∘ G.chart v

theorem leg_product (v : V) (a : ℝ) (q : Fin h ⊕ Fin t → K) (p : X→K) :
    (∏ i, softLeg a (G.momenta v q p i)) = vertexLegBudget a G.src G.dst G.ext q p v := by
  have hn (w : K) : softLeg a (-w) = softLeg a w := by simp [softLeg]
  have hh := (G.chart v).prod_comp (fun j => softLeg a (G.incident v q p j))
  rw [Fintype.prod_sum_type,Fintype.prod_sum_type] at hh
  refine hh.trans ?_
  simp only [incident,Sum.elim_inl,Sum.elim_inr,hn,vertexLegBudget]
  rw [Finset.prod_coe_sort _ (fun i => softLeg a (q i)),
    Finset.prod_coe_sort _ (fun i => softLeg a (q i)),
    Finset.prod_coe_sort _ (fun i => softLeg a (p i))]

def flow (tree : Fin t → (Fin h → K) → K) (z : Fin h → K) : Fin h ⊕ Fin t → K :=
  Sum.elim z (fun j => tree j z)

theorem measurable_momenta (v : V) (tree : Fin t → (Fin h → K) → K)
    (ht : ∀ j, Measurable (tree j)) (p : X→K) :
    Measurable (fun z => G.momenta v (flow tree z) p) := by
  have hq (e : Fin h ⊕ Fin t) : Measurable (fun z => flow tree z e) := by
    cases e with
    | inl i => exact measurable_pi_apply i
    | inr j => exact ht j
  apply measurable_pi_lambda
  intro i
  unfold momenta
  simp only [Function.comp_apply]
  rcases G.chart v i with (j|j)|j
  · exact hq j.val
  · exact (hq j.val).neg
  · exact measurable_const

def vertex (a m e : ℝ) (U : Tests h t X) (p : X→K) (tree : Fin t → (Fin h → K) → K)
    (v : V) (z : Fin h → K) : ℂ :=
  heatLogVertex a m e (G.polarizations U v) (G.momenta v (flow tree z) p)

theorem measurable_vertex {a m : ℝ} (ha : 0<a) (hm : 0<m) (e : ℝ)
    (U : Tests h t X) (p : X→K) (tree : Fin t → (Fin h → K) → K)
    (ht : ∀ j, Measurable (tree j)) (v : V) : Measurable (G.vertex a m e U p tree v) := by
  have hc : Measurable (fun _ : Fin h → K => G.polarizations U v) := measurable_const
  have H := (heatLogVertex_measurable (r:=G.r v) ha hm e).comp
    (hc.prodMk (G.measurable_momenta v tree ht p))
  exact H

theorem vertex_bounds {a m : ℝ} (ha : 0<a) (hm : 0<m) :
    ∃ C : V→ℝ, (∀ v, 0 ≤ C v) ∧ ∀ (e : ℝ) (U : Tests h t X) (p : X→K)
      (tree : Fin t → (Fin h → K) → K) z v,
      ‖G.vertex a m e U p tree v z‖ ≤ C v * |e|^(G.r v) *
        vertexLegBudget a G.src G.dst G.ext (flow tree z) p v := by
  choose C hC h using fun v => heatLogVertex_each_leg (G.positive v) ha hm
  refine ⟨C,hC,fun e U p tree z v => ?_⟩
  rw [← G.leg_product]
  exact h v e (G.polarizations U v) (G.momenta v (flow tree z) p)

variable [Fintype V]

def sewn (a m e : ℝ) (U : Tests h t X) (p : X→K) (tree : Fin t → (Fin h → K) → K)
    (z : Fin h → K) : ℂ :=
  (∏ i, (barePhoton (U.left i) (U.right i) (flow tree z i) : ℂ)) *
    ∏ v, G.vertex a m e U p tree v z

/-- The constants are independent of all polarizations, external momenta,
coupling, and the measurable tree routing. Both ends of each independently
integrated photon carry the determinant readout. -/
theorem determinant_graph_bound {a m : ℝ} (ha : 0<a) (hm : 0<m) :
    ∃ C : V→ℝ, (∀ v, 0 ≤ C v) ∧ ∀ (e : ℝ) (U : Tests h t X) (p : X→K)
      (tree : Fin t → (Fin h → K) → K), (∀ j, Measurable (tree j)) →
      Integrable (G.sewn a m e U p tree) ∧
      (∫ z, ‖G.sewn a m e U p tree z‖) ≤
        ((∏ v, C v * |e|^(G.r v)) * (∏ x, softLeg a (p x))) *
          (∫ k : K, exp (-(2*a*‖k‖)))^h := by
  obtain ⟨C,hC,H⟩ := G.vertex_bounds ha hm
  refine ⟨C,hC,fun e U p tree ht => ?_⟩
  have hc (v : V) : 0≤C v * |e|^(G.r v) := mul_nonneg (hC v) (by positivity)
  have hb := closed_graph_soft_sewing ha G.src G.dst G.ext U.left U.right p tree ht
    (G.vertex a m e U p tree) (G.measurable_vertex ha hm e U p tree ht)
    (fun v => C v * |e|^(G.r v)) hc (H e U p tree)
  exact hb

/-- This also covers tree maps depending on the external momentum and
polarizations chosen separately at each external momentum. -/
theorem determinant_two_point_bound (S : HeatSewing h t V (Fin 2))
    {a m : ℝ} (ha : 0<a) (hm : 0<m) (e : ℝ) :
    ∃ B : ℝ, ∀ (U : Tests h t (Fin 2)) (k : K) (tree : Fin t → (Fin h → K) → K),
      (∀ j, Measurable (tree j)) → ‖∫ z, S.sewn a m e U ![k,-k] tree z‖ ≤ B*‖k‖^2 := by
  obtain ⟨C,hC,H⟩ := S.vertex_bounds ha hm
  refine ⟨(∏ v, C v*|e|^(S.r v)) * (∫ q : K, exp (-(2*a*‖q‖)))^h,fun U k tree ht => ?_⟩
  have hc (v : V) : 0≤C v * |e|^(S.r v) := mul_nonneg (hC v) (by positivity)
  have hb := closed_two_point_quadratic ha S.src S.dst S.ext U.left U.right k tree ht
    (S.vertex a m e U ![k,-k] tree) (S.measurable_vertex ha hm e U ![k,-k] tree ht)
    (fun v => C v * |e|^(S.r v)) hc (H e U ![k,-k] tree)
  exact hb

/-- Each summand may have different numbers of vertices, chords, tree
edges and derivative slots. Weight includes signs, symmetry factors and
normalization conventions independent of the external momentum. -/
structure PairGraph where
  vertices : ℕ
  chords : ℕ
  trees : ℕ
  graph : HeatSewing chords trees (Fin vertices) (Fin 2)
  tests : K → Tests chords trees (Fin 2)
  routing : K → Fin trees → (Fin chords → K) → K
  measurable : ∀ k j, Measurable (routing k j)
  weight : ℂ

def PairGraph.amplitude (P : PairGraph) (a m e : ℝ) (k : K) : ℂ :=
  ∫ z, P.graph.sewn a m e (P.tests k) ![k,-k] (P.routing k) z

/-- In particular a finite electromagnetic order of amputated proper
two-point graphs is quadratic at the origin. -/
theorem determinant_order_quadratic {a m : ℝ} (ha : 0<a) (hm : 0<m) (e : ℝ)
    {ι : Type*} [Fintype ι] (P : ι→PairGraph) :
    (fun k => ∑ i, (P i).weight * (P i).amplitude a m e k) =O[𝓝 0] (fun k : K => ‖k‖^2) := by
  apply Asymptotics.IsBigO.sum
  intro i _
  apply Asymptotics.IsBigO.const_mul_left
  obtain ⟨B,hB⟩ := (P i).graph.determinant_two_point_bound ha hm e
  refine Asymptotics.isBigO_iff.mpr ⟨B,Eventually.of_forall fun k => ?_⟩
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact hB ((P i).tests k) k ((P i).routing k) ((P i).measurable k)

end HeatSewing
end UV.HeatLinkMarks
