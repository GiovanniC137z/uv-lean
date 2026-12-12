import UV.PairConservation

/-! Conservation and normalization of bare thermal pair diagrams.
All momenta are on the full reciprocal lattices. An external photon
has its own transverse unit polarization and its own measured curl. -/

noncomputable section
open Classical Real UV.SectorPlane Filter
open scoped Topology RealInnerProductSpace
namespace UV.ThermalPair.Smeared.Interaction.Cube
variable {n p : ℕ}

/-- Use the physical permutation order within each charged trace. -/
def physicalOrder (σ : PairPermutation n) :
    ((c : PairCycle σ) × Fin (pairCycleTail σ c + 2)) ≃ Fin n :=
  (Equiv.sigmaCongrRight (fun c => (finCongr ((pair_cycle_tail_add_two σ c).trans
    (pair_cyclic_chart_length σ c).symm)).trans (pairCyclicChart σ c))).trans
      (Equiv.sigmaFiberEquiv (UV.FermionWick.cycleClass σ.val))

/-- The original enumeration of a cycle was arbitrary. Insert the
successor order while preserving the given owners of every photon. -/
def orderedShape (D : PairGraphShape n p) : PairGraphShape n p :=
  (D.1,fun j => pairVertexChart D.1 ((physicalOrder D.1).symm (D.2.1 j)),D.2.2)

theorem physical_owner (D : PairGraphShape n p) (i : Fin p) :
    physicalOrder D.1 (pairGraphLocation (orderedShape D) i) = D.2.1 i := by
  change physicalOrder D.1 ((pairVertexChart D.1).symm (pairVertexChart D.1
    ((physicalOrder D.1).symm (D.2.1 i)))) = _
  simp

def Linked (D : PairGraphShape n p) : Prop :=
  Nonempty (PairCycle D.1) ∧ (pairGraphNetwork (orderedShape D)).Connected Finset.univ

def Proper (D : PairGraphShape n p) : Prop :=
  Linked D ∧ ∀ e, (pairGraphNetwork (orderedShape D)).Connected (Finset.univ.erase e)

abbrev LinkedShape (n p : ℕ) := {D : PairGraphShape n p // Linked D}
abbrev ProperShape (n p : ℕ) := {D : PairGraphShape n p // Proper D}

namespace LinkedShape
variable (D : LinkedShape n p)
abbrev network := pairGraphNetwork (orderedShape D.val)
abbrev marks := pairGraphMarks (orderedShape D.val)
abbrev External := (v : PairCycle D.val.1) → Fin (pairCycleTail D.val.1 v + 2) → Graph.Transfer
abbrev Reverse := (v : PairCycle D.val.1) → Fin (pairCycleTail D.val.1 v + 2) → Bool

def tree := (D.network.spanning_tree D.property.2).choose
theorem spanning : D.network.IsSpanningTree D.tree :=
  (D.network.spanning_tree D.property.2).choose_spec.2

def routed : PairRoutedShape n p := ⟨orderedShape D.val,D.tree⟩
def root : PairCycle D.val.1 := D.property.1.some

/-- No constraints on the dependence of the unit spin axes on internal
momenta, temperature, or the external transfers are needed. -/
structure Labels where
  ext : D.External
  balanced : ∑ v, ∑ i, ext v i = 0
  rev : D.Reverse
  axis : Graph.Flow D.network D.marks ext → Fin n → UnitVector ChargeSpatialMomentum
  left : Fin n → Fin 2
  right : Fin n → Fin 2
  adj : Fin n → Bool
  u : UnitVector ChargeSpatialMomentum
  v : UnitVector ChargeSpatialMomentum

variable (A : D.Labels)
abbrev States (A : D.Labels) := Graph.Flow D.network D.marks A.ext
def route : PairGraphVariables D.routed ≃ D.States A :=
  Graph.assignments D.network D.marks A.ext D.spanning D.root A.balanced

def labels : PairDiagramData D.routed where
  injection v := ∑ i,A.ext v i
  line := Graph.markedCycles D.network D.marks D.tree A.ext A.rev
  direction z := A.axis (D.route A z)
  spinLeft := A.left
  spinRight := A.right
  adjoint := A.adj
  currentLeft := A.u
  currentRight := A.v

def core (β L r u m : ℝ) (f : D.States A) : ℂ :=
  (∏ i, Graph.vertexEntry (A.adj i) (A.axis f i) (A.left i) (A.right i)) *
    Graph.Flow.product D.network D.marks A.ext (2*π/β) (2*π/L) r u m f A.rev

def proper (β L r u m : ℝ) (q : ChargeSpatialMomentum)
    (ε ε' : UnitVector ChargeSpatialMomentum) (f : D.States A) : ℂ :=
  ((Graph.externalCurl r q ε A.u * Graph.externalCurl r q ε' A.v : ℝ):ℂ) * D.core A β L r u m f

theorem reduction (β L r u m : ℝ) (z : PairGraphVariables D.routed) :
    D.core A β L r u m (D.route A z) = pairDiagramCore (D.labels A) β L r u m z := by
  exact congrArg ((∏ i, Graph.vertexEntry (A.adj i) (A.axis (D.route A z) i)
    (A.left i) (A.right i)) * ·) (Graph.flow_product D.network D.marks A.ext A.rev
      D.spanning D.root A.balanced (2*π/β) (2*π/L) r u m z)

theorem external_reduction (β L r u m : ℝ) (q : ChargeSpatialMomentum)
    (ε ε' : UnitVector ChargeSpatialMomentum) (z : PairGraphVariables D.routed) :
    D.proper A β L r u m q ε ε' (D.route A z) =
    pairDiagramProper (D.labels A) β L r u m q ε ε' z := by
  rw [proper,reduction]
  rfl

def normalization (β L : ℝ) : ℝ :=
  (β*L^3)^n * ((β*L^3)⁻¹)^(n+((wilsonWickPartnerLists p).get D.val.2.2).length) / (β*L^3)

theorem normalization_eq {β L : ℝ} (hb : 0 < β) (hl : 0 < L) :
    D.normalization β L = ((β*L^3)⁻¹)^(PairGraphLoopCount D.routed) := by
  have h := Graph.four_volume D.network D.spanning D.root n (B:=β*L^3) (by positivity)
  rw [Fintype.card_fin] at h
  exact h

theorem proper_sum (β L r u m : ℝ) (q : ChargeSpatialMomentum)
    (ε ε' : UnitVector ChargeSpatialMomentum) :
    (∑' f, D.proper A β L r u m q ε ε' f) =
    ∑' z, pairDiagramProper (D.labels A) β L r u m q ε ε' z := by
  rw [← (D.route A).tsum_eq (D.proper A β L r u m q ε ε')]
  simp_rw [external_reduction]

theorem absolute {β L r u m : ℝ} (hb : 0 < β) (hl : 0 < L) (hr : 0 < r) (hu : 0 < u) (hm : 0 < m) :
    Summable (fun f => ‖D.core A β L r u m f‖) := by
  obtain ⟨_,_,h⟩ := finite_pair_order_uniform_budget (fun _ : Unit => D.routed) (fun _ => 1) hl hb hr hu hm
  apply (D.route A).summable_iff.mp
  simpa only [Function.comp_def,reduction] using (h le_rfl le_rfl (fun _ => D.labels A)).1 ()

end LinkedShape


/-- The graph test for a proper photon coefficient is connectedness
after deleting *any* single internal photon edge. Each charged trace
already remains connected after a single charged-line cut. -/
def properSubsum {S : Type*} [Fintype S] (D : S → LinkedShape n p) (c : S → ℂ)
    (A : (i : S) → (D i).Labels)
    (β L r u m : ℝ) (q : ChargeSpatialMomentum)
    (ε ε' : UnitVector ChargeSpatialMomentum) :=
  ∑ i ∈ Finset.univ.filter (fun i => Proper (D i).val),
    (c i * ((D i).normalization β L : ℂ)) *
      ∑' f, (D i).proper (A i) β L r u m q ε ε' f

/-- Absolute convergence precedes topology selection, spin sums,
normalization or sums of symmetry factors. -/
theorem thermal_connected_graphs {S : Type*} [Fintype S] (D : S → LinkedShape n p) (c : S → ℂ)
    (A : (i : S) → (D i).Labels)
    {β L r u m : ℝ} (hb : 0 < β) (hl : 0 < L) (hr : 0 < r) (hu : 0 < u) (hm : 0 < m) :
    Summable (fun z : (i : S) × (D i).States (A i) =>
      ‖c z.1 * ((D z.1).normalization β L : ℂ) * (D z.1).core (A z.1) β L r u m z.2‖) := by
  refine (summable_sigma_of_nonneg (fun _ => norm_nonneg _)).mpr ⟨fun i => ?_, .of_finite⟩
  simp only [norm_mul]
  simpa only [norm_mul] using ((D i).absolute (A i) hb hl hr hu hm).mul_left
    ‖c i * ((D i).normalization β L : ℂ)‖

/-- The constant is uniform in **all** balanced spacetime transfers
(in particular all integer Matsubara transfers), on the full thermal
lattice, for every finite family of labelled diagrams. The order, the
loop orders and the polarization and spin multiplicities need not be
bounded independently of that family. -/
theorem thermal_proper_orders {S : Type*} [Fintype S] (D : S → LinkedShape n p) (c : S → ℂ)
    {L₀ β₀ r u m : ℝ} (hL₀ : 0<L₀) (hβ₀ : 0<β₀) (hr : 0<r) (hu : 0<u) (hm : 0<m) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {L β : ℝ}, L₀ ≤ L → β₀ ≤ β →
      ∀ (A : (i : S) → (D i).Labels) (q : ChargeSpatialMomentum)
        (ε ε' : UnitVector ChargeSpatialMomentum),
      ⟪q,ε.val⟫=0 → ⟪q,ε'.val⟫=0 →
      (∀ i, Summable (fun f => ‖(D i).proper (A i) β L r u m q ε ε' f‖)) ∧
      ‖properSubsum D c A β L r u m q ε ε'‖ ≤ K*‖q‖^2 := by
  obtain ⟨K,hk,h⟩ := finite_pair_order_uniform_budget (fun i => (D i).routed) c hL₀ hβ₀ hr hu hm
  refine ⟨K,hk,?_⟩
  intro L β hl hb A q ε ε' he he'
  have hbl := hβ₀.trans_le hb
  have hll := hL₀.trans_le hl
  have H := (h hl hb (fun i => (D i).labels (A i))).2.2 q ε ε' he he'
  constructor
  · intro i
    apply ((D i).route (A i)).summable_iff.mp
    simpa only [Function.comp_def,LinkedShape.external_reduction] using H.1 i
  apply (norm_sum_le _ _).trans
  apply (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => norm_nonneg _)).trans
  apply (Finset.sum_le_sum _).trans H.2
  intro i _
  rw [LinkedShape.proper_sum,LinkedShape.normalization_eq _ (hβ₀.trans_le hb) (hL₀.trans_le hl),
    norm_mul,norm_mul,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm (H.1 i)) (by positivity)

theorem thermal_joint_soft {S : Type*} [Fintype S] (D : S → LinkedShape n p) (c : S → ℂ)
    {L₀ β₀ r u m : ℝ} (hL₀ : 0<L₀) (hβ₀ : 0<β₀) (hr : 0<r) (hu : 0<u) (hm : 0<m)
    {Y : Type*} (l : Filter Y) (L β : Y → ℝ)
    (hl : ∀ᶠ y in l, L₀ ≤ L y) (hb : ∀ᶠ y in l, β₀ ≤ β y)
    (A : (y : Y) → (i : S) → (D i).Labels)
    (q : Y → ChargeSpatialMomentum) (ε ε' : Y → UnitVector ChargeSpatialMomentum)
    (he : ∀ y,⟪q y,(ε y).val⟫=0) (he' : ∀ y,⟪q y,(ε' y).val⟫=0) :
    (fun y => properSubsum D c (A y) (β y) (L y) r u m (q y) (ε y) (ε' y))
      =O[l] (fun y => ‖q y‖^2) := by
  obtain ⟨K,_,H⟩ := thermal_proper_orders D c hL₀ hβ₀ hr hu hm
  apply Asymptotics.IsBigO.of_bound K
  filter_upwards [hl,hb] with y hL hβ
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact (H hL hβ (A y) (q y) (ε y) (ε' y) (he y) (he' y)).2

end UV.ThermalPair.Smeared.Interaction.Cube
