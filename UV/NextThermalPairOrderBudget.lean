import UV.NextThermalPairFiniteGraphs

/-! Fixed-order finite sums of the classified pair-current diagrams. The
bound controls the sum of absolute values before any cancellation. Any
finite selection, including connected and photon-proper topologies, has
one common quadratic soft bound, uniform in box size and temperature. -/

noncomputable section
open Classical Real MeasureTheory UV.SectorPlane Filter
open scoped Topology RealInnerProductSpace

namespace UV.ThermalPair.Smeared.Interaction.Cube

abbrev PairRoutedShape (n p : ℕ) :=
  (D : PairGraphShape n p) × Finset (Fin ((wilsonWickPartnerLists p).get D.2.2).length)

abbrev PairGraphVariables {n p : ℕ} (D : PairRoutedShape n p) :=
  (MomentumNetwork.Chords D.2 → Graph.Transfer) × (PairCycle D.1.1 → Graph.Transfer)

abbrev PairGraphLoopCount {n p : ℕ} (D : PairRoutedShape n p) :=
  Fintype.card (MomentumNetwork.Chords D.2)+Fintype.card (PairCycle D.1.1)

/-- A physical spin/polarization assignment and the momentum routes for a
fixed shape. All labels are permitted to depend on internal transfers. -/
structure PairDiagramData {n p : ℕ} (D : PairRoutedShape n p) where
  injection : PairCycle D.1.1 → Graph.Transfer
  line : (MomentumNetwork.Chords D.2 → Graph.Transfer) →
    (c : PairCycle D.1.1) → Graph.Cycle (pairCycleTail D.1.1 c)
  direction : PairGraphVariables D → Fin n → UnitVector ChargeSpatialMomentum
  spinLeft : Fin n → Fin 2
  spinRight : Fin n → Fin 2
  adjoint : Fin n → Bool
  currentLeft : UnitVector ChargeSpatialMomentum
  currentRight : UnitVector ChargeSpatialMomentum

def pairDiagramCore {n p : ℕ} {D : PairRoutedShape n p} (A : PairDiagramData D)
    (β L r u m : ℝ) (z : PairGraphVariables D) : ℂ :=
  (∏ i,Graph.vertexEntry (A.adjoint i) (A.direction z i) (A.spinLeft i) (A.spinRight i))*
    Graph.amplitude (pairGraphNetwork D.1) D.2 A.injection A.line (2*π/β) (2*π/L) r u m z

def pairDiagramProper {n p : ℕ} {D : PairRoutedShape n p} (A : PairDiagramData D)
    (β L r u m : ℝ) (q : ChargeSpatialMomentum)
    (ε ε' : UnitVector ChargeSpatialMomentum) (z : PairGraphVariables D) : ℂ :=
  ((Graph.externalCurl r q ε A.currentLeft*Graph.externalCurl r q ε' A.currentRight : ℝ):ℂ)*
    pairDiagramCore A β L r u m z

private theorem pair_spin_bound (b : Bool) (v : UnitVector ChargeSpatialMomentum) (s t : Fin 2) :
    ‖Graph.vertexEntry b v s t‖≤sqrt 2 := by
  cases b <;> simpa [Graph.vertexEntry] using Graph.spin_entry v s t

theorem pair_diagram_core_bound {n p : ℕ} {D : PairRoutedShape n p} (A : PairDiagramData D)
    (β L r u m : ℝ) (z : PairGraphVariables D) :
    ‖pairDiagramCore A β L r u m z‖≤(sqrt 2)^n*
      ‖Graph.amplitude (pairGraphNetwork D.1) D.2 A.injection A.line (2*π/β) (2*π/L) r u m z‖ := by
  rw [pairDiagramCore,norm_mul,norm_prod]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  simpa using Finset.prod_le_prod (s := Finset.univ) (fun _ _ => norm_nonneg _)
    (fun i _ => pair_spin_bound (A.adjoint i) (A.direction z i) (A.spinLeft i) (A.spinRight i))

theorem pair_diagram_proper_bound {n p : ℕ} {D : PairRoutedShape n p} (A : PairDiagramData D)
    (β L u m : ℝ) {r : ℝ} (hr : 0≤r) (q : ChargeSpatialMomentum)
    (ε ε' : UnitVector ChargeSpatialMomentum) (he : ⟪q,ε.val⟫=0) (he' : ⟪q,ε'.val⟫=0)
    (z : PairGraphVariables D) :
    ‖pairDiagramProper A β L r u m q ε ε' z‖≤(‖q‖^2*(sqrt 2)^n)*
      ‖Graph.amplitude (pairGraphNetwork D.1) D.2 A.injection A.line (2*π/β) (2*π/L) r u m z‖ := by
  rw [pairDiagramProper,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_mul]
  have hb := mul_le_mul (Graph.externalCurl_bound hr q ε A.currentLeft he)
    (Graph.externalCurl_bound hr q ε' A.currentRight he') (abs_nonneg _) (norm_nonneg q)
  rw [←sq] at hb
  exact (mul_le_mul hb (pair_diagram_core_bound A β L r u m z) (norm_nonneg _)
    (sq_nonneg _)).trans_eq (by ring)

set_option maxHeartbeats 1200000 in
/-- A common bound for a complete finite set of diagrams, including its
absolute spin-resolved sum. No growth assumption on the order is used. -/
theorem finite_pair_order_uniform_budget {n p : ℕ} {S : Type*} [Fintype S]
    (D : S → PairRoutedShape n p) (c : S → ℂ)
    {L₀ β₀ r u m : ℝ} (hL₀ : 0<L₀) (hβ₀ : 0<β₀) (hr : 0<r) (hu : 0<u) (hm : 0<m) :
    ∃ K : ℝ,0≤K ∧ ∀ {L β : ℝ},L₀≤L → β₀≤β →
      ∀ (A : (i : S) → PairDiagramData (D i)),
        (∀ i,Summable (fun z => ‖pairDiagramCore (A i) β L r u m z‖)) ∧
        (∑ i,‖c i‖*((β*L^3)⁻¹)^(PairGraphLoopCount (D i))*
          (∑' z,‖pairDiagramCore (A i) β L r u m z‖))≤K ∧
        ∀ (q : ChargeSpatialMomentum) (ε ε' : UnitVector ChargeSpatialMomentum),
          ⟪q,ε.val⟫=0 → ⟪q,ε'.val⟫=0 →
          (∀ i,Summable (fun z => ‖pairDiagramProper (A i) β L r u m q ε ε' z‖)) ∧
          (∑ i,‖c i‖*((β*L^3)⁻¹)^(PairGraphLoopCount (D i))*
            (∑' z,‖pairDiagramProper (A i) β L r u m q ε ε' z‖))≤K*‖q‖^2 := by
  classical
  have budgets (i : S) := Graph.absolute_uniform_torus (pairGraphNetwork (D i).1) (D i).2
    (pairCycleTail (D i).1.1) hL₀ hβ₀ hr hu hm
  choose B hB HB using budgets
  let K := ∑ i,‖c i‖*(sqrt 2)^n*B i
  refine ⟨K,Finset.sum_nonneg (fun i _ =>
    mul_nonneg (mul_nonneg (norm_nonneg _) (by positivity)) (hB i)),?_⟩
  intro L β hL hβ A
  have hLp := hL₀.trans_le hL
  have hβp := hβ₀.trans_le hβ
  have base (i : S) := Graph.absolute (pairGraphNetwork (D i).1) (D i).2
    (A i).injection (A i).line (t := 2*π/β) (d := 2*π/L)
    (div_pos (by positivity) hβp) (div_pos (by positivity) hLp) hr hu hm
  have core (i : S) : Summable (fun z => ‖pairDiagramCore (A i) β L r u m z‖) :=
    ((base i).1.mul_left ((sqrt 2)^n)).of_nonneg_of_le (fun _ => norm_nonneg _)
      (pair_diagram_core_bound (A i) β L r u m)
  have coreVal (i : S) :
      ((β*L^3)⁻¹)^(PairGraphLoopCount (D i))*(∑' z,‖pairDiagramCore (A i) β L r u m z‖)≤
        (sqrt 2)^n*B i := by
    have hg := (core i).tsum_le_tsum (pair_diagram_core_bound (A i) β L r u m)
      ((base i).1.mul_left ((sqrt 2)^n))
    rw [tsum_mul_left] at hg
    apply (mul_le_mul_of_nonneg_left hg (by positivity)).trans
    calc
      _ = (sqrt 2)^n*(((β*L^3)⁻¹)^(PairGraphLoopCount (D i))*
        (∑' z,‖Graph.amplitude (pairGraphNetwork (D i).1) (D i).2 (A i).injection (A i).line
          (2*π/β) (2*π/L) r u m z‖)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (HB i hL hβ (A i).injection (A i).line) (by positivity)
  refine ⟨core,?_,?_⟩
  · unfold K
    apply Finset.sum_le_sum
    intro i _
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left (coreVal i) (norm_nonneg (c i))
  · intro q ε ε' he he'
    have prop (i : S) : Summable (fun z => ‖pairDiagramProper (A i) β L r u m q ε ε' z‖) :=
      ((base i).1.mul_left (‖q‖^2*(sqrt 2)^n)).of_nonneg_of_le (fun _ => norm_nonneg _)
        (pair_diagram_proper_bound (A i) β L u m hr.le q ε ε' he he')
    refine ⟨prop,?_⟩
    dsimp only [K]
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i _
    have hg := (prop i).tsum_le_tsum
      (pair_diagram_proper_bound (A i) β L u m hr.le q ε ε' he he')
      ((base i).1.mul_left (‖q‖^2*(sqrt 2)^n))
    rw [tsum_mul_left] at hg
    have hb := HB i hL hβ (A i).injection (A i).line
    apply (mul_le_mul_of_nonneg_left hg (by positivity)).trans
    calc
      _ = (‖c i‖*(sqrt 2)^n*‖q‖^2)*
        (((β*L^3)⁻¹)^(PairGraphLoopCount (D i))*
        (∑' z,‖Graph.amplitude (pairGraphNetwork (D i).1) (D i).2 (A i).injection (A i).line
          (2*π/β) (2*π/L) r u m z‖)) := by ring
      _ ≤ _ := by
        simpa only [mul_assoc,mul_left_comm,mul_comm] using
          mul_le_mul_of_nonneg_left hb (by positivity : 0≤‖c i‖*(sqrt 2)^n*‖q‖^2)

set_option maxHeartbeats 1000000 in
/-- The complete finite proper-diagram coefficient is O(k²), including
arbitrary simultaneous growing-box and cooling limits. The bound does
not use cancellations, continuity of routed labels, or a sum over orders. -/
theorem finite_pair_order_proper_isBigO {n p : ℕ} {S : Type*} [Fintype S]
    (D : S → PairRoutedShape n p) (c : S → ℂ)
    {L₀ β₀ r u m : ℝ} (hL₀ : 0<L₀) (hβ₀ : 0<β₀) (hr : 0<r) (hu : 0<u) (hm : 0<m)
    (L β : ChargeSpatialMomentum → ℝ)
    (hL : ∀ q,L₀≤L q) (hβ : ∀ q,β₀≤β q)
    (A : (q : ChargeSpatialMomentum) → (i : S) → PairDiagramData (D i))
    (ε ε' : ChargeSpatialMomentum → UnitVector ChargeSpatialMomentum)
    (he : ∀ q,⟪q,(ε q).val⟫=0) (he' : ∀ q,⟪q,(ε' q).val⟫=0) :
    (fun q => ∑ i,(c i*((((β q*L q^3)⁻¹)^(PairGraphLoopCount (D i)) : ℝ):ℂ))*
      ∑' z,pairDiagramProper (A q i) (β q) (L q) r u m q (ε q) (ε' q) z)
      =O[𝓝 0] (fun q : ChargeSpatialMomentum => ‖q‖^2) := by
  obtain ⟨K,_,H⟩ := finite_pair_order_uniform_budget D c hL₀ hβ₀ hr hu hm
  apply Asymptotics.IsBigO.of_bound K
  apply Filter.Eventually.of_forall
  intro q
  have hLp : 0<L q := hL₀.trans_le (hL q)
  have hβp : 0<β q := hβ₀.trans_le (hβ q)
  have h := (H (hL q) (hβ q) (A q)).2.2 q (ε q) (ε' q) (he q) (he' q)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  apply (norm_sum_le _ _).trans
  apply (Finset.sum_le_sum (fun i _ => ?_)).trans h.2
  rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm (h.1 i)) (by positivity)

end UV.ThermalPair.Smeared.Interaction.Cube
