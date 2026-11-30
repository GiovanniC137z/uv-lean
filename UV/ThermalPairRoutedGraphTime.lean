import UV.ThermalPairRoutedCircle
import UV.ThermalPairGraphWick

/-! Reassemble the time integrals of independent charged cycles against
the photon lines of the same conserved routing. -/
noncomputable section
namespace UV.ThermalPair.Graph
open Real MeasureTheory UV.SectorPlane

theorem complex_assignment_sum {V X : Type*} [Fintype V] [Countable X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (f : V → X → ℂ) (h : ∀ v, Summable (fun x => ‖f v x‖)) :
    Summable (fun z : V → X => ‖∏ v,f v (z v)‖) ∧
      (∑' z : V → X, ∏ v,f v (z v)) = ∏ v, ∑' x,f v x := by
  classical
  have row (v) : Integrable (f v) Measure.count := integrable_count_iff.mpr (h v)
  have count : Measure.pi (fun _ : V => (Measure.count : Measure X)) = Measure.count := by
    apply Measure.ext_of_singleton
    intro z
    rw [←Set.univ_pi_singleton z,Measure.pi_pi,Set.univ_pi_singleton]
    simp
  have joint := Integrable.fintype_prod row
  rw [count] at joint
  refine ⟨integrable_count_iff.mp joint,?_⟩
  calc
    _ = ∫ z : V → X, (∏ v,f v (z v)) ∂Measure.count := by
      simpa [Measure.real] using (integral_countable' joint).symm
    _ = _ := by
      rw [←count,integral_fintype_prod_eq_prod]
      apply Finset.prod_congr rfl
      intro v _
      simpa [Measure.real] using integral_countable' (row v)

def markedRoute {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E] (G : MomentumNetwork V E)
    {N : V → ℕ} (M : MomentumMarks G (fun v => N v+2)) (T : Finset E)
    (x : (v : V) → Fin (N v+2) → Transfer) (rev : (v : V) → Fin (N v+2) → Bool)
    (spin : (v : V) → Fin (N v+2) → Fin 4) (c : MomentumNetwork.Chords T → Transfer)
    (v : V) (i : Fin (N v+2)) : ChargedRoute :=
  let q := G.route T (fun w => ∑ j,x w j) c
  let shift := M.translation G q x v i.castSucc
  ⟨if rev v i then -shift else shift,rev v i,spin v i⟩

private theorem marked_route_cycle {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E] (G : MomentumNetwork V E)
    {N : V → ℕ} (M : MomentumMarks G (fun v => N v+2)) (T : Finset E)
    (x : (v : V) → Fin (N v+2) → Transfer) (rev : (v : V) → Fin (N v+2) → Bool)
    (spin : (v : V) → Fin (N v+2) → Fin 4) (c : MomentumNetwork.Chords T → Transfer) (v : V) :
    let l := markedRoute G M T x rev spin c v
    routeCycle (l 0) (l 1) (fun j : Fin (N v) => l ⟨j.val+2,by omega⟩) = markedCycles G M T x rev c v := by
  intro l
  let q := G.route T (fun w => ∑ j,x w j) c
  let shift (i : Fin (N v+2)) := M.translation G q x v i.castSucc
  have e (i) : (l i).relabel = if rev v i then Relabel.signed (-(shift i)) true else Relabel.signed (shift i) false := by
    cases h : rev v i <;> simp only [l,markedRoute,ChargedRoute.relabel,h,if_true,Bool.false_eq_true,if_false,q,shift]
  change Cycle.mk _ _ _ = Cycle.mk _ _ _
  congr 1
  · exact e 0
  · exact e 1
  · exact funext fun j => e ⟨j.val+2,by omega⟩

/-- For a prescribed marked contraction, sum each free charged thermal
time cycle in space and then sum over all independent photon chord
momenta. The result is the absolute graph sum with one inverse β per
charged line, including every dependent photon tree factor. -/
theorem marked_graph_time_sum {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]
    {β d r u m : ℝ} [hb : Fact (0<β)] (hd : 0<d) (hr : 0<r) (hu : 0<u) (hm : 0<m)
    (G : MomentumNetwork V E) {N : V → ℕ} (M : MomentumMarks G (fun v => N v+2)) (T : Finset E)
    (x : (v : V) → Fin (N v+2) → Transfer) (rev : (v : V) → Fin (N v+2) → Bool)
    (spin : (v : V) → Fin (N v+2) → Fin 4) :
    let t := 2*π/β
    let b := fun v => ∑ i,x v i
    let L := markedCycles G M T x rev
    let B (v : V) := (β:ℂ)⁻¹^(N v+2)
    let P (c : MomentumNetwork.Chords T → Transfer) : ℂ :=
      ((∏ e : (↥T),magneticLine t d r (G.route T b c e.val)) *
        (∏ j : MomentumNetwork.Chords T,magneticLine t d r (c j)) : ℝ)
    let time (c : MomentumNetwork.Chords T → Transfer) (v : V) :=
      let l := markedRoute G M T x rev spin c v
      chargedCycleTime (β:=β) (l 0) (l 1) (fun j : Fin (N v) => l ⟨j.val+2,by omega⟩) d u m
    let A := amplitude G T b L t d r u m
    Summable (fun c => ‖P c * ∏ v, ∑' p,time c v p‖) ∧
      (∑' c, P c * ∏ v, ∑' p,time c v p) = (∏ v,B v) * ∑' z,A z := by
  classical
  intro t b L B P time A
  have ht : 0<t := div_pos (by positivity) hb.out
  let F (c : MomentumNetwork.Chords T → Transfer) (v : V) (w : Transfer) := B v * (L c v).word t d u m w
  have cycles (c : MomentumNetwork.Chords T → Transfer) (v : V) :
      Summable (fun w => ‖F c v w‖) ∧ (∑' p,time c v p) = ∑' w,F c v w := by
    let l := markedRoute G M T x rev spin c v
    have e := charged_cycle_spacetime (β:=β) hd hu hm (l 0) (l 1) (fun j : Fin (N v) => l ⟨j.val+2,by omega⟩)
    have eq := marked_route_cycle G M T x rev spin c v
    dsimp only at e eq
    rw [eq] at e
    exact ⟨e.1,e.2.2⟩
  let C := ∏ v,B v
  have joint : Summable (fun z => ‖C*A z‖) := by
    simp only [norm_mul]
    exact ((absolute G T b L ht hd hr hu hm).1).mul_left _
  have inner (c : MomentumNetwork.Chords T → Transfer) :
      (∑' z : V → Transfer, C*A (c,z)) = P c * ∏ v, ∑' p,time c v p := by
    have rows (z : V → Transfer) : C*A (c,z) = P c * ∏ v, F c v (z v) := by
      change C*(P c * _) = _
      simp only [C,F,Finset.prod_mul_distrib]
      ring
    simp_rw [rows]
    rw [tsum_mul_left,(complex_assignment_sum (F c) (fun v => (cycles c v).1)).2]
    simp_rw [(cycles c _).2]
  have s := (summable_prod_of_nonneg (fun z => norm_nonneg (C*A z))).mp joint
  refine ⟨s.2.of_nonneg_of_le (fun _ => norm_nonneg _) (fun c => ?_),?_⟩
  · rw [←inner]
    exact norm_tsum_le_tsum_norm (s.1 c)
  · simp_rw [←inner]
    rw [←joint.of_norm.tsum_prod,tsum_mul_left]

end UV.ThermalPair.Graph
