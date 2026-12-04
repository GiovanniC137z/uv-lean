import UV.WilsonFiniteSourceGraph

/-! Identification of the positional Wilson integrals after a Wick pairing.
The graph carries the literal projected Wilson hop at each vertex. -/

noncomputable section
namespace UV.WilsonCharge.VisitGraph

open Classical Finset Set MeasureTheory UV.FurtherCurvatureShell UV.ExtendCurvaturePotential
open scoped ContDiff ENNReal

variable {n x t o : ℕ} {s : Fin 4 → ℕ} {r : Fin t → ℕ} {c : Fin o → ℕ}
variable (G : VisitGraph n x t o s r c)

def incident (v : VisitSlot s r c) := univ.filter (fun a : Mark n x => G.owner a = v)

theorem incident_transfer (p : Fin n → TorusMode) (v : VisitSlot s r c) :
    (∑ a : G.incident v, G.labMode p a.val) = G.transfer p v := by
  rw [sum_coe_sort, incident, sum_filter, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [owner, labMode, transfer, edgeFlow, sum_add_distrib]
  abel

def signedLength (h : Fin 4 → ℝ) (v : VisitSlot s r c) : ℝ := portSign (G.direction v) * h (G.axis v)

def projectedHop (p : Fin n → TorusMode) (k : Fin t → TorusMode)
    (l : (j : Fin 4) → Fin (s j) → TorusMode) (h : Fin 4 → ℝ) (v : VisitSlot s r c) : ℂ :=
  sampleHop (G.rowMode p k l v) (G.colMode p k l v) (G.axis v) (G.signedLength h v)
    (fun z => ∏ a : G.incident v, segmentCharacter (G.labMode p a.val) (G.axis v) (G.signedLength h v) z)

def segment (h : Fin 4 → ℝ) (p : Fin n → TorusMode) (a : Mark n x) : ℂ :=
  wilsonSegmentMark (G.axial p a) ((wilsonHopSign (G.direction (G.owner a)) : ℝ) * h (G.axis (G.owner a)))

private theorem portSign_eq (b : Bool) : portSign b = (wilsonHopSign b : ℝ) := by
  cases b <;> simp [portSign, wilsonHopSign]

private theorem hop_value {p : Fin n → TorusMode} (ok : G.Conserved p) (k : Fin t → TorusMode)
    (l : (j : Fin 4) → Fin (s j) → TorusMode) (h : Fin 4 → ℝ) (v : VisitSlot s r c) :
    G.projectedHop p k l h v =
      wilsonMarkCharacter (wilsonHopSign (G.direction v) * G.colMode p k l v (G.axis v)) (h (G.axis v)) *
        ∏ a ∈ G.incident v, G.segment h p a := by
  rw [projectedHop, sampleHop_segment_projection, G.incident_transfer, if_pos (G.local_transfer p ok k l v)]
  congr 1
  · simp only [signedLength, portSign_eq, wilsonMarkCharacter, Complex.ofReal_mul, Complex.ofReal_intCast, Int.cast_mul]
    ring_nf
  · rw [Finset.prod_coe_sort (G.incident v) (fun a => wilsonSegmentMark (G.labMode p a (G.axis v)) (G.signedLength h v))]
    apply prod_congr rfl
    intro a ha
    have own := (mem_filter.mp ha).2
    simp only [segment, axial, own, signedLength, portSign_eq]

private theorem phase_product (p : Fin n → TorusMode) (k : Fin t → TorusMode)
    (l : (j : Fin 4) → Fin (s j) → TorusMode) (h : Fin 4 → ℝ) :
    (∏ v, wilsonMarkCharacter (wilsonHopSign (G.direction v) * G.colMode p k l v (G.axis v)) (h (G.axis v))) =
      ∏ j, wilsonMarkCharacter (G.phaseAt p k l j) (h j) := by
  rw [← Finset.prod_fiberwise univ G.axis]
  apply prod_congr rfl
  intro j _
  rw [phaseAt, ← Finset.sum_filter]
  have replace : (∏ v ∈ univ.filter (fun v => G.axis v = j),
      wilsonMarkCharacter (wilsonHopSign (G.direction v) * G.colMode p k l v (G.axis v)) (h (G.axis v))) =
      ∏ v ∈ univ.filter (fun v => G.axis v = j),
      wilsonMarkCharacter (wilsonHopSign (G.direction v) * G.colMode p k l v j) (h j) :=
    prod_congr rfl fun v hv => by rw [(mem_filter.mp hv).2]
  rw [replace]
  simp only [wilsonMarkCharacter, Int.cast_sum, Finset.sum_mul, Complex.exp_sum]

/-- With the external endpoints fixed, multiplying the actual projected
hops of a conserved source word reproduces the common-history integrand.
External marks and both ends of each internal line are counted once. -/
theorem projected_history (u : ℝ → ℂ) (b : Fin 4 → ℕ) {p : Fin n → TorusMode}
    (ok : G.Conserved p) (k : Fin t → TorusMode) (l : (j : Fin 4) → Fin (s j) → TorusMode)
    (h : Fin 4 → ℝ) :
    (∏ j, u (h j) / (h j : ℂ) ^ b j) * (∏ v, G.projectedHop p k l h v) =
      G.historyIntegrand u b p k l h := by
  simp_rw [G.hop_value ok k l h]
  rw [prod_mul_distrib, G.phase_product, show (∏ v, ∏ a ∈ G.incident v, G.segment h p a) = ∏ a, G.segment h p a from
    prod_fiberwise univ G.owner (G.segment h p)]
  simp only [historyIntegrand, prod_mul_distrib, segment, mul_assoc]

end UV.WilsonCharge.VisitGraph
