import UV.WilsonFiniteSourceCriteria

/-! From an individual contraction in the positional Wick expansion to
the graph amplitude which is summed in the two criteria. -/

noncomputable section
namespace UV.WilsonCharge.VisitGraph

open Classical Finset Set MeasureTheory UV.FurtherCurvatureShell UV.ExtendCurvaturePotential
open scoped ComplexConjugate

variable {n x t o : ℕ} {s : Fin 4 → ℕ} {r : Fin t → ℕ} {c : Fin o → ℕ}
variable (G : VisitGraph n x t o s r c)

def positionMark (p : Fin n → TorusMode) (h : Fin 4 → ℝ) (z : VisitSlot s r c → Torus) (a : Mark n x) :=
  segmentCharacter (G.labMode p a) (G.axis (G.owner a)) (G.signedLength h (G.owner a)) (z (G.owner a))

def wickTerm (D : TorusMode → Matrix (Fin 4) (Fin 4) ℂ) (p : Fin n → TorusMode)
    (h : Fin 4 → ℝ) (z : VisitSlot s r c → Torus) : ℂ :=
  (∏ i, G.bareEdge D p i * G.positionMark p h z (.inl i) * G.positionMark p h z (.inr (.inl i))) *
    ∏ i, G.positionMark p h z (.inr (.inr i))

private theorem wick_term_eq (D : TorusMode → Matrix (Fin 4) (Fin 4) ℂ) (p : Fin n → TorusMode)
    (h : Fin 4 → ℝ) (z : VisitSlot s r c → Torus) :
    G.wickTerm D p h z = (∏ v, ∏ a : G.incident v, segmentCharacter (G.labMode p a.val) (G.axis v)
      (G.signedLength h v) (z v)) * ∏ i, G.bareEdge D p i := by
  have group (v : VisitSlot s r c) : (∏ a : G.incident v, segmentCharacter (G.labMode p a.val) (G.axis v)
      (G.signedLength h v) (z v)) = ∏ a ∈ G.incident v, G.positionMark p h z a := by
    rw [Finset.prod_coe_sort (G.incident v) (fun a => segmentCharacter (G.labMode p a) (G.axis v) (G.signedLength h v) (z v))]
    exact prod_congr rfl fun a ha => by simp only [positionMark, (mem_filter.mp ha).2]
  simp_rw [group]
  rw [show (∏ v, ∏ a ∈ G.incident v, G.positionMark p h z a) = ∏ a, G.positionMark p h z a from
    prod_fiberwise univ G.owner _, Fintype.prod_sum_type, Fintype.prod_sum_type]
  simp only [wickTerm, prod_mul_distrib]
  ac_rfl

/-- Includes the original electric factor (-i)^p in the charged translation
phase. Repeated visits or marks are allowed. -/
theorem projected_wick_term (m w : ℝ) (a b : SpinLabel s r c) (D : TorusMode → Matrix (Fin 4) (Fin 4) ℂ)
    (p : Fin n → TorusMode) (k : Fin t → TorusMode) (l : (j : Fin 4) → Fin (s j) → TorusMode)
    (h : Fin 4 → ℝ) (degree : ℕ) :
    (∫ z : VisitSlot s r c → Torus,
      (markedHopPhase degree G.axis (G.colMode p k l) (G.signedLength h) *
        chargedProjection (G.rowMode p k l) (G.colMode p k l) z) * G.wickTerm D p h z
        ∂Measure.pi (fun _ => normalizedTorusVolume)) *
      (∏ v, finiteVisitSpin id m w h (a v,G.rowMode p k l v) (b v,G.colMode p k l v) (G.axis v,G.direction v)) =
      (-Complex.I)^degree *
      (∏ v, finiteVisitSpin id m w h (a v,G.rowMode p k l v) (b v,G.colMode p k l v) (G.axis v,G.direction v) *
        G.projectedHop p k l h v) * ∏ i, G.bareEdge D p i := by
  let inp := fun v => G.colMode p k l v
  let out := fun v => G.rowMode p k l v
  let shift := fun v => Complex.exp ((((inp v (G.axis v):ℝ) * G.signedLength h v : ℝ):ℂ)*Complex.I)
  let f := fun (v : VisitSlot s r c) z => conj (torusCharacter (out v - inp v) z) *
    ∏ a : G.incident v, segmentCharacter (G.labMode p a.val) (G.axis v) (G.signedLength h v) z
  have point (z : VisitSlot s r c → Torus) :
      (markedHopPhase degree G.axis (G.colMode p k l) (G.signedLength h) *
        chargedProjection (G.rowMode p k l) (G.colMode p k l) z) * G.wickTerm D p h z =
        ((∏ v, shift v) * (-Complex.I)^degree * (∏ i, G.bareEdge D p i)) * ∏ v, f v (z v) := by
    rw [G.wick_term_eq]
    simp only [chargedProjection, markedHopPhase, shift, f, inp, out, prod_mul_distrib]
    ring
  simp_rw [point]
  rw [integral_const_mul, integral_fintype_prod_eq_prod f]
  have hop (v : VisitSlot s r c) : G.projectedHop p k l h v = shift v * ∫ z, f v z ∂normalizedTorusVolume := rfl
  simp only [hop, prod_mul_distrib]
  ring

/-- The actual normal integral of the positional Feynman term, including its
bare covariance, spin factor, external probes and electric derivatives. -/
theorem source_graph_identity (u : ℝ → ℂ) (m w : ℝ) (a b : SpinLabel s r c)
    (D : TorusMode → Matrix (Fin 4) (Fin 4) ℂ) (C : ℂ) (p : Fin n → TorusMode)
    (k : Fin t → TorusMode) (l : (j : Fin 4) → Fin (s j) → TorusMode) (ok : G.Conserved p) :
    let V := VisitSlot s r c
    let degree := 2*n+x
    C * (∫ h : Fin 4 → ℝ, (∏ j, u (h j)) * ((∫ z : V → Torus,
      (markedHopPhase degree G.axis (G.colMode p k l) (G.signedLength h) *
        chargedProjection (G.rowMode p k l) (G.colMode p k l) z) * G.wickTerm D p h z
        ∂Measure.pi (fun _ => normalizedTorusVolume)) *
      ∏ v, finiteVisitSpin id m w h (a v,G.rowMode p k l v) (b v,G.colMode p k l v) (G.axis v,G.direction v))
        ∂Measure.pi (fun _ => volume)) = G.fullAmplitude u m w a b D (C * (-Complex.I)^degree) p k l := by
  dsimp only
  let degree := 2*n+x
  simp_rw [G.projected_wick_term m w a b D p k l _ (2*n+x)]
  rw [fullAmplitude, if_pos ok]
  let P := ∏ i, G.bareEdge D p i
  have fact (h : Fin 4 → ℝ) : (∏ j, u (h j)) * ((-Complex.I)^degree *
      (∏ v, finiteVisitSpin id m w h (a v,G.rowMode p k l v) (b v,G.colMode p k l v) (G.axis v,G.direction v) *
      G.projectedHop p k l h v) * P) = ((-Complex.I)^degree * P) * G.fullIntegrand u m w a b p k l h := by
    unfold fullIntegrand
    ring
  dsimp only [P, degree] at fact
  simp_rw [fact]
  rw [integral_const_mul]
  ring

end UV.WilsonCharge.VisitGraph
