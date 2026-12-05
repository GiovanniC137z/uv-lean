import UV.WilsonConnectedLog
import UV.WilsonRelativeVertices

/-! Source and logarithm multiplicities for the transverse Wilson expansion.
Vertices label charged polygons. External photon marks are distinguished.
All internal pairs, including self-pairs, are taken from the Gaussian Wick
recurrence. One-particle irreducibility deletes one internal photon at a time. -/
noncomputable section
namespace UV.WilsonReplica
open Finset Filter UV.SectorPlane SimpleGraph
open scoped Classical Topology RealInnerProductSpace

variable {V E : Type*} [Fintype V] (s t : E → V)

/-- Every occupied copy of Z−1 contains a nonempty union of connected
polygons. The color count uses the actual two ends of each propagator. -/
def occupiedCopies (q : ℕ) :=
  {f : {f : V → Fin q // ∀ e, f (s e) = f (t e)} // Function.Surjective f.val}

private def occupiedEquiv (q : ℕ) : occupiedCopies s t q ≃
    {f : (graph s t).ConnectedComponent → Fin q // Function.Surjective f} :=
  (survivingColors s t q).subtypeEquiv (fun f => by
    constructor
    · intro hf i
      obtain ⟨v,h⟩ := hf i
      exact ⟨(graph s t).connectedComponentMk v,h⟩
    · intro hf i
      obtain ⟨c,h⟩ := hf i
      obtain ⟨v,rfl⟩ := c.exists_rep
      exact ⟨v,h⟩)

/-- The power-series log of the normalized Wilson source gives this
literal signed sum of ordered nonempty independent copies. It is one on
connected contractions and zero on all disconnected ones. -/
theorem source_log_multiplier [Nonempty V] :
    (∑ j ∈ range (Fintype.card V), (-1:ℚ)^j/(j+1:ℚ) * Nat.card (occupiedCopies s t (j+1))) =
      if (graph s t).Connected then 1 else 0 := by
  let G := graph s t
  letI : Finite G.ConnectedComponent := Finite.of_surjective _ (fun c => c.exists_rep)
  letI := Fintype.ofFinite G.ConnectedComponent
  have he (q : ℕ) : Nat.card (occupiedCopies s t q) = ontoCount G.ConnectedComponent q :=
    Nat.card_congr (occupiedEquiv s t q)
  simp_rw [he]
  have hc : Fintype.card G.ConnectedComponent ≤ Fintype.card V :=
    Fintype.card_le_of_surjective G.connectedComponentMk (fun c => c.exists_rep)
  have hk : Fintype.card G.ConnectedComponent = 1 ↔ G.Connected := by
    rw [Fintype.card_eq_one_iff]
    constructor
    · rintro ⟨c,h⟩
      exact ⟨fun x y => ConnectedComponent.exact ((h _).trans (h _).symm)⟩
    · intro h
      letI := h.preconnected.subsingleton_connectedComponent
      exact ⟨G.connectedComponentMk (Classical.arbitrary V),fun _ => Subsingleton.elim _ _⟩
  rw [← show (if Fintype.card G.ConnectedComponent = 1 then (1:ℚ) else 0) =
      (if (graph s t).Connected then 1 else 0) by simp only [hk]; rfl,
    ← ordered_log_weight (A:=G.ConnectedComponent)]
  symm
  apply Finset.sum_subset (range_mono hc)
  intro j _ hj
  have hz : IsEmpty {f : G.ConnectedComponent → Fin (j+1) // Function.Surjective f} :=
    ⟨fun f => by have := Fintype.card_le_of_surjective f.val f.property
                 simp at this
                 simp at hj
                 omega⟩
  simp [ontoCount]

/-- Relative trace-log insertions in exp(−S) carry the ordered polygon
factor 1/v!; the p internal marks carry 1/p!. The two externally varied
fields carry no Taylor factorial. The integrated amplitude already includes
each λ^N/N. Each Wilson derivative supplies its factor of i. -/
def properWeight {p : ℕ} (x : WilsonWickChoice p) : ℂ :=
  (-1:ℂ)^(x.1.1.val+1) * Complex.I^(p+2) /
    ((x.1.1.val+1).factorial * (p.factorial:ℂ))

/-- At fixed order the proper part retains the connected Wick contractions
which survive every single internal photon deletion. All other positional
contractions have zero coefficient. -/
theorem proper_selection {p : ℕ} (x : WilsonWickChoice p) :
    ((if ∀ j, (x.without j).Connected then
      (∑ l ∈ range (Fintype.card (Option (Fin x.1.1.val))),
        (-1:ℚ)^l/(l+1:ℚ) * Nat.card (occupiedCopies x.src x.dst (l+1))) else 0) : ℚ) =
      if x.admitted then 1 else 0 := by
  rw [source_log_multiplier]
  simp only [WilsonWickChoice.admitted,graph]
  split_ifs <;> simp_all

/-- The complete labelled proper sum with the same Fourier routing and
unit polarizations as the charged source. The choice of overall action
sign or a finite external normalization multiplies the interaction
coefficient by its given scalar and leaves the tree coefficient one. -/
theorem proper_source_pole {ι : Type*} [Fintype ι] (p : ℕ) (scale : ℂ)
    {L : ℝ} (hL : 0 < L) (T : OSFourSpace →ₗᵢ[ℝ] WilsonBallSpace ι)
    (u v : UnitVector OSFourSpace) (huv : ⟪u.val,v.val⟫ = 0)
    (e : OSFourSpace → UnitVector OSFourSpace) (he : ∀ k ≠ 0, ⟪k,(e k).val⟫ = 0) :
    let F := fun k : OSFourSpace => ((‖k‖^2 * wilsonTransverseEntry (e k) (e k) k : ℝ) : ℂ) +
      ∑ i : WilsonWickTwoPoint p, scale * properWeight i.val *
        (wilsonWickDiagram i).amplitude L (1/4) T k (e k) (e k)
    Tendsto (fun k : OSFourSpace => F k / (‖k‖^2 : ℝ)) (𝓝[≠] 0)
      (𝓝 (1 + ∑ i : WilsonWickTwoPoint p, scale * properWeight i.val *
        (wilsonWickDiagram i).coefficient L (1/4) T u v)) ∧ Tendsto F (𝓝[≠] 0) (𝓝 0) :=
  wilson_wick_transverse_coefficient p _ hL (by norm_num) (by norm_num) T u v huv e he

end UV.WilsonReplica
