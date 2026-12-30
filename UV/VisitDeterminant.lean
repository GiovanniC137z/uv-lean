import UV.VisitHilbertSum
import UV.VisitBerezin

/-! Corrected finite-arrow visit-cycle proposition. Compare the precise
source in paper/corrected/visit-cycle.tex. The original counterexample
in ManuscriptReviewNovInfiniteArrows remains valid. -/
noncomputable section
namespace UV.VisitCycle
open Filter UV.ThermalPair.Duhamel
open scoped ComplexInnerProductSpace Topology
variable {V : Type*} {H : V → Type*} [∀ i, NormedAddCommGroup (H i)]
  [∀ i, InnerProductSpace ℂ (H i)] [∀ i, CompleteSpace (H i)]
  {X : Type*} {l : Filter X} {o : X} {r : ℝ} {w : Budget V}

variable [Fintype V] [DecidableEq V]

/-- All conclusions for a ready table. Quantification over the cutoffs is
inside the result. In particular no projection theorem, Fredholm existence
or open inverse formula is an assumption. -/
theorem Ready.simultaneous {A : Table H} (a : Ready w A r) (nn : 0 ≤ r)
    (h₂ : ‖jointHilbert A‖ ≤ r) :
    ∃ D : ℂ, D ≠ 0 ∧
      (∀ (I : V → Type*) (b : ∀ i, HilbertBasis (I i) ℂ (H i)) (s : List V), FullOrder s →
        AllOrdinary b A s ∧ charge b A s = D) ∧
      (∀ (X : Type*) (l : Filter X) (S : X → ∀ i, SectionSpace (H i)), Exhausts l S →
        Tendsto (fun x => bare A (S x)) l (𝓝 D) ∧
        (∀ u f, Tendsto (fun x => twoPoint (S x) A u f) l (𝓝 (readout f (green A u)))) ∧
        (∀ u f z, Tendsto (fun x => gaussian (S x) A u f z) l
          (𝓝 (D * (1 + z * readout f (green A u))))) ∧
        ∀ (i j : V) (f : H i →L[ℂ] ℂ) (u : H j),
          Tendsto (fun x => twoPoint (S x) A (Pi.single j u) (Pi.single i f)) l
            (𝓝 (f (solve (jointHilbert A) (WithLp.toLp 2 (Pi.single j u)) i)))) := by
  choose J c _ using fun k => exists_hilbertBasis ℂ (H k)
  let t : List V := Finset.univ.toList
  have ht : FullOrder t := ⟨Finset.nodup_toList _,Finset.toList_toFinset _⟩
  have fixed := (a.limit c spans_exhaust t ht).1
  refine ⟨charge c A t,fixed.2,fun I b s hs => ?_,fun X l S h => ?_⟩
  · exact ⟨(a.limit b spans_exhaust s hs).1.1,a.independent b s hs c t ht⟩
  · have d := (a.limit c h t ht).2.2
    have p (u f) := a.source_limit u f nn c t ht h
    refine ⟨d,p,fun u f z => ?_,source_block h a nn (h₂.trans_lt a.small)⟩
    exact (d.mul (tendsto_const_nhds.add ((p u f).const_mul z))).congr fun x =>
      ((a.derivative (S x) u f nn).2.1 z).symm

/-- The finite-arrow determinant proposition, for a finite directed
multigraph including parallel arrows and self-loops. The Hilbert spaces
are arbitrary, weights are real, and zero-weight arrows need only be bounded.
The test is on *simple* cycles of the original graph. Every pivot is a unit
with a nuclear perturbation and an ordinary determinant. Its product D is
independent of ordering, basis and independent strong finite sections.
The same sections give the normalized open source with arbitrary external
factors, tested on individual blocks or on the full product. -/
theorem finite_arrow_determinant {E : Type*} [Fintype E] (src dst : E → V)
    (T : ∀ e, H (src e) →L[ℂ] H (dst e)) (weight : E → ℝ)
    (rangeW : ∀ e, weight e ∈ Set.Icc (0:ℝ) 1)
    (arrows : ∀ e, Schatten (weight e) (T e))
    (cycles : ∀ {n}, ∀ W : Word src dst n, W.SimpleCycle → 1 ≤ W.weight weight)
    (chart : (∑ e, ‖T e‖) < 1) :
    let A := assemble src dst T
    let U := jointHilbert A
    ‖U‖ ≤ (∑ e, ‖T e‖) ∧ IsUnit (1-U) ∧
    (1-U) * solve U = 1 ∧ solve U * (1-U) = 1 ∧ ‖solve U‖ ≤ (1 - ∑ e, ‖T e‖)⁻¹ ∧
    (∀ S u f, gaussian S A u f 0 ≠ 0 ∧
      (∀ z, gaussian S A u f z = bare A S * (1 + z * twoPoint S A u f)) ∧
      HasDerivAt (fun z => gaussian S A u f z / gaussian S A u f 0) (twoPoint S A u f) 0) ∧
    ∃ D : ℂ, D ≠ 0 ∧
      (∀ (I : V → Type*) (b : ∀ i, HilbertBasis (I i) ℂ (H i)) (s : List V), FullOrder s →
        AllOrdinary b A s ∧ charge b A s = D) ∧
      (∀ (X : Type*) (l : Filter X) (S : X → ∀ i, SectionSpace (H i)), Exhausts l S →
        Tendsto (fun x => bare A (S x)) l (𝓝 D) ∧
        (∀ u f, Tendsto (fun x => twoPoint (S x) A u f) l (𝓝 (readout f (green A u)))) ∧
        (∀ u f z, Tendsto (fun x => gaussian (S x) A u f z) l
          (𝓝 (D * (1 + z * readout f (green A u))))) ∧
        ∀ (i j : V) (f : H i →L[ℂ] ℂ) (u : H j),
          Tendsto (fun x => twoPoint (S x) A (Pi.single j u) (Pi.single i f)) l
            (𝓝 (f (solve U (WithLp.toLp 2 (Pi.single j u)) i)))) := by
  intro A U
  obtain ⟨_,a⟩ := assembled_ready src dst T weight (fun e => (rangeW e).1) arrows cycles chart
  have h₂ : ‖U‖ ≤ ∑ e, ‖T e‖ := assembled_hilbert_le src dst T
  have nn := (norm_nonneg _).trans h₂
  have unit := isUnit_one_sub_of_norm_lt_one (x:=U) (h₂.trans_lt chart)
  exact ⟨h₂,unit,Ring.mul_inverse_cancel _ unit,Ring.inverse_mul_cancel _ unit,
    solve_bound chart h₂,fun S u f => a.derivative S u f nn,a.simultaneous nn h₂⟩

end UV.VisitCycle
