import UV.ThermalDuhamelExpansion
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Logic.Equiv.Fin.Rotate

/-! Absolute convergence is used to pass the full diagonal sum through
the Bochner coefficient integral. The trace bound is paid by the longest
gap, using the basis of the heat operator in that gap. -/

noncomputable section
namespace UV.ThermalPair.Duhamel
open Set MeasureTheory Real
open scoped ComplexInnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Absolute diagonal domination commutes the trace with a Bochner integral
and gives an integral bound on the absolute diagonal of the result. -/
theorem diagonalTrace_integral {X κ : Type*} [MeasurableSpace X] {μ : Measure X}
    [Countable κ] (a : HilbertBasis κ ℂ H) {F : X → Op H} {B : X → ℝ}
    (hF : Integrable F μ) (hB : Integrable B μ)
    (h : ∀ᵐ t ∂μ, Summable (fun i => ‖⟪a i,F t (a i)⟫‖) ∧
      (∑' i, ‖⟪a i,F t (a i)⟫‖)≤B t) :
    Summable (fun i => ‖⟪a i,(∫ t, F t ∂μ) (a i)⟫‖) ∧
      diagonalTrace a (∫ t, F t ∂μ) = (∫ t, diagonalTrace a (F t) ∂μ) ∧
      (∑' i, ‖⟪a i,(∫ t, F t ∂μ) (a i)⟫‖) ≤ ∫ t, B t ∂μ := by
  let L (i : κ) := (innerSL ℂ (a i)).comp (ContinuousLinearMap.apply ℂ H (a i))
  let f (i : κ) (t : X) := L i (F t)
  have hi (i : κ) : Integrable (f i) μ := (L i).integrable_comp hF
  have entry (i : κ) : (∫ t, f i t ∂μ) = ⟪a i,(∫ t, F t ∂μ) (a i)⟫ :=
    (L i).integral_comp_comm hF
  have bound (S : Finset κ) : (∑ i ∈ S, ∫ t, ‖f i t‖ ∂μ) ≤ ∫ t, B t ∂μ := by
    rw [←integral_finset_sum S (fun i _ => (hi i).norm)]
    apply integral_mono_ae (integrable_finset_sum S (fun i _ => (hi i).norm)) hB
    filter_upwards [h] with t ht
    exact (ht.1.sum_le_tsum S (fun _ _ => norm_nonneg _)).trans ht.2
  have hs : Summable (fun i => ∫ t, ‖f i t‖ ∂μ) :=
    summable_of_sum_le (fun _ => integral_nonneg (fun _ => norm_nonneg _)) bound
  have le (i : κ) : ‖⟪a i,(∫ t, F t ∂μ) (a i)⟫‖ ≤ ∫ t, ‖f i t‖ ∂μ := by
    rw [←entry]
    exact norm_integral_le_integral_norm _
  have hsum := hs.of_nonneg_of_le (fun i => norm_nonneg _) le
  refine ⟨hsum,?_,(hsum.tsum_le_tsum le hs).trans (hs.tsum_le_of_sum_le bound)⟩
  change (∑' i, ⟪a i,(∫ t, F t ∂μ) (a i)⟫) = ∫ t, (∑' i, f i t) ∂μ
  simp_rw [←entry]
  exact integral_tsum_of_summable_integral_norm hi hs

universe u

/-- A plain left heat interval and free regularized insertions may use
different complete spectra. The longest interval provides the trace norm
regardless of which spectrum occurs there. -/
theorem indexed_insertionWord_nuclear [Nontrivial H] {ι κ : Type u}
    {n : ℕ} {Q : Fin n → ℝ → Op H} {S : ℝ → Op H} {T C Z : ℝ} (hT : 0<T) (hC : 0≤C) (hZ : 0≤Z)
    (boundQ : ∀ i s, 0<s → s≤T → ‖Q i s‖≤C*(1+(sqrt s)⁻¹))
    (boundS : ∀ s, 0<s → s≤T → ‖S s‖≤C)
    (cutQ : ∀ i s, 0<s → s+reserve n T≤T →
      NuclearCost ι (Q i (s+reserve n T)) (Z*‖Q i s‖))
    (cutS : ∀ s, 0<s → s+reserve n T≤T →
      NuclearCost κ (S (s+reserve n T)) (Z*‖S s‖))
    {t : Fin n → ℝ} (ht : t∈simplex n T) :
    ∃ J : Type u, NuclearCost J (S (T-∑ i,t i)*word (fun i => Q i (t i))) (Z*C^(n+1)*∏ i, short (t i)) := by
  let F : Fin (n+1) → ℝ → Op H := Fin.snoc Q S
  let J : Fin (n+1) → Type u := Fin.snoc (fun _ => ι) κ
  have bound (i : Fin (n+1)) (s : ℝ) (hs : 0<s) (hu : s≤T) :
      ‖F i s‖≤gapCost n C s i :=
    Fin.lastCases (by simpa only [F,gapCost,Fin.snoc_last] using boundS s hs hu)
      (fun i => by simpa only [F,gapCost,Fin.snoc_castSucc] using boundQ i s hs hu) i
  have cut (i : Fin (n+1)) (s : ℝ) (hs : 0<s) (hu : s+reserve n T≤T) :
      NuclearCost (J i) (F i (s+reserve n T)) (Z*‖F i s‖) :=
    Fin.lastCases (by simpa only [F,J,Fin.snoc_last] using cutS s hs hu)
      (fun i => by simpa only [F,J,Fin.snoc_castSucc] using cutQ i s hs hu) i
  obtain ⟨j,h⟩ := permuted_longest_interval_nuclear (J := J) F (finRotate (n+1)).symm
    hT hC hZ bound cut t ht
  have fsnoc (i : Fin (n+1)) : F i (gaps T t i) =
      Fin.snoc (α := fun _ : Fin (n+1) => Op H) (fun j => Q j (t j)) (S (T-∑ j,t j)) i :=
    Fin.lastCases (by simp only [F,gaps,Fin.snoc_last])
      (fun i => by simp only [F,gaps,Fin.snoc_castSucc]) i
  simp only [fsnoc,Fin.snoc_eq_cons_rotate,Equiv.apply_symm_apply,word,Fin.cons_zero,
    Fin.cons_succ] at h
  exact ⟨J j,h⟩

/-- A plain left heat interval and free regularized insertions may use
different complete spectra. The longest interval provides the trace norm
regardless of which spectrum occurs there. -/
theorem insertionWord_nuclear [Nontrivial H] {ι κ : Type u}
    {Q S : ℝ → Op H} {n : ℕ} {T C Z : ℝ} (hT : 0<T) (hC : 0≤C) (hZ : 0≤Z)
    (boundQ : ∀ s, 0<s → s≤T → ‖Q s‖≤C*(1+(sqrt s)⁻¹))
    (boundS : ∀ s, 0<s → s≤T → ‖S s‖≤C)
    (cutQ : ∀ s, 0<s → s+reserve n T≤T →
      NuclearCost ι (Q (s+reserve n T)) (Z*‖Q s‖))
    (cutS : ∀ s, 0<s → s+reserve n T≤T →
      NuclearCost κ (S (s+reserve n T)) (Z*‖S s‖))
    {t : Fin n → ℝ} (ht : t∈simplex n T) :
    ∃ J : Type u, NuclearCost J (insertionWord Q S T t) (Z*C^(n+1)*∏ i, short (t i)) :=
  indexed_insertionWord_nuclear hT hC hZ (fun _ => boundQ) boundS (fun _ => cutQ) cutS ht

/-- The integrated coefficients have an absolutely convergent diagonal
trace. The same statement bounds the exact interacting remainder. -/
theorem insertionCoefficient_trace {κ : Type*} [Countable κ] (a : HilbertBasis κ ℂ H)
    {Q S : ℝ → Op H} {n : ℕ} {T C Z : ℝ} (hT : 0<T)
    (hi : IntegrableOn (insertionWord Q S T) (simplex n T))
    (bound : ∀ t : Fin n → ℝ, t∈simplex n T →
      Summable (fun i => ‖⟪a i,insertionWord Q S T t (a i)⟫‖) ∧
        (∑' i, ‖⟪a i,insertionWord Q S T t (a i)⟫‖)≤Z*C^(n+1)*∏ i, short (t i)) :
    Summable (fun i => ‖⟪a i,insertionCoefficient Q S n T (a i)⟫‖) ∧
      diagonalTrace a (insertionCoefficient Q S n T) =
        (∫ t in simplex n T, diagonalTrace a (insertionWord Q S T t)) ∧
      ‖diagonalTrace a (insertionCoefficient Q S n T)‖ ≤ remainderConstant n T C Z := by
  have hB := (simplex_short_integrable n hT).const_mul (Z*C^(n+1))
  have h : ∀ᵐ t ∂volume.restrict (simplex n T),
      Summable (fun i => ‖⟪a i,insertionWord Q S T t (a i)⟫‖) ∧
        (∑' i, ‖⟪a i,insertionWord Q S T t (a i)⟫‖)≤Z*C^(n+1)*∏ i, short (t i) := by
    filter_upwards [ae_restrict_mem (μ := volume) (simplex_measurable n T)] with t ht
    exact bound t ht
  obtain ⟨sm,eq,absBound⟩ := diagonalTrace_integral a hi hB h
  refine ⟨sm,eq,(norm_tsum_le_tsum_norm sm).trans ?_⟩
  simpa only [remainderConstant,integral_const_mul] using absBound

omit [CompleteSpace H] in
/-- Taking the trace preserves every finite partial sum of the exact
Duhamel expansion when the diagonals of the terms are absolutely summable. -/
theorem insertion_expansion_trace {κ : Type*} (a : HilbertBasis κ ℂ H)
    {Q S₀ Sg : ℝ → Op H} {T : ℝ} {g : ℂ} {N : ℕ}
    (eq : Sg T = (∑ j ∈ Finset.range N, (-g)^j • insertionCoefficient Q S₀ j T) +
      (-g)^N • insertionCoefficient Q Sg N T)
    (h₀ : ∀ j ∈ Finset.range N, Summable (fun i => ⟪a i,insertionCoefficient Q S₀ j T (a i)⟫))
    (hg : Summable (fun i => ⟪a i,insertionCoefficient Q Sg N T (a i)⟫)) :
    diagonalTrace a (Sg T) =
      (∑ j ∈ Finset.range N, (-g)^j * diagonalTrace a (insertionCoefficient Q S₀ j T)) +
      (-g)^N * diagonalTrace a (insertionCoefficient Q Sg N T) := by
  simp only [eq,diagonalTrace,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.sum_apply,inner_sum,inner_add_right,inner_smul_right]
  rw [Summable.tsum_add (summable_sum (fun j hj => (h₀ j hj).mul_left _)) (hg.mul_left _),
    Summable.tsum_finsetSum (fun j hj => (h₀ j hj).mul_left _)]
  simp_rw [tsum_mul_left]

end UV.ThermalPair.Duhamel
