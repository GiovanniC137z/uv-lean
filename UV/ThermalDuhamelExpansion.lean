import UV.ThermalDuhamelRemainder
import Mathlib.Analysis.Normed.Operator.Mul

/-! Exact finite-order Duhamel expansion in Bochner operator norm. Each
iteration expands the left heat block, leaving the interaction and the
unperturbed heat in their original noncommutative order. -/

noncomputable section
namespace UV.ThermalPair.Duhamel
open Real Set MeasureTheory

/-- Disintegrate the next gap simplex into the existing gaps and one
positive interval with the remaining time as its upper endpoint. -/
theorem simplex_cons_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} {T : ℝ} {f : (Fin (n+1) → ℝ) → E}
    (hf : IntegrableOn f (simplex (n+1) T)) :
    (∫ u in simplex (n+1) T, f u) =
      ∫ u in simplex n T, ∫ s in (0:ℝ)..(T-∑ i, u i), f (Fin.cons s u) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0
  let F := (simplex (n+1) T).indicator f
  have he := (volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0).symm e
  have hF : Integrable F := (integrable_indicator_iff (simplex_measurable _ _)).2 hf
  have hc : Integrable (fun p : ℝ × (Fin n → ℝ) => F (e.symm p)) :=
    (he.integrable_comp hF.aestronglyMeasurable).2 hF
  have econs (s : ℝ) (u : Fin n → ℝ) : e.symm (s,u) = Fin.cons s u := by
    change (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0).symm (s,u) = _
    rw [MeasurableEquiv.piFinSuccAbove_symm_apply]
    exact Fin.insertNth_zero (α := fun _ : Fin (n+1) => ℝ) s u
  have mem (s : ℝ) (u : Fin n → ℝ) :
      Fin.cons s u ∈ simplex (n+1) T ↔ u ∈ simplex n T ∧ s ∈ Ioo 0 (T-∑ i, u i) := by
    change ((∀ i, 0<Fin.cons (α := fun _ : Fin (n+1) => ℝ) s u i) ∧ (∑ i, Fin.cons s u i)<T) ↔
      ((∀ i, 0<u i) ∧ (∑ i, u i)<T) ∧ (0<s ∧ s<T-∑ i, u i)
    simp only [Fin.forall_fin_succ,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ]
    constructor
    · rintro ⟨⟨hs,hu⟩,h⟩
      exact ⟨⟨hu,by linarith⟩,hs,by linarith⟩
    · rintro ⟨⟨hu,_⟩,hs,h⟩
      exact ⟨⟨hs,hu⟩,by linarith⟩
  calc
    _ = ∫ p : ℝ × (Fin n → ℝ), F (e.symm p) :=
      (integral_indicator (simplex_measurable (n+1) T)).symm.trans
        (he.integral_comp' F).symm
    _ = ∫ u : Fin n → ℝ, ∫ s : ℝ, F (e.symm (s,u)) := integral_prod_symm _ hc
    _ = _ := ?_
  rw [← integral_indicator (simplex_measurable n T)]
  apply integral_congr_ae
  filter_upwards [] with u
  by_cases hu : u∈simplex n T
  · rw [indicator_of_mem hu, intervalIntegral.integral_of_le (sub_nonneg.mpr hu.2.le),
      ← setIntegral_congr_set (Ioo_ae_eq_Ioc (μ := volume)), ← integral_indicator measurableSet_Ioo]
    apply integral_congr_ae
    filter_upwards [] with s
    rw [econs]
    simp [F,indicator,mem,hu]
  · rw [indicator_of_notMem hu]
    apply integral_eq_zero_of_ae
    filter_upwards [] with s
    rw [econs]
    exact indicator_of_notMem (fun h => hu ((mem s u).1 h).1) _

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- A plain heat interval stands to the left of all inserted free factors
`W exp (-s H₀)`. The left interval is the one expanded at each step. -/
def insertionWord (Q S : ℝ → Op H) {n : ℕ} (T : ℝ) (u : Fin n → ℝ) : Op H :=
  S (T-∑ i,u i) * word (fun i => Q (u i))

def insertionCoefficient (Q S : ℝ → Op H) (n : ℕ) (T : ℝ) : Op H :=
  ∫ u in simplex n T, insertionWord Q S T u

private theorem word_continuousOn {X : Type*} [TopologicalSpace X] {D : Set X} :
    ∀ {n : ℕ} (F : Fin n → X → Op H), (∀ i, ContinuousOn (F i) D) →
      ContinuousOn (fun x => word (fun i => F i x)) D := by
  intro n
  induction n with
  | zero => intro F _; exact continuousOn_const
  | succ n ih =>
    intro F hF
    exact (hF 0).mul (ih (fun i => F i.succ) (fun i => hF i.succ))

theorem insertionWord_continuousOn {Q S : ℝ → Op H}
    (hQ : ContinuousOn Q (Ioi 0)) (hS : ContinuousOn S (Ioi 0)) (n : ℕ) (T : ℝ) :
    ContinuousOn (insertionWord Q S (n := n) T) (simplex n T) := by
  apply ContinuousOn.mul
  · exact hS.comp (by fun_prop) (fun _ h => sub_pos.mpr h.2)
  · exact word_continuousOn (fun (i : Fin n) (u : Fin n → ℝ) => Q (u i)) (fun i =>
      hQ.comp (by fun_prop) (fun _ h => h.1 i))

private theorem gap_le {n : ℕ} {T : ℝ} {u : Fin n → ℝ} (hu : u∈simplex n T) (i : Fin n) :
    u i ≤ T := (Finset.single_le_sum (f := u) (fun j _ => (hu.1 j).le)
      (Finset.mem_univ i)).trans hu.2.le

theorem insertionWord_integrable [CompleteSpace H] [Nontrivial H] {Q S : ℝ → Op H} {T C : ℝ}
    (hT : 0<T) (hC : 0≤C)
    (hQ : ContinuousOn Q (Ioi 0)) (hS : ContinuousOn S (Ioi 0))
    (bQ : ∀ s, 0<s → s≤T → ‖Q s‖≤C*(1+(sqrt s)⁻¹))
    (bS : ∀ s, 0<s → s≤T → ‖S s‖≤C) (n : ℕ) :
    IntegrableOn (insertionWord Q S T) (simplex n T) := by
  have hB := (simplex_short_integrable n hT).const_mul (C^(n+1))
  refine hB.mono' ((insertionWord_continuousOn hQ hS n T).aestronglyMeasurable
    (simplex_measurable n T)) ?_
  filter_upwards [ae_restrict_mem (μ := volume) (simplex_measurable n T)] with u hu
  have bound (i : Fin n) : ‖Q (u i)‖≤C*short (u i) := by
    apply (bQ _ (hu.1 i) (gap_le hu i)).trans
    apply mul_le_mul_of_nonneg_left _ hC
    apply add_le_add_left
    exact inv_anti₀ (sqrt_pos.mpr (half_pos (hu.1 i))) (sqrt_le_sqrt (by linarith [hu.1 i]))
  have hgap : T-∑ i, u i ≤ T := sub_le_self _ (Finset.sum_nonneg (fun i _ => (hu.1 i).le))
  apply (norm_mul_le _ _).trans
  apply (mul_le_mul (bS _ (sub_pos.mpr hu.2) hgap) (word_norm _ _ bound) (norm_nonneg _) hC).trans_eq
  simp only [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,pow_succ]
  ring

variable [CompleteSpace H]

theorem insertionCoefficient_zero (Q S : ℝ → Op H) {T : ℝ} (hT : 0<T) :
    insertionCoefficient Q S 0 T = S T := by
  have hs : simplex 0 T=univ := by ext u; simp [simplex,hT]
  rw [insertionCoefficient,hs,setIntegral_univ,integral_unique]
  have vol : (volume : Measure (Fin 0 → ℝ)).real univ=1 := by
    simp [Measure.real,volume_pi]
  simp [insertionWord,word,vol]

/-- One application of the Bochner Duhamel formula adds exactly one gap. -/
theorem insertionCoefficient_difference {Q S₀ Sg : ℝ → Op H} {T : ℝ} {g : ℂ} {n : ℕ}
    (h₀ : IntegrableOn (insertionWord Q S₀ T) (simplex n T))
    (hg : IntegrableOn (insertionWord Q Sg T) (simplex n T))
    (hnext : IntegrableOn (insertionWord Q Sg T) (simplex (n+1) T))
    (step : ∀ t, 0<t → t≤T →
      IntervalIntegrable (fun s => Sg (t-s)*Q s) volume 0 t ∧
      S₀ t-Sg t = g • ∫ s in (0:ℝ)..t, Sg (t-s)*Q s) :
    insertionCoefficient Q S₀ n T - insertionCoefficient Q Sg n T =
      g • insertionCoefficient Q Sg (n+1) T := by
  simp only [insertionCoefficient]
  rw [← integral_sub h₀ hg, simplex_cons_integral hnext, ← integral_smul]
  apply setIntegral_congr_fun (simplex_measurable _ _)
  intro u hu
  let t := T-∑ i,u i
  let D := word (fun i => Q (u i))
  let L := (ContinuousLinearMap.mul ℂ (Op H)).flip D
  obtain ⟨hi,eq⟩ := step t (sub_pos.mpr hu.2)
    (sub_le_self _ (Finset.sum_nonneg (fun i _ => (hu.1 i).le)))
  change S₀ t*D-Sg t*D = g • ∫ s in (0:ℝ)..t, insertionWord Q Sg T (Fin.cons s u)
  rw [← sub_mul, eq, smul_mul_assoc]
  congr 1
  change L (∫ s in (0:ℝ)..t, Sg (t-s)*Q s) = _
  rw [← L.intervalIntegral_comp_comm hi]
  congr 1
  funext s
  change (Sg (t-s)*Q s)*D = _
  simp only [insertionWord,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,word,D,mul_assoc]
  congr 2
  dsimp [t]
  ring

/-- The coefficients are independent of the interacting heat. The exact
remainder at order N has N insertions and a single interacting interval. -/
theorem insertion_expansion {Q S₀ Sg : ℝ → Op H} {T : ℝ} {g : ℂ} (hT : 0<T)
    (h₀ : ∀ n, IntegrableOn (insertionWord Q S₀ T) (simplex n T))
    (hg : ∀ n, IntegrableOn (insertionWord Q Sg T) (simplex n T))
    (step : ∀ t, 0<t → t≤T →
      IntervalIntegrable (fun s => Sg (t-s)*Q s) volume 0 t ∧
      S₀ t-Sg t = g • ∫ s in (0:ℝ)..t, Sg (t-s)*Q s) (N : ℕ) :
    Sg T = (∑ j ∈ Finset.range N, (-g)^j • insertionCoefficient Q S₀ j T) +
      (-g)^N • insertionCoefficient Q Sg N T := by
  induction N with
  | zero => simp [insertionCoefficient_zero _ _ hT]
  | succ N ih =>
    rw [ih,Finset.sum_range_succ,add_assoc,pow_succ,mul_smul,neg_smul,←smul_neg,
      ←smul_add]
    congr 2
    rw [smul_neg, ← insertionCoefficient_difference (h₀ N) (hg N) (hg (N+1)) step]
    abel

end UV.ThermalPair.Duhamel
