import UV.WindingDiracExpansion

/-! Product-measure form of the convergence assertion. The count, proper time,
ordered times, independent external momenta and loop momentum are integrated
together. Each fixed polarization order has only finitely many words. -/
noncomputable section
open MeasureTheory Real Set UV.MarkedRoot.OrderedAction UV.ExtendNativeHolonomy
open scoped Matrix.Norms.L2Operator ENNReal
namespace UV.ChargedWord

variable {n r : ℕ} {E : Type} [NormedAddCommGroup E] (C : NormalCircle E)

private theorem spin_continuous (u : Axes n) (v : Fin r → Block n) :
    Continuous (fun x : Wave n × OSFourSpace => spin u x.1 v x.2) := by
  induction r with
  | zero => simp [spin]; fun_prop
  | succ r ih =>
    have ht : Continuous (fun x : Wave n × OSFourSpace => transfer x.1 (v 0)) := by
      rcases v 0 with i | ⟨i,j⟩ <;> simp only [transfer] <;> fun_prop
    simp_rw [spin_tail]
    apply Continuous.mul _ ((ih (Fin.tail v)).comp
      (continuous_fst.prodMk (continuous_snd.add ht)))
    have hd : Continuous diracSlash := by unfold diracSlash; fun_prop
    rcases v 0 with i | ⟨i,j⟩ <;> simp only [symbol] <;> fun_prop

private theorem fraction_continuous (i : Fin (r+1)) :
    Continuous (fun s : Fin r → ℝ => fraction s i) := by
  apply Continuous.sub
  · refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa only [Fin.snoc_last] using (continuous_const : Continuous (fun _ : Fin r → ℝ => (1:ℝ)))
    · simpa only [Fin.snoc_castSucc] using (continuous_apply j : Continuous (fun s : Fin r → ℝ => s j))
  · refine Fin.cases ?_ (fun j => ?_) i
    · simpa only [Fin.cons_zero] using (continuous_const : Continuous (fun _ : Fin r → ℝ => (0:ℝ)))
    · simpa only [Fin.cons_succ] using (continuous_apply j : Continuous (fun s : Fin r → ℝ => s j))

abbrev Variables (r : ℕ) (X : Type) := ℤ × ℝ × (Fin r → ℝ) × X × OSFourSpace
variable {X : Type} [MeasurableSpace X]

def law (r : ℕ) (μ : Measure X) : Measure (Variables r X) :=
  Measure.count.prod ((volume.restrict (Ioi (0:ℝ))).prod
    ((simplexLaw r).prod (μ.prod volume)))

def marked (u : Axes n) (v : Fin r → Block n) (q : X → Wave n) (Z : ℂ)
    (A : X → ℂ) (θ : ℝ) (d : ℕ) (y : Variables r X) : ℂ :=
  let (w,t,s,x,k) := y
  (if w = 0 then 0 else ((w:ℂ)*Complex.I)^d) * integrand C u v (q x) Z (A x) w t s k θ

set_option maxHeartbeats 600000 in
theorem marked_measurable (u : Axes n) (v : Fin r → Block n) {q : X → Wave n} (hq : Measurable q)
    (Z : ℂ) {A : X → ℂ} (hA : Measurable A) (θ : ℝ) (d : ℕ) :
    Measurable (marked C u v q Z A θ d) := by
  have hm (i : Fin (r+1)) : Continuous (fun z : Wave n => route z v i) := by
    apply continuous_finset_sum
    intro j _
    split_ifs
    · rcases v j with k | ⟨k,l⟩ <;> simp only [transfer] <;> fun_prop
    · exact continuous_const
  have hf (i : Fin (r+1)) : Measurable (fun y : Variables r X => fraction y.2.2.1 i) :=
    (fraction_continuous i).measurable.comp (by fun_prop :
      Measurable (fun y : Variables r X => y.2.2.1))
  have tr : Continuous (fun z : Wave n × OSFourSpace => (spin u z.1 v z.2).trace) :=
    (Matrix.traceLinearMap (Fin 4) ℂ ℂ).toContinuousLinearMap.continuous.comp
      (spin_continuous u v)
  have hs := tr.measurable.comp (show Measurable
      (fun y : Variables r X => (q y.2.2.2.1, y.2.2.2.2)) by fun_prop)
  simp only [Function.comp_def] at hs
  have hpr : Measurable (fun y : Variables r X => proper C r y.1 y.2.1 θ) := by
    unfold proper windingNormalHeatTerm; fun_prop
  have hqv (i : Fin (r+1)) : Measurable (fun y : Variables r X => route (q y.2.2.2.1) v i) :=
    (hm i).measurable.comp (hq.comp (by fun_prop : Measurable (fun y : Variables r X => y.2.2.2.1)))
  have hi : Measurable (fun y : Variables r X =>
      heat u (q y.2.2.2.1) v (fraction y.2.2.1) y.2.1 y.2.2.2.2) := by
    unfold heat
    apply Measurable.mul _ hs
    fun_prop
  have hw : Measurable (fun y : Variables r X =>
      if y.1 = 0 then 0 else ((y.1:ℂ)*Complex.I)^d) :=
    (measurable_of_countable (fun w : ℤ => if w = 0 then 0 else
      ((w:ℂ)*Complex.I)^d)).comp measurable_fst
  have hx : Measurable (fun y : Variables r X => A y.2.2.2.1) := by fun_prop
  exact hw.mul (hpr.mul ((hx.const_mul Z).mul hi))

set_option maxHeartbeats 800000 in
theorem joint (u : Axes n) (v : Fin r → Block n) {q : X → Wave n} (hq : Measurable q)
    (Z : ℂ) {A : X → ℂ} (hA : Measurable A) (μ : Measure X) [SigmaFinite μ] (θ : ℝ) (d : ℕ)
    (h : Integrable (fun x => ‖A x‖ * budget (q x) ^ r) μ) :
    Integrable (marked C u v q Z A θ d) (law r μ) := by
  have hm := marked_measurable C u v hq Z hA θ d
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  unfold HasFiniteIntegral law
  rw [lintegral_prod _ hm.enorm.aemeasurable, lintegral_count]
  apply lt_of_le_of_lt _ (word_absolute C u v q Z A μ θ d h)
  apply ENNReal.tsum_le_tsum
  intro w
  have h1 := hm.enorm.comp (measurable_const (a := w) |>.prodMk measurable_id)
  simp only [Function.comp_def, id_eq] at h1
  rw [lintegral_prod _ h1.aemeasurable]
  apply lintegral_mono
  intro t
  have h2 := h1.comp (measurable_const (a := t) |>.prodMk measurable_id)
  by_cases hw : w = 0
  · simp [hw, marked]
  simp only [Function.comp_def, id_eq] at h2
  dsimp only
  rw [if_neg hw, lintegral_prod _ h2.aemeasurable]
  apply lintegral_mono
  intro s
  have h3 := h2.comp (measurable_const (a := s) |>.prodMk measurable_id)
  simp only [Function.comp_def, id_eq] at h3
  dsimp only
  rw [lintegral_prod _ h3.aemeasurable]
  apply lintegral_mono
  intro x
  apply lintegral_mono
  intro k
  simp only [marked, hw, if_false, derivative, size]
  simp only [integrand, enorm_mul]
  exact le_of_eq (by ring)

theorem charged_coefficient (u : Axes (n+1)) (v : Fin r → Block (n+1)) (Z : ℂ)
    (f : Profiles (n+1)) (θ : ℝ) (d : ℕ) :
    Integrable (marked C u v (momentumExteriorTransfers (n := n)) Z
      (fun x => fields f (momentumExteriorTransfers x)) θ d) (law r volume) := by
  have hc : Continuous (momentumExteriorTransfers (A := OSFourSpace) (n := n)) := by
    apply continuous_pi
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [momentumExteriorTransfers, Fin.cons_zero]; fun_prop
    · simp only [momentumExteriorTransfers, Fin.cons_succ]; fun_prop
  apply joint C u v hc.measurable Z _ volume θ d (tested_integrable r f)
  apply Finset.measurable_prod
  intro i _
  exact (f i).continuous.measurable.comp ((continuous_apply i).comp hc).measurable

theorem free_coefficient (Z : ℂ) (θ : ℝ) (d : ℕ) :
    Integrable (marked C (n := 0) (r := 0) Fin.elim0 Fin.elim0
      (fun _ : Unit => Fin.elim0) Z (fun _ => 1) θ d) (law 0 (Measure.dirac ())) :=
  joint C _ _ measurable_const Z measurable_const _ θ d (integrable_const _)

end UV.ChargedWord
