import UV.OpticalBulkSine
import UV.ContinueNetworkTonelli

/-! Products of independent bulk propagators in a remaining optical graph. -/

noncomputable section
namespace UV.OpticalBulk
open MeasureTheory UV.SectorPlane Set Real
open scoped ENNReal

abbrev BulkMomentum := OrderedHopWinding × ℝ × ℝ

def momentumMeasure : Measure BulkMomentum :=
  Measure.count.prod ((volume.restrict (Ioi (0:ℝ))).prod volume)

instance : SigmaFinite momentumMeasure := by unfold momentumMeasure; infer_instance

/-- The first coordinate labels all reciprocal momenta, the second is the
positive sine momentum and the third is the carrier frequency. -/
def measuredLine (h : ℝ → ℝ) (δ : Fin 3 → ℝ) (a b : BulkMomentum → ℝ) (q : BulkMomentum) : ℝ≥0∞ :=
  if q.1=0 then 0 else sineLine h δ (fun k η ν => a (k,η,ν)) (fun k η ν => b (k,η,ν)) q.1 q.2.1 q.2.2

private theorem sine_measurable (h : ℝ → ℝ) (hh : Continuous h) : Measurable (sineIntegral h) := by
  have hj : Continuous (fun p : ℝ×ℝ => h p.2*sin (p.1*p.2)) := by fun_prop
  exact hj.stronglyMeasurable.integral_prod_right'.measurable

theorem measuredLine_measurable {h : ℝ → ℝ} (hh : Continuous h) (hs : ∀ y≤0, h y=0)
    (δ : Fin 3 → ℝ) {a b : BulkMomentum → ℝ} (ha : Measurable a) (hb : Measurable b)
    (pa : ∀ q, 0<a q) (pb : ∀ q, 0<b q) : Measurable (measuredLine h δ a b) := by
  let P := fun q : BulkMomentum => ‖orderedTorusMomentum δ q.1‖
  have hP : Measurable P := (measurable_of_countable (f:=fun k => ‖orderedTorusMomentum δ k‖)).comp measurable_fst
  have mark {v : BulkMomentum → ℝ} (hv : Measurable v) (pv : ∀ q, 0<v q) :
      Measurable (fun q => sineEndpoint h (v q) (P q) q.2.1) := by
    simp only [sineEndpoint, sineReadout_scaling hs (pv _)]
    have sm := sine_measurable h hh
    fun_prop
  have ma := mark ha pa
  have mb := mark hb pb
  unfold measuredLine sineLine
  apply Measurable.ite ((measurableSet_singleton (0 : OrderedHopWinding)).preimage measurable_fst) measurable_const
  change Measurable (fun q : BulkMomentum => ENNReal.ofReal (sineEndpoint h (a q) (P q) q.2.1 *
    sineEndpoint h (b q) (P q) q.2.1 / (q.2.2^2 + (P q)^2 + q.2.1^2)))
  exact ((ma.mul mb).div (((measurable_snd.comp measurable_snd).pow_const 2 |>.add (hP.pow_const 2)).add
    ((measurable_fst.comp measurable_snd).pow_const 2))).ennreal_ofReal

private theorem momentum_integral {h : ℝ → ℝ} {δ : Fin 3 → ℝ} {a b : BulkMomentum → ℝ}
    (hm : Measurable (measuredLine h δ a b)) :
    (∫⁻ q, measuredLine h δ a b q ∂momentumMeasure) =
    cost (sineLine h δ (fun k η ν => a (k,η,ν)) (fun k η ν => b (k,η,ν))) := by
  rw [momentumMeasure,lintegral_prod _ hm.aemeasurable,lintegral_count]
  apply tsum_congr
  intro k
  change (∫⁻ y : ℝ×ℝ, measuredLine h δ a b (k,y) ∂_) = _
  have hm₁ : Measurable (fun y : ℝ×ℝ => measuredLine h δ a b (k,y)) := hm.comp (measurable_const.prodMk measurable_id)
  rw [lintegral_prod _ hm₁.aemeasurable]
  by_cases hk : k=0 <;> simp [measuredLine,hk]

/-- For E independent bulk lines, the entire joint momentum cost is bounded
by the E-th power of the one-line logarithmic cost. The majorized graph may
couple different momenta. Its coefficients can depend on other frozen data. -/
theorem sine_graph_log {ι : Type*} [Fintype ι] {h : ℝ → ℝ} (hh : ContDiff ℝ 1 h)
    (hc : HasCompactSupport h) (hsupp : ∀ y≤0, h y=0) {d A : ℝ} (hd : 0<d) (hA : 0<A)
    (δ : Fin 3 → ℝ) (hδ : ∀ i, d≤δ i) :
    ∃ C : ℝ, 0≤C ∧ ∀ {s : ℝ}, 0<s → s≤A →
      ∀ a b : ι → BulkMomentum → ℝ, (∀ i, Measurable (a i)) → (∀ i, Measurable (b i)) →
        (∀ i q, a i q ∈ Icc s A) → (∀ i q, b i q ∈ Icc s A) →
        ∀ (F : (ι → BulkMomentum) → ℝ≥0∞) (R : ℝ≥0∞), R≠⊤ →
        (∀ q, F q ≤ R*∏ i, measuredLine h δ (a i) (b i) (q i)) →
        (∫⁻ q, F q ∂Measure.pi (fun _ => momentumMeasure)) ≤
          R*(ENNReal.ofReal (C*(2+logb 2 (A/s))))^(Fintype.card ι) := by
  obtain ⟨C,hC,cost_bound⟩ := sine_contraction_log hh hc hsupp hd hA δ hδ
  refine ⟨C,hC,?_⟩
  intro s hs hsA a b ma mb ha hb F R hR hF
  have hm (i : ι) := measuredLine_measurable hh.continuous hsupp δ (ma i) (mb i)
    (fun q => hs.trans_le (ha i q).1) (fun q => hs.trans_le (hb i q).1)
  apply (lintegral_mono hF).trans
  rw [lintegral_const_mul' _ _ hR,UV.network_lintegral_fintype_prod _ _ hm]
  apply mul_le_mul_left'
  rw [← Finset.card_univ (α:=ι),← Finset.prod_const]
  exact Finset.prod_le_prod' (fun i _ => (momentum_integral (hm i)).le.trans
    (cost_bound hs hsA _ _ (fun k η ν => ha i (k,η,ν)) (fun k η ν => hb i (k,η,ν))))

/-- Joint integration with the surviving charged path and other graph
variables. A finite optical boundary moment of logarithmic order equal to
the number of bulk contractions suffices. -/
theorem sine_graph_integrable {ι X : Type*} [Fintype ι] [MeasurableSpace X] (μ : Measure X)
    {h : ℝ → ℝ} (hh : ContDiff ℝ 1 h) (hc : HasCompactSupport h) (hsupp : ∀ y≤0, h y=0)
    {d A : ℝ} (hd : 0<d) (hA : 0<A) (δ : Fin 3 → ℝ) (hδ : ∀ i, d≤δ i)
    (s : X → ℝ) (hs : ∀ x, s x ∈ Ioc 0 A)
    (a b : X → ι → BulkMomentum → ℝ) (ma : ∀ x i, Measurable (a x i)) (mb : ∀ x i, Measurable (b x i))
    (ha : ∀ x i q, a x i q ∈ Icc (s x) A) (hb : ∀ x i q, b x i q ∈ Icc (s x) A)
    (R : X → ℝ≥0∞) (hR : ∀ x, R x ≠ ⊤)
    (F : X × (ι → BulkMomentum) → ℝ≥0∞) (hm : Measurable F)
    (hF : ∀ x q, F (x,q) ≤ R x*∏ i, measuredLine h δ (a x i) (b x i) (q i))
    (moment : (∫⁻ x, R x * (ENNReal.ofReal (2+logb 2 (A/s x)))^(Fintype.card ι) ∂μ) < ⊤) :
    (∫⁻ z, F z ∂μ.prod (Measure.pi (fun _ => momentumMeasure))) < ⊤ := by
  obtain ⟨C,hC,budget⟩ := sine_graph_log (ι:=ι) hh hc hsupp hd hA δ hδ
  rw [lintegral_prod _ hm.aemeasurable]
  calc
    _ ≤ ∫⁻ x, (ENNReal.ofReal C)^(Fintype.card ι) *
        (R x * (ENNReal.ofReal (2+logb 2 (A/s x)))^(Fintype.card ι)) ∂μ := by
      apply lintegral_mono
      intro x
      apply (budget (hs x).1 (hs x).2 (a x) (b x) (ma x) (mb x) (ha x) (hb x) _ _ (hR x) (hF x)).trans_eq
      rw [ENNReal.ofReal_mul hC,mul_pow]
      ac_rfl
    _ < ⊤ := by
      rw [lintegral_const_mul' _ _ (by finiteness)]
      exact ENNReal.mul_lt_top (by finiteness) moment

end UV.OpticalBulk
