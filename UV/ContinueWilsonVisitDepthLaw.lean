import UV.ContinueWilsonVisitSharpSlice

/-! All internal photons use one preparation depth. The n-fold lattice
sum is taken before integrating that depth against the given finite law. -/

noncomputable section
open MeasureTheory Set Real Finset
open scoped ENNReal
open UV.SectorPlane
namespace UV

/-- Factorization of independent momentum sums at the same depth, including
infinite positive sums. In particular a zero-depth atom is retained. -/
theorem wilson_joint_visit_sum {K : Type*} (w : K → ℝ≥0∞) (n : ℕ) :
    (∑' k : Fin n → K, ∏ i, w (k i)) = (∑' q, w q)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (n+1) => K)).tsum_eq,ENNReal.tsum_prod']
    simp only [Fin.consEquiv,Equiv.coe_fn_mk,Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ,
      ENNReal.tsum_mul_left,ih,ENNReal.tsum_mul_right,pow_succ']

/-- A finite measure restricted to [0,∞). A two-sided inverse-square-root
bound near zero and a bounded large-depth tail give this exact moment test. -/
theorem wilson_depth_law_test (μ : Measure ℝ) [IsFiniteMeasure μ] {n : ℕ} (hn : 0<n)
    (B : ℝ → ℝ≥0∞) {c C : ℝ} (hc : 0<c) (hC : 0<C) (h0 : B 0=∞)
    (hlo : ∀ L, 0<L → L≤1 → ENNReal.ofReal (c/√L) ≤ B L)
    (hhi : ∀ L, 0<L → B L ≤ ENNReal.ofReal (C/√L)) :
    (∫⁻ L in Ici (0:ℝ), (B L)^n ∂μ) < ∞ ↔ μ {0} = 0 ∧
      (∫⁻ L in Ioc (0:ℝ) 1, ENNReal.ofReal (L^(-(n:ℝ)/2)) ∂μ) < ∞ := by
  let W := fun L : ℝ => ENNReal.ofReal (L^(-(n:ℝ)/2))
  let S := Ioc (0:ℝ) 1
  have hw (L : ℝ) (hL : 0<L) : W L = (ENNReal.ofReal ((√L)⁻¹))^n := by
    dsimp only [W]
    rw [←ENNReal.ofReal_pow (inv_nonneg.mpr (sqrt_nonneg _))]
    congr 1
    rw [sqrt_eq_rpow,← Real.rpow_neg hL.le,← Real.rpow_mul_natCast hL.le]
    congr 1
    ring
  have hres {a : ℝ} (ha : 0<a) (L : ℝ) (hL : 0<L) :
      (ENNReal.ofReal (a/√L))^n = ENNReal.ofReal a ^ n * W L := by
    rw [hw L hL,←mul_pow,←ENNReal.ofReal_mul ha.le,div_eq_mul_inv]
  have hsubset : S ⊆ Ici 0 := fun _ hx => hx.1.le
  have hS : MeasurableSet S := measurableSet_Ioc
  have hlow : ENNReal.ofReal c^n * (∫⁻ L in S, W L ∂μ) ≤ ∫⁻ L in S, (B L)^n ∂μ := by
    rw [←lintegral_const_mul' _ _ (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem hS] with L hL
    rw [←hres hc L hL.1]
    exact pow_le_pow_left' (hlo L hL.1 hL.2) _
  have hsmall : (∫⁻ L in S, (B L)^n ∂μ) ≤ ENNReal.ofReal C^n * ∫⁻ L in S, W L ∂μ := by
    rw [←lintegral_const_mul' _ _ (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem hS] with L hL
    rw [←hres hC L hL.1]
    exact pow_le_pow_left' (hhi L hL.1) _
  constructor
  · intro hall
    constructor
    · by_contra hμ
      have htip : ∫⁻ L in ({0}:Set ℝ), (B L)^n ∂μ = ∞ := by
        rw [lintegral_singleton,h0,ENNReal.top_pow hn.ne',ENNReal.top_mul hμ]
      have hlt := lt_of_le_of_lt (lintegral_mono_set (singleton_subset_iff.mpr (le_refl (0:ℝ)))) hall
      rw [htip] at hlt
      exact lt_irrefl _ hlt
    · have hmul := lt_of_le_of_lt (hlow.trans (lintegral_mono_set hsubset)) hall
      rcases ENNReal.mul_lt_top_iff.mp hmul with h|h|h
      · exact h.2
      · exact (pow_ne_zero _ (ENNReal.ofReal_pos.mpr hc).ne' h).elim
      · change (∫⁻ L in S, W L ∂μ) < ∞
        rw [h]
        exact ENNReal.zero_lt_top
  · rintro ⟨hμ, hm⟩
    have hatom : ∫⁻ L in ({0}:Set ℝ), (B L)^n ∂μ = 0 := by rw [lintegral_singleton,hμ,mul_zero]
    have hlarge : (∫⁻ L in Ioi (1:ℝ), (B L)^n ∂μ) ≤ ENNReal.ofReal C^n * μ (Ioi 1) := by
      rw [←setLIntegral_const]
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with L hL
      apply pow_le_pow_left'
      apply (hhi L (lt_trans zero_lt_one hL)).trans (ENNReal.ofReal_le_ofReal _)
      exact div_le_self hC.le (one_le_sqrt.mpr hL.le)
    have hcover : Ici (0:ℝ) ⊆ ({0} ∪ S) ∪ Ioi 1 := by
      intro L hL
      rcases (show 0≤L from hL).eq_or_lt with h|h
      · exact Or.inl (Or.inl h.symm)
      by_cases h₁ : L≤1
      · exact Or.inl (Or.inr ⟨h,h₁⟩)
      · exact Or.inr (lt_of_not_ge h₁)
    have hadd := (lintegral_mono_set (μ := μ) (f := fun L => (B L)^n) hcover).trans (lintegral_union_le _ _ _)
    apply lt_of_le_of_lt hadd
    apply ENNReal.add_lt_top.mpr
    constructor
    · apply lt_of_le_of_lt (lintegral_union_le _ _ _)
      rw [hatom,zero_add]
      exact lt_of_le_of_lt hsmall (ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.ofReal_lt_top) hm)
    · exact lt_of_le_of_lt hlarge (ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.ofReal_lt_top) (measure_lt_top _ _))

theorem wilson_slice_depth_iff (μ : Measure ℝ) [IsFiniteMeasure μ] {n : ℕ} (hn : 0<n) :
    (∫⁻ L in Ici (0:ℝ), ∑' k : Fin n → OrderedHopWinding, ∏ i, wilsonSliceWeight L (k i) ∂μ) < ∞ ↔
      μ {0} = 0 ∧ (∫⁻ L in Ioc (0:ℝ) 1, ENNReal.ofReal (L^(-(n:ℝ)/2)) ∂μ) < ∞ := by
  simp_rw [wilson_joint_visit_sum]
  apply wilson_depth_law_test μ hn wilsonSliceBudget (c := exp (-2)/48) (C := 78) (by positivity) (by norm_num) wilson_slice_at_zero
  · intro L hL h₁
    simpa only [div_div] using wilson_slice_lower hL h₁
  · exact fun _ hL => wilson_slice_upper hL

end UV
