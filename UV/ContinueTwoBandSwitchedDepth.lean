import UV.ContinueTwoBandSwitchedDeterminant

/-! A single periodic heat kernel pays for the spatial closure. The depth
constant is independent of the charge and of the real backgrounds. -/

noncomputable section
open MeasureTheory
namespace UV.SectorPlane

theorem switched_slab_log_depth (T : ℝ) (L : Fin 3 → ℝ) (hL : ∀ i, 0 < L i)
    {κ m g : ℝ} (hκ : 0 < κ) (hg : |g| < m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, (hr : 0 < r) → r ≤ 1 →
      ∀ {A : TwoBandPoint → Spatial →L[ℝ] ℝ} (hA : Continuous A)
        {φ : TwoBandPoint → ℝ} (hφ : Continuous φ) (q : ℝ)
        (h : ℝ → ℝ) (hh : Measurable h) (hb : ∀ t, |h t| ≤ 1),
      ‖switchedSlabLog T hA hφ hg q (Real.sqrt_pos.mpr (mul_pos hκ hr)) (hL 0) (hL 1) (hL 2) h hh hb‖ ≤
        C*(Real.sqrt r)⁻¹^3 := by
  let μ := twoBandSlabMeasure T (L 0) (L 1) (L 2)
  let ρ := |g|/m
  have hm := (abs_nonneg g).trans_lt hg
  have hrho : 0 ≤ ρ := div_nonneg (abs_nonneg _) hm.le
  have h1 : ρ < 1 := (div_lt_one hm).mpr hg
  have h2 : ρ^2 < 1 := by simpa only [sq] using mul_lt_one_of_nonneg_of_lt_one_left hrho h1 h1.le
  obtain ⟨B,hB,ht⟩ := ordered_torus_periodized_hop_depth L hL hκ g
  let D := μ.real Set.univ*B*ρ
  have hD : 0 ≤ D := mul_nonneg (mul_nonneg (measureReal_nonneg) hB) hrho
  refine ⟨D*(1-ρ^2)⁻¹,mul_nonneg hD (inv_nonneg.mpr (sub_nonneg.mpr h2.le)),?_⟩
  intro r hr hr₁ A hA φ hφ q h hh hb
  let σ := Real.sqrt (κ*r)
  have hσ : 0 < σ := Real.sqrt_pos.mpr (mul_pos hκ hr)
  let K := fun u => twoBandBoundedSlabHop u hA hφ hm.le q g hσ (hL 0) (hL 1) (hL 2)
  let S := fun u => switchSlabInput (K u) h hh hb
  let Z := (Real.sqrt r)⁻¹^3
  have hZ : 0 ≤ Z := by dsimp [Z]; positivity
  have hs (u : Bool) :
      (∀ x, (∫ z, ‖(S u).val x z‖ ∂μ) ≤ ρ) ∧ (∀ x, (∫ z, ‖(S u).val z x‖ ∂μ) ≤ ρ) := by
    obtain ⟨hr,hc⟩ := twoBand_slab_operator_schur_budget u T hA hφ hm q g hσ (hL 0) (hL 1) (hL 2)
    exact switch_slab_budget μ (K u) h hh hb hr hc
  have hP (x y : TwoBandPoint) : ‖(S true).val x y‖ ≤ B*Z := by
    apply (switch_slab_pointwise (K true) h hh hb x y).trans
    change ‖twoBandSlabHopKernel true A φ m q g σ _ _ _ x y‖ ≤ B*Z
    unfold twoBandSlabHopKernel
    split_ifs
    · change ‖twoBandSlabTemporalFactor true φ m q x y * twoBandPeriodizedHop A q g σ _ _ _ _ _ _‖ ≤ _
      rw [norm_mul]
      apply (mul_le_of_le_one_left (norm_nonneg _) (twoBand_slab_temporal_factor_norm true φ hm.le q x y)).trans
      exact (ht r hr hr₁ A q y.1 x.2 y.2).2.2
    · simpa only [norm_zero] using mul_nonneg hB hZ
  let c := fun n : ℕ => switchedSlabCycle T hA hφ hm.le q g hσ (hL 0) (hL 1) (hL 2) h hh hb n/(n+1)
  have hu (n : ℕ) : ‖c n‖ ≤ (D*Z)*(ρ^2)^n := by
    have H := SlabKernel.closed_cycle_uniform_bound μ (S true) (S false) hrho (mul_nonneg hB hZ)
      (hs true).1 (hs false).1 (hs false).2 hP n
    have hd : (1:ℝ) ≤ ‖(n:ℂ)+1‖ := by
      rw [← Nat.cast_one (R:=ℂ),← Nat.cast_add,Complex.norm_natCast]
      exact_mod_cast Nat.le_add_left 1 n
    change ‖_ / ((n:ℂ)+1)‖ ≤ _
    rw [norm_div]
    apply ((div_le_self (norm_nonneg _) hd).trans H).trans_eq
    dsimp only [D]; ring
  have hs' := (summable_geometric_of_lt_one (sq_nonneg ρ) h2).mul_left (D*Z)
  have hn := hs'.of_nonneg_of_le (fun _ => norm_nonneg _) hu
  change ‖-(∑' n, c n)‖ ≤ _
  rw [norm_neg]
  apply ((norm_tsum_le_tsum_norm hn).trans (hn.tsum_le_tsum hu hs')).trans_eq
  rw [tsum_mul_left,tsum_geometric_of_lt_one (sq_nonneg ρ) h2]
  ring

/-- One normalization after averaging the depth jointly with the
background. The law may correlate them. The same uniform vacuum bound
works at every charge and allows every fixed extra inverse-depth power. -/
theorem switched_slab_average {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (T : ℝ) (L : Fin 3 → ℝ) (hL : ∀ i, 0 < L i) {κ m g c : ℝ}
    (hκ : 0 < κ) (hg : |g| < m) (hc : 0 < c) (r : X → ℝ) (hr : Measurable r)
    (htip : ∀ z, 0 < r z) (hmax : ∀ z, r z ≤ 1)
    (hmoment : Integrable (fun z => Real.exp (c/(r z)^3)) μ)
    (A : X → TwoBandPoint → Spatial →L[ℝ] ℝ) (hA : ∀ z, Continuous (A z))
    (φ : X → TwoBandPoint → ℝ) (hφ : ∀ z, Continuous (φ z))
    (hp : ∀ z t k x, A z (t,x+repairTorusMomentum (L 0) (L 1) (L 2) k) = A z (t,x))
    (q : ℝ) (h : ℝ → ℝ) (hh : Measurable h) (hb : ∀ t, |h t| ≤ 1)
    (n : ℕ) :
    let logZ := fun z => switchedSlabLog T (hA z) (hφ z) hg q
      (Real.sqrt_pos.mpr (mul_pos hκ (htip z))) (hL 0) (hL 1) (hL 2) h hh hb
    AEStronglyMeasurable logZ μ →
      Integrable (fun z => (1+(r z)⁻¹)^n * (Complex.exp (logZ z)).re) μ ∧
      Integrable (fun z => Complex.exp (logZ z)) μ ∧ 0 < ∫ z, (Complex.exp (logZ z)).re ∂μ := by
  intro logZ hmeas
  obtain ⟨C,hC,hlog⟩ := switched_slab_log_depth T L hL hκ hg
  have hB (z : X) : (logZ z).re ≤ C*(1+(Real.sqrt (r z))⁻¹^3) := by
    have h' := hlog (r z) (htip z) (hmax z) (hA z) (hφ z) q h hh hb
    exact (Complex.re_le_norm _).trans (h'.trans (by nlinarith))
  have hZ := Complex.continuous_exp.comp_aestronglyMeasurable hmeas
  have hx (z : X) := switched_slab_positive T (hA z) (hφ z) hg q (Real.sqrt_pos.mpr (mul_pos hκ (htip z)))
    (hL 0) (hL 1) (hL 2) h hh hb (hp z)
  have hpow (z : X) (k : ℕ) : 0 ≤ (1+(r z)⁻¹)^k := pow_nonneg (add_nonneg zero_le_one (inv_nonneg.mpr (htip z).le)) k
  have hbound (k : ℕ) (z : X) : (1+(r z)⁻¹)^k * Real.exp (logZ z).re ≤
      Real.exp (C+((k:ℝ)+C)^2/(4*c))*Real.exp (c/(r z)^3) := by
    apply le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hB z)) (hpow z k))
    exact ordered_torus_depth_domination hc (htip z) (hmax z) k
  have hi : Integrable (fun z => Complex.exp (logZ z)) μ := by
    apply (hmoment.const_mul _).mono' hZ
    apply ae_of_all; intro z
    simpa only [Complex.norm_exp,pow_zero,one_mul] using hbound 0 z
  refine ⟨?_,hi,?_⟩
  · apply (hmoment.const_mul _).mono' (((measurable_const.add hr.inv).pow_const n).aestronglyMeasurable.mul
      (Complex.continuous_re.comp_aestronglyMeasurable hZ))
    apply ae_of_all; intro z
    change ‖(1+(r z)⁻¹)^n*(Complex.exp (logZ z)).re‖ ≤ _
    rw [norm_mul,Real.norm_of_nonneg (hpow z n),Real.norm_of_nonneg (hx z).2.le,(hx z).1,Complex.ofReal_re]
    exact hbound n z
  · have : (fun z => (Complex.exp (logZ z)).re) = (fun z => Real.exp (logZ z).re) := by
      funext z; rw [(hx z).1,Complex.ofReal_re]
    have hreal : Integrable (fun z => (Complex.exp (logZ z)).re) μ := hi.re
    rw [this] at hreal ⊢
    exact integral_exp_pos hreal

end UV.SectorPlane
