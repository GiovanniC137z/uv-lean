import UV.RadialWardBand

/-! A ball of radius proportional to the hard scale witnesses the
quadratic divergence. Extended integrals allow even locally singular
integrands and require no measurable choice of a tangent direction. -/
noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology Matrix.Norms.Elementwise RealInnerProductSpace
namespace UV.SectorPlane.RadialWard

open scoped ENNReal

theorem normal_unit (p : DiracMomentum) : ∃ n : UnitVector DiracMomentum, ⟪n.val,p⟫ = 0 := by
  by_cases h : p 0 = 0 ∧ p 1 = 0
  · refine ⟨⟨EuclideanSpace.single 0 (1:ℝ),by simp⟩,?_⟩
    simp [diracMomentum_inner,EuclideanSpace.single_apply,h.1]
  let w : DiracMomentum := WithLp.toLp 2 ![-p 1,p 0,0,0]
  have hw : w ≠ 0 := by
    intro hz
    have h₀ := congrArg (fun x : DiracMomentum => x 0) hz
    have h₁ := congrArg (fun x : DiracMomentum => x 1) hz
    exact h ⟨by simpa [w] using h₁, by simpa [w] using h₀⟩
  have he : ⟪w,p⟫ = 0 := by
    rw [diracMomentum_inner]
    change -p 1 * p 0 + p 0 * p 1 + 0 * p 2 + 0 * p 3 = 0
    ring
  refine ⟨⟨‖w‖⁻¹ • w, norm_smul_inv_norm hw⟩,?_⟩
  simp [real_inner_smul_left,he]

def BallGrowth (j : ℕ) (f : DiracMomentum → ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ R : ℝ in atTop,
    ENNReal.ofReal (c * R^j) ≤ ∫⁻ k in Metric.ball (0:DiracMomentum) R, ENNReal.ofReal (f k)

abbrev QuadraticGrowth := BallGrowth 2
abbrev CubicGrowth := BallGrowth 3

theorem BallGrowth.diverges {j : ℕ} (hj : j ≠ 0) {f : DiracMomentum → ℝ} (h : BallGrowth j f) :
    ¬ Integrable f := by
  rintro hi
  obtain ⟨c,hc,hg⟩ := h
  have hf := hi.hasFiniteIntegral
  have ht := (tendsto_pow_atTop hj).const_mul_atTop hc
  obtain ⟨R,hR,hb⟩ := (hg.and (ht.eventually (eventually_gt_atTop
    (∫⁻ k, ‖f k‖ₑ).toReal))).exists
  apply hb.not_ge
  apply (ENNReal.ofReal_le_iff_le_toReal hf.ne).mp
  refine hR.trans ((setLIntegral_le_lintegral _ _).trans (lintegral_mono fun k => ?_))
  rw [←ofReal_norm_eq_enorm]
  exact ENNReal.ofReal_le_ofReal (le_abs_self _)

theorem QuadraticGrowth.diverges {f : DiracMomentum → ℝ} (h : QuadraticGrowth f) :
    ¬ Integrable f := BallGrowth.diverges (by decide) h

theorem growth_of_band {p j : ℕ} (hdeg : p+j = 4) (n : UnitVector DiracMomentum) {f : DiracMomentum → ℝ}
    {d : ℝ} (hd : 0 < d) (he : ∀ᶠ q in rays n, d ≤ q.1^p * f (base q)) :
    BallGrowth j f := by
  obtain ⟨pa,hpa,δ,hδ,hb⟩ := Metric.eventually_prod_nhds_iff.mp he
  obtain ⟨R,hR⟩ := eventually_atTop.mp hpa
  let a := min 1 δ
  have ha : 0 < a := lt_min zero_lt_one hδ
  let v := volume.real (Metric.ball (0:DiracMomentum) 1)
  have hv : 0 < v := by
    unfold v
    rw [fourDimensional_unitBall_volume]
    positivity
  refine ⟨d*a^4*v/2^j,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (2*R),eventually_gt_atTop 0] with S hS hs
  let T := S/2
  have ht : 0 < T := half_pos hs
  let B := Metric.ball (T • n.val) (a*T)
  have hsub : B ⊆ Metric.ball (0:DiracMomentum) S := by
    intro k hk
    rw [Metric.mem_ball]
    have hn : dist (T • n.val) 0 = T := by simp [norm_smul,abs_of_pos ht,n.property]
    have hk' : dist k (T • n.val) < a*T := hk
    have hle : a*T ≤ T := mul_le_of_le_one_left ht.le (min_le_left _ _)
    linarith [dist_triangle k (T • n.val) 0,show T=S/2 from rfl]
  have hlocal (k : DiracMomentum) (hk : k ∈ B) : d / T^p ≤ f k := by
    have heq : T⁻¹ • k - n.val = T⁻¹ • (k - T • n.val) := by
      rw [smul_sub, ←mul_smul,inv_mul_cancel₀ ht.ne',one_smul]
    have hdist : dist (T⁻¹ • k) n.val < δ := by
      rw [dist_eq_norm_sub,heq,norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos ht,←div_eq_inv_mul]
      apply (div_lt_iff₀ ht).mpr
      exact (show ‖k-T • n.val‖ < a*T by simpa [B,Metric.mem_ball,dist_eq_norm_sub] using hk).trans_le
        (mul_le_mul_of_nonneg_right (min_le_right _ _) ht.le)
    have h := hb (hR T (by unfold T; linarith)) hdist
    change d ≤ T^p * f (T • (T⁻¹ • k)) at h
    rw [smul_inv_smul₀ ht.ne',mul_comm] at h
    exact (div_le_iff₀ (by positivity)).mpr h
  have hvol : volume.real B = (a*T)^4*v := by
    rw [measureReal_def, Measure.addHaar_ball volume _ (by positivity : 0 ≤ a*T), ENNReal.toReal_mul]
    simp only [finrank_euclideanSpace,Fintype.card_fin,ENNReal.toReal_ofReal (by positivity : 0 ≤ (a*T)^4)]
    rfl
  calc
    _ = ∫⁻ _ in B, ENNReal.ofReal (d / T^p) := by
      rw [setLIntegral_const, ←ENNReal.ofReal_toReal (measure_ball_lt_top.ne : volume B ≠ ⊤),
        ←measureReal_def,hvol,← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [mul_pow,show T^4 = T^p*T^j by rw [←pow_add,hdeg],show T^j = S^j/2^j by exact div_pow _ _ _]
      field_simp
    _ ≤ ∫⁻ k in B, ENNReal.ofReal (f k) :=
      setLIntegral_mono' measurableSet_ball (fun k hk => ENNReal.ofReal_le_ofReal (hlocal k hk))
    _ ≤ _ := lintegral_mono_set hsub

theorem quadratic_of_band (n : UnitVector DiracMomentum) {f : DiracMomentum → ℝ}
    {d : ℝ} (hd : 0 < d) (he : ∀ᶠ q in rays n, d ≤ q.1^2 * f (base q)) :
    QuadraticGrowth f := growth_of_band (by decide) n hd he

end UV.SectorPlane.RadialWard
