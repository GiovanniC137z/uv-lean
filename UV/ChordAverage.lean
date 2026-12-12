import UV.ChordMixedBudget
import UV.ChordFinishLaw
import UV.ChordFinishDerivative

/-! Averaging a field-dependent response. The common radial margin absorbs
the inverse moments of the Maxwell fields and the determinant's exponential. -/
noncomputable section
namespace UV.RelativeSoft.Chord
open MeasureTheory Set Filter Real UV.HeatLinkMarks UV.FurtherCurvatureShell UV.WilsonCharge
open scoped ContDiff Topology
attribute [local instance] Measure.Subtype.measureSpace

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {d m : ℝ}

theorem average (hd : 0<d) (hm : 0<m) (b : DepthPoint × Ω → Background)
    (ma : Measurable (fun p : (DepthPoint × Ω) × OSFourSpace => (b p.1).A p.2))
    (hp : ∀ y, LatticePeriodic (boxBasis hd) (b y).A) (hs : ∀ y, (b y).σ^2 = y.1.val)
    (mb : Measurable (fun y => (b y).R))
    (mom : ∀ p : ℕ, ∃ C : ℝ, ∃ k : ℕ, ∀ r : DepthPoint, Integrable (fun X => (b (r,X)).R ^ p) P ∧
      (∫ X, (b (r,X)).R ^ p ∂P) ≤ C * (r.val⁻¹)^k)
    {ρ : DepthPoint → ℝ} (mr : Measurable ρ) {a K : ℝ} (ha : 0<a)
    (cap : ∀ r : DepthPoint, ‖ρ r‖ ≤ K*(r.val^4*exp (-a*(r.val⁻¹)^3)))
    (response : ∀ (T : ℝ) (n : ℕ), ∃ C D : ℝ, 0≤C ∧ 0≤D ∧ ∃ p : ℕ,
      ∀ (u : Background), LatticePeriodic (boxBasis hd) u.A →
      let f := fun e => chordDet hd u.hs e m u.ha.continuous
      ContDiff ℝ ∞ f ∧ ∀ e : ℝ, ‖e‖ ≤ T → ‖iteratedDeriv n f e‖ ≤ C*scale u T^p*exp (D/u.σ^4)) :
    let W := fun (e : ℝ) (y : DepthPoint × Ω) =>
      ρ y.1 • chordDet hd (b y).hs e m (b y).ha.continuous
    let μ := volume.prod P
    ContDiff ℝ ∞ (fun e => ∫ y,W e y ∂μ) ∧ ∀ (n : ℕ) (e : ℝ),
      Integrable (fun y => iteratedDeriv n (fun v => W v y) e) μ ∧
      iteratedDeriv n (fun v => ∫ y,W v y ∂μ) e=∫ y,iteratedDeriv n (fun v => W v y) e ∂μ := by
  intro W μ
  have ms : Measurable (fun y => (b y).σ) := by
    have eq (y) : (b y).σ = √y.1.val := by rw [←hs,Real.sqrt_sq (b y).hs.1.le]
    simp_rw [eq]
    fun_prop
  apply averaged_local_orders
  · intro e
    exact ((mr.comp measurable_fst).smul (chordDet_measurable (B:=fun y => (b y).A) hd hm ms (fun y => (b y).hs)
      (measurable_const (a:=e)) ma (fun y => (b y).ha) hp)).aestronglyMeasurable
  · obtain ⟨_,_,_,_,_,H⟩ := response 0 0
    exact ae_of_all _ fun y => contDiff_const.smul (H (b y) (hp y)).1
  intro n T
  obtain ⟨C,D,hC,hD,p,H⟩ := response T n
  have h := mixed _ (fun y => (b y).hr) mb p (mom p) ha hD
  refine ⟨_,h.const_mul (K*C*(2+‖T‖)^p),ae_of_all _ fun y e he => ?_⟩
  obtain ⟨smooth,est⟩ := H (b y) (hp y)
  change ‖iteratedDeriv n (ρ y.1 • (fun t => chordDet hd (b y).hs t m (b y).ha.continuous)) e‖ ≤ _
  rw [iteratedDeriv_const_smul ((contDiff_infty.mp smooth n).contDiffAt) (ρ y.1),norm_smul]
  let r := y.1.val
  have hr : 1≤r⁻¹ := one_le_inv₀ y.1.property.1 |>.mpr y.1.property.2
  have hr' := zero_le_one.trans hr
  have hb := (b y).hr
  have hb' := zero_le_one.trans hb
  have bound : scale (b y) T ≤ (2+‖T‖)*r⁻¹*(b y).R := by
    unfold scale
    rw [hs]
    have t := one_le_mul_of_one_le_of_one_le hr hb
    have aux := mul_le_mul_of_nonneg_left t (norm_nonneg T)
    change (b y).R + ‖T‖ + r⁻¹ ≤ _
    nlinarith [mul_le_mul_of_nonneg_right hr hb',mul_le_mul_of_nonneg_left hb hr']
  have u := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (zero_le_one.trans (scale_one (b y) T)) bound p) hC)
    (exp_pos (D/(b y).σ^4)).le
  apply (mul_le_mul (cap y.1) ((est e he).trans u) (norm_nonneg _)
    ((norm_nonneg _).trans (cap _))).trans_eq
  have q : D/(b y).σ^4 = D*(y.1.val⁻¹)^2 := by
    rw [show (b y).σ^4 = ((b y).σ^2)^2 by ring,hs,div_eq_mul_inv,inv_pow]
  dsimp only [r]
  rw [q,exp_add,mul_pow,mul_pow]
  ring

end UV.RelativeSoft.Chord
