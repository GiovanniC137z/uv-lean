import UV.PairPlaneAsymptotic

noncomputable section
namespace UV.PairPlane
open MeasureTheory MeasureTheory.Measure Set Metric Real Filter
open scoped RealInnerProductSpace ENNReal Topology ComplexConjugate
variable {d : ℕ} {L t x : ℝ}

def diagonal (d : ℕ) (L m : ℝ) (i : Fin 4) (k : DiracMomentum) :=
  radialScalarHessian (fun u => Phi d L (m^2+u)) k i i

theorem mass_pos (d : ℕ) (hL : 0 < L) : 0 < mass d L := by
  have hd : 0 < dim d - 1 := by unfold dim; linarith [Nat.cast_nonneg (α:=ℝ) d]
  exact div_pos (by unfold dim; positivity) (mul_pos hd (sq_pos_of_pos hL))

theorem diagonal_cone (d : ℕ) (hL : 0 < L) (m : ℝ) :
    ∃ R : ℝ, ∀ k : DiracMomentum, R ≤ ‖k‖^2 → ∀ i : Fin 4, ‖k‖^2 ≤ 2*(k i)^2 →
      mass d L/2 ≤ ‖k‖^4 * diagonal d L m i k := by
  have hm := mass_pos d hL
  have h2 := (moment_limit d 2 hL (sq_nonneg m)).eventually
    (gt_mem_nhds (by linarith : mass d L < 5*mass d L/4))
  have h3 := (moment_limit d 3 hL (sq_nonneg m)).eventually
    (lt_mem_nhds (by linarith : 7*mass d L/8 < mass d L))
  obtain ⟨R,hR⟩ := eventually_atTop.1 ((eventually_gt_atTop 0).and (h2.and h3))
  refine ⟨R,fun k hk i hi => ?_⟩
  obtain ⟨hp,hq,hr⟩ := hR (‖k‖^2) hk
  rw [diagonal,radialScalarHessian_eq (fun _ => shifted_deriv d hL (sq_nonneg m))
    (fun _ => shifted_second d hL (sq_nonneg m)) _ hp,if_pos rfl]
  have hu : 0 < ‖k‖^4 * moment d L 3 (m^2+‖k‖^2) := by
    have h : 0 < (‖k‖^2)^3 * moment d L 3 (m^2+‖k‖^2) := lt_trans (by positivity) hr
    exact mul_pos (by nlinarith [sq_pos_of_pos hp])
      (pos_of_mul_pos_right h (by positivity))
  linarith [mul_le_mul_of_nonneg_left hi hu.le]

def patch (i : Fin 4) (r : ℝ) := ball (EuclideanSpace.single i r : DiracMomentum) (r/8)

theorem patch_cone (i : Fin 4) {r : ℝ} (hr : 0 < r) {k : DiracMomentum} (hk : k ∈ patch i r) :
    r/2 ≤ ‖k‖ ∧ ‖k‖ ≤ 2*r ∧ ‖k‖^2 ≤ 2*(k i)^2 := by
  let a : DiracMomentum := EuclideanSpace.single i r
  have he : ‖a‖ = r := by simp [a,abs_of_pos hr]
  have hd : ‖k-a‖ < r/8 := by simpa [patch,mem_ball,dist_eq_norm,a] using hk
  have hl := norm_sub_norm_le a k
  rw [norm_sub_rev] at hl
  have hb : ‖k‖ ≤ 9*r/8 := by linarith [norm_sub_norm_le k a]
  have hc := PiLp.norm_apply_le (k-a) i
  simp [a,Real.norm_eq_abs] at hc
  have hi : 7*r/8 ≤ k i := by
    have : |k i-r| ≤ ‖k-a‖ := hc
    linarith [neg_le_abs (k i-r)]
  refine ⟨by linarith,by linarith,?_⟩
  nlinarith [pow_le_pow_left₀ (norm_nonneg _) hb 2,pow_le_pow_left₀ (by positivity) hi 2]


theorem diagonal_not_integrable (d : ℕ) (hL : 0 < L) (m : ℝ) (i : Fin 4) :
    ¬ Integrable (diagonal d L m i) := by
  intro hi
  let f := fun k => ‖diagonal d L m i k‖
  have hf : Integrable f := hi.norm
  have hlim : Tendsto (fun r => ∫ k, (patch i r).indicator f k) atTop (𝓝 0) := by
    have ht : Tendsto (fun r => ∫ k, (patch i r).indicator f k) atTop
        (𝓝 (∫ _ : DiracMomentum, (0:ℝ))) := by
      refine tendsto_integral_filter_of_dominated_convergence f
        (.of_forall fun r => (hf.indicator measurableSet_ball).aestronglyMeasurable)
        (.of_forall fun r => ae_of_all _ fun k => ?_) hf ?_
      · by_cases hk : k ∈ patch i r
        · rw [indicator_of_mem hk,Real.norm_of_nonneg (show 0 ≤ f k from norm_nonneg _)]
        rw [indicator_of_notMem hk,norm_zero]; exact norm_nonneg _
      filter_upwards with k
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_gt_atTop (2*‖k‖)] with r hr
      have hn : k ∉ patch i r := by
        intro hk
        linarith [(patch_cone i (by linarith [norm_nonneg k] : 0 < r) hk).1]
      exact (indicator_of_notMem hn _).symm
    simpa using ht
  obtain ⟨R,hR⟩ := diagonal_cone d hL m
  let V := volume.real (ball (0:DiracMomentum) 1)
  have hv : 0 < V := ENNReal.toReal_pos (measure_ball_pos volume _ zero_lt_one).ne' measure_ball_ne_top
  have hm := mass_pos d hL
  have h : V*mass d L/(2*16*8^4) ≤ (0:ℝ) := by
    apply ge_of_tendsto hlim
    filter_upwards [eventually_gt_atTop (0:ℝ),eventually_ge_atTop (2*√R)] with r hr hR'
    have ht : R ≤ (r/2)^2 := (Real.sqrt_le_iff.mp (by linarith : √R ≤ r/2)).2
    rw [integral_indicator (show MeasurableSet (patch i r) from measurableSet_ball)]
    let c := mass d L/(2*(2*r)^4)
    have hc : IntegrableOn (fun _ : DiracMomentum => c) (patch i r) :=
      integrableOn_const measure_ball_lt_top.ne
    have he : (∫ _ in patch i r, c) = V*mass d L/(2*16*8^4) := by
      rw [setIntegral_const,smul_eq_mul,measureReal_def,patch,
        Measure.addHaar_ball volume _ (by positivity),finrank_euclideanSpace_fin,
        ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity)]
      unfold c V
      rw [measureReal_def]
      field_simp
      ring
    rw [←he]
    apply setIntegral_mono_on hc hf.integrableOn measurableSet_ball
    intro k hk
    obtain ⟨hl,hu,hang⟩ := patch_cone i hr hk
    have hb := hR k (ht.trans (pow_le_pow_left₀ (by positivity) hl 2)) i hang
    have hq := hb.trans (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hu 4)
      (le_abs_self _) (by
        by_contra! h
        exact (not_lt.mpr (le_trans (by positivity : 0 ≤ mass d L/2) hb))
          (mul_neg_of_pos_of_neg (pow_pos (lt_of_lt_of_le (by positivity) hl) _) h))
        (by positivity))
    unfold c f
    rw [Real.norm_eq_abs,div_le_iff₀ (by positivity)]
    linarith
  exact (by positivity : 0 < V*mass d L/(2*16*8^4)).not_ge h

end UV.PairPlane
