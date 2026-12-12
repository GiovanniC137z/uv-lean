import UV.SpinorSpectralGauge

noncomputable section
namespace UV.SpinorSpectral
open MeasureTheory MeasureTheory.Measure Set Filter Real Metric
open scoped Topology RealInnerProductSpace

def difference (F : DiracMomentum → ℝ) (q k : DiracMomentum) :=
  F (k+q)+F (k-q)-2*F k

theorem transverse_patch {q v k : DiracMomentum} (hq : q ≠ 0)
    (hv : ‖v‖=1) (ho : ⟪q,v⟫ = 0) {r : ℝ} (hr : 0<r)
    (hk : k ∈ ball (r • v) (r/4)) :
    r/2 ≤ ‖k‖ ∧ ‖k‖ ≤ 2*r ∧ (⟪k,q⟫/(‖k‖*‖q‖))^2 ≤ 1/4 := by
  rw [mem_ball,dist_eq_norm] at hk
  have a : ‖r • v‖ = r := by rw [norm_smul,hv,mul_one,Real.norm_of_nonneg hr.le]
  have d := norm_sub_norm_le (r • v) k
  rw [norm_sub_rev] at d
  have lo : r/2 ≤ ‖k‖ := by linarith
  refine ⟨lo,by linarith [norm_sub_norm_le k (r • v)],?_⟩
  have h := abs_real_inner_le_norm (k - r • v) q
  rw [inner_sub_left,real_inner_smul_left,real_inner_comm q v,ho,mul_zero,sub_zero] at h
  have hp := norm_pos_iff.mpr hq
  have kp := lt_of_lt_of_le (half_pos hr) lo
  have H : |⟪k,q⟫/(‖k‖*‖q‖)| ≤ 1/2 := by
    rw [abs_div,abs_of_pos (mul_pos kp hp),div_le_iff₀ (mul_pos kp hp)]
    apply h.trans
    nlinarith [mul_le_mul_of_nonneg_right (show ‖k-r • v‖ ≤ ‖k‖/2 by linarith) hp.le]
  nlinarith [sq_abs (⟪k,q⟫/(‖k‖*‖q‖)),pow_le_pow_left₀ (abs_nonneg _) H 2]

theorem Data.cone {μ : Measure ℝ} [IsFiniteMeasure μ] {a : ℝ → ℝ}
    (D : Data μ a) {b : ℝ} (hb : 0<b) (c : ℝ) {q : DiracMomentum} (hq : q ≠ 0)
    (R : ℝ) :
    ¬ IntegrableOn (difference (symbol (weight μ a b) c) q) (momentumExterior R) := by
  let F := symbol (weight μ a b) c
  let f := difference F q
  intro hi
  have hf : IntegrableOn (fun k => ‖f k‖) (momentumExterior R) := hi.norm
  have hq' := norm_pos_iff.mpr hq
  have lim := D.transfer hb c hq (k:=fun k => k) (l:=comap (fun k : DiracMomentum => ‖k‖) atTop)
    tendsto_comap
  obtain ⟨B,hB⟩ := eventually_atTop.1 (eventually_comap.mp
    (lim.eventually (lt_mem_nhds (show -(‖q‖^2)<0 by simp; positivity))))
  obtain ⟨v,hv,ho⟩ := euclidean_four_exists_unit_orthogonal q hq
  let V := volume.real (ball (0:DiracMomentum) 1)
  have hv' : 0 < V := ENNReal.toReal_pos (measure_ball_pos volume _ zero_lt_one).ne' measure_ball_ne_top
  let A := ∫ k in momentumExterior R, ‖f k‖
  have inf : Tendsto (fun r : ℝ => V*‖q‖^2/(4*4^4) * r^2) atTop atTop :=
    (tendsto_pow_atTop (by decide : 2 ≠ 0)).const_mul_atTop (by positivity)
  obtain ⟨r,hr,h₁,h₂,h₃⟩ := ((eventually_gt_atTop (0:ℝ)).and
    ((eventually_gt_atTop (2*R)).and ((eventually_gt_atTop (2*B)).and
      (inf.eventually (eventually_gt_atTop A))))).exists
  let s := ball (r • v) (r/4)
  have sub : s ⊆ momentumExterior R := by
    intro k hk
    exact lt_of_lt_of_le (by linarith : R < r/2) (transverse_patch hq hv ho hr hk).1
  have h₄ : (∫ k in s, ‖f k‖) ≤ A :=
    setIntegral_mono_set hf (.of_forall fun _ => norm_nonneg _) (.of_forall fun _ h => sub h)
  have h₅ : (∫ _ in s, ‖q‖^2/(2*r)^2) = V*‖q‖^2/(4*4^4)*r^2 := by
    rw [setIntegral_const,smul_eq_mul,measureReal_def]
    unfold s V
    rw [Measure.addHaar_ball volume _ (by positivity),finrank_euclideanSpace_fin,
      ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity),measureReal_def]
    field_simp
    ring
  apply h₃.not_ge
  rw [←h₅]
  refine le_trans (setIntegral_mono_on (integrableOn_const measure_ball_lt_top.ne)
    (hf.mono_set sub) measurableSet_ball ?_) h₄
  intro k hk
  obtain ⟨lo,hi,ha⟩ := transverse_patch hq hv ho hr hk
  have h := hB ‖k‖ (by linarith) k rfl
  change -(‖q‖^2) < ‖k‖^2*f k-4*‖q‖^2*(1-2*(⟪k,q⟫/(‖k‖*‖q‖))^2) at h
  rw [div_le_iff₀ (by positivity),mul_comm]
  apply le_trans _ (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hi 2) (le_abs_self (f k))
    (by
      have hh : 0 < ‖k‖^2*f k := by
        nlinarith [mul_le_mul_of_nonneg_left ha (sq_nonneg ‖q‖),sq_pos_of_pos hq']
      exact (pos_of_mul_pos_right hh (sq_nonneg _)).le) (by positivity))
  nlinarith [mul_le_mul_of_nonneg_left ha (sq_nonneg ‖q‖)]

end UV.SpinorSpectral
