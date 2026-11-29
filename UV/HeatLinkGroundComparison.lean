import UV.HeatLinkGroundBarrier

/-! Two-sided comparison against the same angular ground mode, including
the radial prefactor and the exact coefficient of the singular exponent. -/

noncomputable section
open Real Set Filter
open scoped Topology
namespace UV.HeatLinkGround

private theorem barrier_pos {d q κ r : ℝ} (hr : 0<r) : 0<barrier d q κ r :=
  mul_pos (rpow_pos_of_pos hr _) (exp_pos _)

private theorem barrier_zero {d : ℝ} (hd : 1<d) (q κ : ℝ) : barrier d q κ 0 = 0 := by
  have h : d/2≠0 := by linarith
  simp [barrier,zero_rpow h]

private theorem tip_cost {d r : ℝ} (hd : 1<d) (hr : r∈Icc 0 1) (κ : ℝ) :
    |κ*r*r^d| ≤ |κ| := by
  have h := rpow_le_one hr.1 hr.2 (zero_lt_one.trans hd).le
  rw [abs_mul,abs_mul,abs_of_nonneg hr.1,abs_of_nonneg (rpow_nonneg hr.1 _)]
  exact (mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) hr.1) h).trans
    (mul_le_of_le_one_right (abs_nonneg _) hr.2)

private theorem barrier_cont {d q : ℝ} (hd : 1<d) (hq : 0<q) (κ : ℝ) :
    ContinuousOn (barrier d q κ) (Icc 0 1) := by
  intro r hr
  rcases hr.1.eq_or_lt with hz|hp
  · subst r
    rw [ContinuousWithinAt,barrier_zero hd]
    have hd₂ : 0<d/2 := by linarith
    apply squeeze_zero' _ _ (by
      simpa [zero_rpow hd₂.ne'] using
        (((continuous_rpow_const hd₂.le).mul continuous_const).continuousWithinAt
          (x := (0:ℝ)) (s := Icc 0 1) |>.tendsto) :
        Tendsto (fun r : ℝ => r^(d/2)*exp |κ|) (𝓝[Icc 0 1] 0) (𝓝 0))
    · filter_upwards [self_mem_nhdsWithin] with r (hr : r ∈ Icc 0 1)
      exact mul_nonneg (rpow_nonneg hr.1 _) (exp_pos _).le
    · filter_upwards [self_mem_nhdsWithin] with r (hr : r ∈ Icc 0 1)
      apply mul_le_mul_of_nonneg_left _ (rpow_nonneg hr.1 _)
      apply exp_le_exp.mpr
      have hcost := (neg_le_abs (κ*r*r^d)).trans (tip_cost hd hr κ)
      have hdec := mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (div_nonneg hq.le (by linarith : 0≤d-1)))
        (div_nonneg hr.1 (rpow_nonneg hr.1 d))
      linarith only [hcost,hdec]
  · exact (barrier_gradient hd q κ hp).continuousAt.continuousWithinAt

private theorem difference_nonneg {s : ℝ} (U W U' W' V R : ℝ → ℝ) (c : ℝ) (hc : 0<c)
    (huc : ContinuousOn U (Icc 0 s)) (hwc : ContinuousOn W (Icc 0 s))
    (h₀ : c*W 0 ≤ U 0) (hs : c*W s ≤ U s)
    (hu : ∀ r ∈ Ioo 0 s, HasDerivAt U (U' r) r)
    (hu' : ∀ r ∈ Ioo 0 s, HasDerivAt U' (V r*U r) r)
    (hw : ∀ r ∈ Ioo 0 s, HasDerivAt W (W' r) r)
    (hw' : ∀ r ∈ Ioo 0 s, HasDerivAt W' ((V r-R r)*W r) r)
    (hVR : ∀ r ∈ Ioo 0 s, 0<V r ∧ R r*W r≤0) :
    ∀ r ∈ Icc 0 s, c*W r ≤ U r := by
  have H := UV.CollarEigenmode.scalar_barrier_principle (fun r => U r-c*W r) (fun r => U' r-c*W' r)
    (huc.sub (continuousOn_const.mul hwc)) (sub_nonneg.mpr h₀) (sub_nonneg.mpr hs)
    (fun r hr => (hu r hr).sub ((hw r hr).const_mul c)) (fun r hr hneg => by
      obtain ⟨hv,hres⟩ := hVR r hr
      refine ⟨_,?_,(hu' r hr).sub ((hw' r hr).const_mul c)⟩
      nlinarith only [mul_neg_of_pos_of_neg hv hneg,mul_nonpos_of_nonneg_of_nonpos hc.le hres])
  exact fun r hr => sub_nonneg.mp (H r hr)

/-- The interval ground-state estimate needs only a positive classical
solution with zero tip trace. No tail estimate is assumed of that mode. -/
theorem angular_ground_density {d q E : ℝ} (hd : 1<d) (hq : 0<q) (u g : ℝ → ℝ)
    (huc : ContinuousOn u (Icc 0 1)) (hz : u 0=0) (hp : ∀ r ∈ Ioo 0 1, 0<u r)
    (hu : ∀ r ∈ Ioo 0 1, HasDerivAt u (g r) r)
    (hg : ∀ r ∈ Ioo 0 1, HasDerivAt g ((potential d q r-E)*u r) r) :
    ∃ a b : ℝ, 0<a ∧ 0<b ∧ ∀ᶠ r in 𝓝[>] (0:ℝ),
      a*(r^d*exp (-(2*q/(d-1))*r^(-(d-1)))) ≤ u r^2 ∧
      u r^2 ≤ b*(r^d*exp (-(2*q/(d-1))*r^(-(d-1)))) := by
  let k := E/(2*q*(d+1))
  have hden : 0<2*q*(d+1) := by have := zero_lt_one.trans hd; positivity
  have hk : 2*q*k*(d+1)=E := by dsimp [k]; field_simp
  have hleft : 2*q*(k-1)*(d+1)-E<0 := by nlinarith only [hk,hden]
  have hright : 0<2*q*(k+1)*(d+1)-E := by nlinarith only [hk,hden]
  have hgood := (potential_gap hd hq E).and (((residual_tip hd q (k-1) E).eventually_lt_const hleft).and
    ((residual_tip hd q (k+1) E).eventually_const_lt hright))
  obtain ⟨δ,hδ,hbound⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp hgood
  let s := min δ (1/2)
  have hs : 0<s := lt_min hδ (by norm_num)
  have hs₁ : s<1 := (min_le_right ..).trans_lt (by norm_num)
  let l := u s/barrier d q (k-1) s
  let v := u s/barrier d q (k+1) s
  have hl : 0<l := div_pos (hp s ⟨hs,hs₁⟩) (barrier_pos hs)
  have hv : 0<v := div_pos (hp s ⟨hs,hs₁⟩) (barrier_pos hs)
  have sub : Icc 0 s ⊆ Icc 0 1 := Icc_subset_Icc_right hs₁.le
  have sub' : Ioo 0 s ⊆ Ioo 0 1 := Ioo_subset_Ioo le_rfl hs₁.le
  have prop (r) (hr : r ∈ Ioo 0 s) := hbound (show r ∈ Ioc 0 δ from ⟨hr.1,hr.2.le.trans (min_le_left ..)⟩)
  have low := difference_nonneg u (barrier d q (k-1)) g (fun r => slope d q (k-1) r*barrier d q (k-1) r)
    (fun r => potential d q r-E) (residual d q (k-1) E) l hl (huc.mono sub) ((barrier_cont hd hq _).mono sub)
    (by simp [hz,barrier_zero hd]) (by dsimp [l]; rw [div_mul_cancel₀ _ (barrier_pos hs).ne'])
    (fun r hr => hu r (sub' hr)) (fun r hr => hg r (sub' hr))
    (fun _ hr => barrier_gradient hd q (k-1) hr.1) (fun _ hr => barrier_laplacian hd q (k-1) E hr.1)
    (fun r hr => ⟨(prop r hr).1,mul_nonpos_of_nonpos_of_nonneg (prop r hr).2.1.le (barrier_pos hr.1).le⟩)
  have high := difference_nonneg (fun r => -u r) (fun r => -barrier d q (k+1) r)
    (fun r => -g r) (fun r => -(slope d q (k+1) r*barrier d q (k+1) r))
    (fun r => potential d q r-E) (residual d q (k+1) E) v hv (huc.mono sub).neg ((barrier_cont hd hq _).mono sub).neg
    (by simp [hz,barrier_zero hd]) (by dsimp [v]; rw [mul_neg,div_mul_cancel₀ _ (barrier_pos hs).ne'])
    (fun r hr => (hu r (sub' hr)).neg) (fun r hr => by simpa only [mul_neg] using (hg r (sub' hr)).neg)
    (fun r hr => (barrier_gradient hd q (k+1) hr.1).neg)
    (fun r hr => by simpa only [mul_neg] using (barrier_laplacian hd q (k+1) E hr.1).neg)
    (fun r hr => ⟨(prop r hr).1,mul_nonpos_of_nonneg_of_nonpos (prop r hr).2.2.le (neg_nonpos.mpr (barrier_pos hr.1).le)⟩)
  let base := fun r : ℝ => r^d*exp (-(2*q/(d-1))*r^(-(d-1)))
  have exactSq (κ r : ℝ) (hr : 0<r) : barrier d q κ r^2 = base r*exp (-2*(κ*r*r^d)) := by
    rw [barrier,mul_pow,←Real.rpow_mul_natCast hr.le,←exp_nat_mul]
    dsimp [base]
    rw [mul_assoc (r^d) (exp _) (exp _),←exp_add,Real.rpow_neg hr.le,rpow_sub hr,rpow_one,inv_div]
    norm_num
    ring_nf
    simp
  refine ⟨l^2*exp (-2*|k-1|),v^2*exp (2*|k+1|),by positivity,by positivity,?_⟩
  filter_upwards [Ioo_mem_nhdsGT hs] with r hr
  have hin := Ioo_subset_Icc_self hr
  have h01 := sub hin
  have hb : 0≤base r := mul_nonneg (rpow_nonneg hr.1.le _) (exp_pos _).le
  have hlo := pow_le_pow_left₀ (mul_nonneg hl.le (barrier_pos hr.1).le) (low r hin) 2
  have hup := pow_le_pow_left₀ (hp r (sub' hr)).le (show u r≤v*barrier d q (k+1) r by linarith only [high r hin]) 2
  rw [mul_pow,exactSq _ _ hr.1] at hlo hup
  have h₁ := exp_le_exp.mpr (show -2*|k-1| ≤ -2*((k-1)*r*r^d) by linarith only [(le_abs_self _).trans (tip_cost hd h01 (k-1))])
  have h₂ := exp_le_exp.mpr (show -2*((k+1)*r*r^d) ≤ 2*|k+1| by linarith only [(neg_le_abs _).trans (tip_cost hd h01 (k+1))])
  exact ⟨by dsimp [base] at *; nlinarith only [hlo,mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₁ hb) (sq_nonneg l)],
    by dsimp [base] at *; nlinarith only [hup,mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₂ hb) (sq_nonneg v)]⟩

end UV.HeatLinkGround
