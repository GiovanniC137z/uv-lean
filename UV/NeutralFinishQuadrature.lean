import UV.NeutralFinishFK

/-! Convergence on a moving block of the common dyadic mesh. -/
noncomputable section
namespace UV.OpticalPairVolume
open Real MeasureTheory Set Filter
open UV.SeamResummed UV.NeutralTipPair
open scoped ENNReal Topology
open private UV.SeamAngular.mesh_zero from UV.ContinueSeamClockLimit
open private tilt tilt_small log_err from UV.NeutralFinishPaths

private theorem window_sum {T a b : ℝ} (hT : 0 < T) {f : ℝ → ℝ} (cf : ContinuousOn f (Icc 0 T))
    (x : ℕ→ℕ→ℝ) (k : ℕ→ℕ) (cap : ∀ n,k n≤2^n)
    (loc : ∀ n i,i≤k n → x n i∈Icc 0 T) (step : ∀ n i,x n i-x n (i+1)=T/2^n)
    (ea : Tendsto (fun n => x n (k n)) atTop (𝓝 a)) (eb : Tendsto (fun n => x n 0) atTop (𝓝 b)) :
    Tendsto (fun n => ∑ i ∈ Finset.range (k n),T/2^n*f (x n i)) atTop (𝓝 (∫ t in a..b,f t)) := by
  have ia := isClosed_Icc.mem_of_tendsto ea (.of_forall fun n => loc n _ le_rfl)
  have ib := isClosed_Icc.mem_of_tendsto eb (.of_forall fun n => loc n _ (Nat.zero_le _))
  have c : ContinuousOn (fun x => ∫ t in (0:ℝ)..x,f t) (Icc 0 T) := by
    rw [←uIcc_of_le hT.le]
    apply intervalIntegral.continuousOn_primitive_interval
    rw [uIcc_of_le hT.le]
    exact cf.integrableOn_Icc
  have ii (x) (hx : x ∈ Icc 0 T) : IntervalIntegrable f volume (0:ℝ) x :=
    (cf.mono (Icc_subset_Icc_right hx.2)).intervalIntegrable_of_Icc hx.1
  have lim : Tendsto (fun n => ∫ t in x n (k n)..x n 0,f t) atTop (𝓝 (∫ t in a..b,f t)) := by
    have la := (c a ia).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ea
      (.of_forall fun n => loc n _ le_rfl))
    have lb := (c b ib).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ eb
      (.of_forall fun n => loc n _ (Nat.zero_le _)))
    rw [←intervalIntegral.integral_interval_sub_left (ii b ib) (ii a ia)]
    exact (lb.sub la).congr fun n => intervalIntegral.integral_interval_sub_left
      (ii _ (loc n _ (Nat.zero_le _))) (ii _ (loc n _ le_rfl))
  suffices aux : Tendsto (fun n => (∑ i ∈ Finset.range (k n),T/2^n*f (x n i)) -
      (∫ t in x n (k n)..x n 0,f t)) atTop (𝓝 0) by
    simpa only [sub_add_cancel,zero_add] using aux.add lim
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let η := ε / 2 / T
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨δ,hδ,hu⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous cf) η hη
  filter_upwards [(UV.SeamAngular.mesh_zero T).eventually_lt_const hδ] with n hn
  let a := x n
  have hm : 0 < T / 2 ^ n := by positivity
  have hab (i : ℕ) : a (i+1) ≤ a i := sub_nonneg.mp ((step n i).symm ▸ hm.le)
  have sub (i : ℕ) (hi : i < k n) : Icc (a (i+1)) (a i) ⊆ Icc 0 T :=
    Icc_subset_Icc (loc n _ (Nat.succ_le_of_lt hi)).1 (loc n _ hi.le).2
  have hi (i : ℕ) (hi : i < k n) : IntervalIntegrable f volume (a (i+1)) (a i) :=
    (cf.mono (sub i hi)).intervalIntegrable_of_Icc (hab i)
  have hs : ∑ i ∈ Finset.range (k n), (∫ t in a (i+1)..a i, f t) =
      ∫ t in a (k n)..a 0, f t := by
    have e := intervalIntegral.sum_integral_adjacent_intervals (a:=a) (n:=k n) (f:=f)
      (μ:=volume) (fun i h => (hi i h).symm)
    simp_rw [intervalIntegral.integral_symm (a _) (a (_+1)), Finset.sum_neg_distrib,
      e, ← intervalIntegral.integral_symm]
  change dist ((∑ i ∈ Finset.range (k n), T/2^n*f (a i)) - (∫ t in a (k n)..a 0,f t)) 0<_
  rw [dist_zero_right, ← hs, ← Finset.sum_sub_distrib]
  apply lt_of_le_of_lt (norm_sum_le ..)
  calc
    _ ≤ ∑ _i ∈ Finset.range (k n), η * (T / 2 ^ n) := by
      apply Finset.sum_le_sum
      intro i hi'
      have hit := Finset.mem_range.mp hi'
      have diff := step n i
      change a i - a (i+1) = _ at diff
      have c : T / 2 ^ n * f (a i) = ∫ _t in a (i+1)..a i, f (a i) := by
        rw [intervalIntegral.integral_const, smul_eq_mul, diff]
      change ‖T / 2 ^ n * f (a i) - _‖ ≤ _
      rw [c, ← intervalIntegral.integral_sub intervalIntegrable_const (hi i hit),
        ← diff, ← abs_of_nonneg (sub_nonneg.mpr (hab i))]
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      intro t ht
      rw [uIoc_of_le (hab i)] at ht
      rw [← dist_eq_norm]
      apply (hu _ (loc n _ hit.le) t (sub i hit ⟨ht.1.le, ht.2⟩) ?_).le
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.2)]
      exact (sub_le_sub_left ht.1.le _).trans_lt (diff.trans_lt hn)
    _ ≤ (2:ℝ)^n*(η*(T/2^n)) := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast cap n) (by positivity)
    _ = ε / 2 := by
      unfold η
      field_simp
    _ < ε := by linarith


private theorem window_tilt {T a b : ℝ} (ht : 0<T) {V : ℝ→ℝ} {C : ℝ} (bd : ∀ r,V r∈Icc 0 C)
    (p : RadialHistory T) (cf : ContinuousOn (fun s => V (p.val s)) (Icc 0 T))
    (x : ℕ→ℕ→ℝ) (k : ℕ→ℕ) (cap : ∀ n,k n≤2^n)
    (loc : ∀ n i,i≤k n → x n i∈Icc 0 T) (step : ∀ n i,x n i-x n (i+1)=T/2^n)
    (ea : Tendsto (fun n => x n (k n)) atTop (𝓝 a)) (eb : Tendsto (fun n => x n 0) atTop (𝓝 b)) :
    Tendsto (fun n => ∑ i ∈ Finset.range (k n),tilt V (T/2^n) (p.val (x n i))) atTop
      (𝓝 (-(∫ t in a..b,V (p.val t)))) := by
  let h (n : ℕ) := T/2^n
  have hz := UV.SeamAngular.mesh_zero T
  have z : Tendsto (fun n => h n*C) atTop (𝓝 0) := by simpa using hz.mul_const C
  have y : Tendsto (fun n => 2*T*h n*C^2) atTop (𝓝 0) := by
    simpa using (hz.const_mul (2*T)).mul_const (C^2)
  have yy := window_sum ht cf x k cap loc step ea eb
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have r := yy.neg
  apply tendsto_zero_iff_norm_tendsto_zero.mp
  suffices aux : Tendsto (fun n => (∑ i ∈ Finset.range (k n),tilt V (h n) (p.val (x n i))) -
      -(∑ i ∈ Finset.range (k n),h n*V (p.val (x n i)))) atTop (𝓝 0) by
    simpa only [h,sub_add_cancel,zero_add,sub_self] using (aux.add r).sub_const (-(∫ t in a..b,V (p.val t)))
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ y
  filter_upwards [z.eventually_lt_const (show (0:ℝ)<1/2 by norm_num)] with n hn
  rw [sub_neg_eq_add,←Finset.sum_add_distrib]
  apply (norm_sum_le ..).trans
  calc
    _ ≤ ∑ _i ∈ Finset.range (k n), 2*(h n*C)^2 := by
      apply Finset.sum_le_sum
      intro i _
      let r := p.val (x n i)
      have pos : 0 ≤ h n := by unfold h; positivity
      have b := mul_le_mul_of_nonneg_left (bd r).2 pos
      have a := mul_nonneg pos (bd r).1
      have sm : h n*V r∈Icc (0:ℝ) (1/2) := ⟨a,b.trans hn.le⟩
      change ‖tilt V (h n) r+h n*V r‖≤_
      rw [tilt_small sm]
      exact (log_err sm).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ a b 2) (by norm_num))
    _ ≤ (2:ℝ)^n*(2*(h n*C)^2) := by
      rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast cap n) (by positivity)
    _ = _ := by
      unfold h
      field_simp


end UV.OpticalPairVolume
