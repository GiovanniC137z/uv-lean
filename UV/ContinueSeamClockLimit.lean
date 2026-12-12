import UV.ContinueSeamSelectionNeutral
import UV.NeutralTipGridClock

/-! The exact finite grids of the continuous neutral Friedrichs preparation
control the uncapped Coulomb clock. Only the right endpoints are sampled.
The cap eventually does nothing on each fixed positive continuous path. -/

noncomputable section

namespace UV.SeamAngular

open Real MeasureTheory Set Filter ProbabilityTheory
open UV.OpticalPairVolume UV.SeamResummed UV.NeutralTipCharge UV.NeutralTipPair
open scoped ENNReal Topology

private theorem mesh_zero (T : ℝ) :
    Tendsto (fun n : ℕ => T / 2 ^ n) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))

private def node (T : ℝ) (n i : ℕ) := T - T * i / 2 ^ n

private theorem node_mem {T : ℝ} (hT : 0 < T) {n i : ℕ} (hi : i ≤ 2 ^ n) :
    node T n i ∈ Icc 0 T := by
  unfold node
  refine ⟨sub_nonneg.mpr ((div_le_iff₀ (by positivity)).mpr ?_), sub_le_self _ (by positivity)⟩
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hi) hT.le

private theorem node_diff (T : ℝ) (n i : ℕ) :
    node T n i - node T n (i+1) = T / 2 ^ n := by
  unfold node
  push_cast
  ring

private theorem right_sum {T : ℝ} (hT : 0 < T) {f : ℝ → ℝ} (cf : ContinuousOn f (Icc 0 T)) :
    Tendsto (fun n : ℕ => ∑ i ∈ Finset.range (2 ^ n), T / 2 ^ n * f (node T n i))
      atTop (𝓝 (∫ t in (0 : ℝ)..T, f t)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let η := ε / 2 / T
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨δ,hδ,hu⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous cf) η hη
  filter_upwards [(mesh_zero T).eventually_lt_const hδ] with n hn
  let a := node T n
  have hm : 0 < T / 2 ^ n := by positivity
  have hab (i : ℕ) : a (i+1) ≤ a i := sub_nonneg.mp ((node_diff T n i).symm ▸ hm.le)
  have sub (i : ℕ) (hi : i < 2 ^ n) : Icc (a (i+1)) (a i) ⊆ Icc 0 T :=
    Icc_subset_Icc (node_mem hT (Nat.succ_le_of_lt hi)).1 (node_mem hT hi.le).2
  have hi (i : ℕ) (hi : i < 2 ^ n) : IntervalIntegrable f volume (a (i+1)) (a i) :=
    (cf.mono (sub i hi)).intervalIntegrable_of_Icc (hab i)
  have hs : ∑ i ∈ Finset.range (2 ^ n), (∫ t in a (i+1)..a i, f t) =
      ∫ t in (0 : ℝ)..T, f t := by
    have e := intervalIntegral.sum_integral_adjacent_intervals (a:=a) (n:=2^n) (f:=f)
      (μ:=volume) (fun i h => (hi i h).symm)
    have hzero : a 0 = T := by simp [a,node]
    have hlast : a (2^n) = 0 := by simp [a,node]
    simp_rw [intervalIntegral.integral_symm (a _) (a (_+1)), Finset.sum_neg_distrib,
      e, hzero, hlast, ← intervalIntegral.integral_symm]
  rw [dist_eq_norm, ← hs, ← Finset.sum_sub_distrib]
  apply lt_of_le_of_lt (norm_sum_le ..)
  calc
    _ ≤ ∑ _i ∈ Finset.range (2 ^ n), η * (T / 2 ^ n) := by
      apply Finset.sum_le_sum
      intro i hi'
      have hit := Finset.mem_range.mp hi'
      have diff := node_diff T n i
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
      apply (hu _ (node_mem hT hit.le) t (sub i hit ⟨ht.1.le, ht.2⟩) ?_).le
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.2)]
      exact (sub_le_sub_left ht.1.le _).trans_lt (diff.trans_lt hn)
    _ = ε / 2 := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      unfold η
      push_cast
      field_simp
    _ < ε := by linarith

private def clockGrid (step : ℝ → ℝ → ℝ) {T : ℝ} (n : ℕ) (r : RadialHistory T) :=
  ∑ i ∈ Finset.range (2 ^ n), step (T / 2 ^ n) (r.val (node T n i))

private theorem clock_grid_limit {T : ℝ} (hT : 0 < T) (step : ℝ → ℝ → ℝ)
    (F : ℝ → ℝ) (hF : ContinuousOn F (Ioi 0)) {c : ℝ} (hc : 0 < c)
    (cut : ∀ h x : ℝ, 0 < h → 0 < x → h * F x ≤ c → step h x = h * F x)
    (r : RadialHistory T) :
    Tendsto (fun n => clockGrid step n r) atTop (𝓝 (∫ t in (0:ℝ)..T, F (r.val t))) := by
  let f (t : ℝ) := F (r.val t)
  have cf : ContinuousOn f (Icc 0 T) := hF.comp r.val.continuous.continuousOn r.property
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn cf
  have small : Tendsto (fun n : ℕ => T / 2 ^ n * M) atTop (𝓝 0) := by
    simpa only [zero_mul] using (mesh_zero T).mul_const M
  apply (right_sum hT cf).congr'
  filter_upwards [small.eventually_lt_const hc] with n hn
  apply Finset.sum_congr rfl
  intro i hi
  have ht := node_mem hT (Finset.mem_range.mp hi).le
  apply (cut _ _ (by positivity) (r.property _ ht) ?_).symm
  exact (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hM _ ht)) (by positivity)).trans hn.le

private theorem grid_evaluation (step : ℝ → ℝ → ℝ) (ms : ∀ h, Measurable (step h))
    {T : ℝ} (hT : 0 < T) (n : ℕ) :
    (∫⁻ r, ENNReal.ofReal (exp (clockGrid step n r)) ∂neutralContinuousRadialLaw hT) =
    ∫⁻ p, ENNReal.ofReal (exp (∑ i ∈ Finset.range (2 ^ n), step (T / 2 ^ n) (p i)))
      ∂neutralDyadicGrid T n := by
  let N := (2 : ℕ) ^ n
  let F (p : Fin (N+1) → ℝ) :=
    ENNReal.ofReal (exp (∑ i : Fin N, step (T / 2 ^ n) (p i.castSucc)))
  have mF : Measurable F := by
    unfold F
    apply Measurable.ennreal_ofReal
    apply Measurable.exp
    apply Finset.measurable_fun_sum
    intro i _
    exact (ms _).comp (measurable_pi_apply _)
  let read (r : RadialHistory T) (i : Fin (N+1)) := r.val (node T n i)
  let sample (p : NeutralGrid) (i : Fin (N+1)) := p i
  have mr : Measurable read := measurable_pi_lambda _ fun i =>
    ((continuous_eval_const _).comp continuous_subtype_val).measurable
  have mp : Measurable sample := measurable_pi_lambda _ fun i => measurable_pi_apply _
  have law : (neutralContinuousRadialLaw hT).map read = (neutralDyadicGrid T n).map sample :=
    neutral_continuous_radial_grid hT n
  have eqn := congrArg (fun μ => ∫⁻ p, F p ∂μ) law
  dsimp only at eqn
  rw [lintegral_map mF mr, lintegral_map mF mp] at eqn
  have h (p : ℕ → ℝ) := Fin.sum_univ_eq_sum_range (fun i => step (T / 2 ^ n) (p i)) N
  have left (r : RadialHistory T) : F (read r) = ENNReal.ofReal (exp (clockGrid step n r)) :=
    congrArg (fun z => ENNReal.ofReal (exp z)) (h (fun i => r.val (node T n i)))
  have right (p : NeutralGrid) : F (sample p) =
      ENNReal.ofReal (exp (∑ i ∈ Finset.range (2 ^ n), step (T / 2 ^ n) (p i))) :=
    congrArg (fun z => ENNReal.ofReal (exp z)) (h p)
  simpa only [left, right] using eqn

/-- Pass from the actual finite grids to the continuous stationary law.
This argument needs no joint density at arbitrary times. -/
theorem seam_grid_clock_limit {T : ℝ} (hT : 0 < T)
    (step : ℝ → ℝ → ℝ) (ms : ∀ h, Measurable (step h))
    (W : ℝ → ℝ) (hW : ContinuousOn W (Ioi 0)) {c : ℝ} (hc : 0 < c)
    (cut : ∀ h x : ℝ, 0 < h → 0 < x → h * W x ≤ c → step h x = h * W x)
    (grid : ∀ {h : ℝ}, 0 < h → ∀ n : ℕ,
      (∫⁻ p, ENNReal.ofReal (exp (∑ i ∈ Finset.range n, step h (p i))) ∂neutralGridLaw h n)
        ≤ ENNReal.ofReal (exp ((n*h+h/2)*neutralFrequency^2))) :
    (∫⁻ r, ENNReal.ofReal (exp (∫ t in (0:ℝ)..T, W (r.val t))) ∂neutralContinuousRadialLaw hT) ≤
      ENNReal.ofReal (exp (T * neutralFrequency ^ 2)) := by
  let F (n : ℕ) (r : RadialHistory T) := ENNReal.ofReal (exp (clockGrid step n r))
  have m (i n : ℕ) : Measurable (fun r : RadialHistory T => r.val (node T n i)) :=
    ((continuous_eval_const _).comp continuous_subtype_val).measurable
  have mf (n : ℕ) : Measurable (F n) := by
    unfold F clockGrid
    apply Measurable.ennreal_ofReal
    apply Measurable.exp
    apply Finset.measurable_fun_sum
    intro i _
    exact (ms _).comp (m i n)
  have lim (r : RadialHistory T) : Tendsto (fun n => F n r) atTop
      (𝓝 (ENNReal.ofReal (exp (∫ t in (0:ℝ)..T, W (r.val t))))) :=
    ENNReal.tendsto_ofReal (continuous_exp.continuousAt.tendsto.comp (clock_grid_limit hT step W hW hc cut r))
  let B (n : ℕ) := ENNReal.ofReal (exp ((T + T / 2 ^ n / 2) * neutralFrequency ^ 2))
  have major (n : ℕ) : (∫⁻ r, F n r ∂neutralContinuousRadialLaw hT) ≤ B n := by
    unfold F B
    rw [grid_evaluation step ms hT]
    have bd := grid (h := T / 2 ^ n) (by positivity) (2 ^ n)
    push_cast at bd
    rwa [show (2 : ℝ) ^ n * (T / 2 ^ n) = T by field_simp] at bd
  have hB : Tendsto B atTop (𝓝 (ENNReal.ofReal (exp (T * neutralFrequency ^ 2)))) := by
    have h := (((mesh_zero T).div_const 2).const_add T).mul_const (neutralFrequency ^ 2)
    rw [zero_div, add_zero] at h
    exact ENNReal.tendsto_ofReal (continuous_exp.continuousAt.tendsto.comp h)
  calc
    _ = ∫⁻ r, liminf (fun n => F n r) atTop ∂neutralContinuousRadialLaw hT :=
      lintegral_congr fun r => (lim r).liminf_eq.symm
    _ ≤ _ := lintegral_liminf_le mf
    _ ≤ liminf B atTop := liminf_le_liminf (Eventually.of_forall major)
    _ = _ := hB.liminf_eq

open UV.NeutralTipMaxwell UV.SectorPlane
open private UV.SeamResummed.hop_maps UV.SeamResummed.physical_cost_data from UV.NeutralTipContinuousCharge
open private UV.SeamResummed.after_cost_measurable UV.SeamResummed.after_cost_bounds from UV.NeutralTipLatticePath

/-- A nonzero exponential moment for the continuous neutral Coulomb
clock, hence moments at every finite order. -/
theorem seam_neutral_clock_exponential {T : ℝ} (hT : 0 < T) :
    Integrable (fun r => exp (coulombClock (1/16) r)) (neutralContinuousRadialLaw hT) := by
  have ms (h) : Measurable (neutralClockStep h) := by unfold neutralClockStep; fun_prop
  let F (x : ℝ) := (1/16:ℝ) * (1 + x⁻¹)
  have cf : ContinuousOn F (Ioi 0) := continuousOn_const.mul
    (continuousOn_const.add (continuousOn_id.inv₀ (fun _ h => (mem_Ioi.mp h).ne')))
  have cut (h x : ℝ) (hh : 0 < h) (hx : 0 < x) (hb : h * F x ≤ 1) :
      neutralClockStep h x = h * F x := by
    unfold neutralClockStep
    rw [show h * (1 + x⁻¹) / 16 = h * F x by unfold F; ring, max_eq_right (by unfold F; positivity),
      min_eq_right hb]
  exact ⟨(measurable_coulomb_clock hT.le _).exp.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (.of_forall fun _ => exp_nonneg _)).mpr
      ((seam_grid_clock_limit hT neutralClockStep ms F cf zero_lt_one cut neutral_grid_exponential_bound).trans_lt ENNReal.ofReal_lt_top)⟩

theorem seam_neutral_clock_moments {T : ℝ} (hT : 0 < T) (C : ℝ) (n : ℕ) :
    Integrable (fun r => coulombClock C r ^ n) (neutralContinuousRadialLaw hT) := by
  have mom : Integrable (fun r => coulombClock (1/16) r ^ n) (neutralContinuousRadialLaw hT) := by
    apply ((seam_neutral_clock_exponential hT).const_mul (n.factorial : ℝ)).mono'
      ((measurable_coulomb_clock hT.le _).pow_const n).aestronglyMeasurable
    refine Eventually.of_forall fun r => ?_
    have hn : 0 ≤ coulombClock (1/16) r := by
      apply intervalIntegral.integral_nonneg hT.le
      intro t ht
      have := r.property _ ht
      positivity
    rw [Real.norm_of_nonneg (pow_nonneg hn _), mul_comm]
    exact (div_le_iff₀ (by positivity)).mp (pow_div_factorial_le_exp _ hn n)
  apply (mom.const_mul ((16*C)^n)).congr
  refine Eventually.of_forall fun r => ?_
  dsimp only
  rw [← mul_pow, coulombClock, coulombClock, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]
  ring

/-- The full Gauss energy, evaluated on the same moving radial history
and displacement as the Wilson chord, has arbitrary polynomial moments. -/
theorem seam_neutral_hop_coulomb_moments {T κ m : ℝ} (hT : 0 < T) (hk : 0 < κ) (hm : 0 < m)
    (b : CellBasis) (n : ℕ) :
    Integrable (fun p => latticeCostAfter (reciprocalCell b) (boxVolume b) p ^ n)
      (neutralContinuousHopLaw m κ hT) := by
  let μ := neutralContinuousHopLaw m κ hT
  obtain ⟨C,cap⟩ := UV.SeamResummed.after_cost_bounds hT.le (reciprocalCell b) (box_volume_pos b)
  have hpath := (UV.SeamResummed.hop_maps hT hk hm).2
  have pull : Integrable (fun p => coulombClock C p.2.1 ^ n) μ := by
    apply (integrable_map_measure ((measurable_coulomb_clock hT.le C).pow_const n).aestronglyMeasurable
      (measurable_fst.comp measurable_snd).aemeasurable).mp
    change μ.map (Prod.fst ∘ Prod.snd) = neutralContinuousRadialLaw hT at hpath
    rw [hpath]
    exact seam_neutral_clock_moments hT C n
  apply pull.mono' ((UV.SeamResummed.after_cost_measurable hT.le _ _).pow_const n).aestronglyMeasurable
  refine Eventually.of_forall fun p => ?_
  rw [Real.norm_of_nonneg (pow_nonneg (cap p).1 _)]
  exact pow_le_pow_left₀ (cap p).1 (cap p).2 _

/-- Nine finite right derivatives and divergence of the next coefficient
for the unmodified moving neutral one-hop integral. -/
theorem seam_neutral_charge_threshold {T κ m : ℝ} (hT : 0 < T) (hk : 0 < κ) (hm : 0 < m)
    (b : CellBasis) :
    let μ := neutralContinuousHopLaw m κ hT
    let X := @cellTimedCost T b
    let L := fun u : ℝ => ∫ p, exp (-(u * X p)) ∂μ
    (∀ n : ℕ, n ≤ 9 → iteratedDerivWithin n L (Ici 0) 0 = (-1:ℝ)^n * ∫ p, X p^n ∂μ) ∧
      Tendsto (fun e : ℝ => (L (e^2) - chargeMomentPolynomial μ X (e^2))/e^20) (𝓝[>] 0) atTop :=
  (neutral_continuous_charge_jet hT hk hm b).2 (seam_neutral_hop_coulomb_moments hT hk hm b 9)

/-- In the second metric, at every pair charge, all coefficients below
electric order twenty are finite and the normalized order-twenty
remainder tends to positive infinity. -/
theorem seam_constant_pair_threshold {T κ m : ℝ} (hT : 0 < T) (hk : 0 < κ) (hm : 0 < m)
    (q : ℤ) (b : CellBasis) :
    let μ := neutralContinuousHopLaw m κ hT
    let ν := μ.withDensity fun p => ENNReal.ofReal (seamConstantPairWeight q T p.1)
    let X := @cellTimedCost T b
    let L := fun u : ℝ => ∫ p, exp (-(u * X p)) ∂ν
    (∀ n : ℕ, n ≤ 9 → Integrable (fun p => X p ^ n) ν) ∧
      (¬ Integrable (fun p => X p ^ 10) ν) ∧
      (∀ n : ℕ, n ≤ 9 → iteratedDerivWithin n L (Ici 0) 0 = (-1:ℝ)^n * ∫ p, X p^n ∂ν) ∧
      Tendsto (fun e : ℝ => (L (e^2) - chargeMomentPolynomial ν X (e^2))/e^20) (𝓝[>] 0) atTop := by
  intro μ ν X L
  letI : IsProbabilityMeasure μ := neutral_continuous_hop_probability hT hk hm
  letI := neutral_continuous_radial_probability hT
  letI := heat_step_probability hk
  letI := slab_time_probability hm hT
  have hf : μ.map Prod.fst = slabTimeLaw m T := by
    unfold μ neutralContinuousHopLaw
    exact Measure.fst_compProd _ _
  have ht : ∀ᵐ p ∂μ, p.1 ∈ Icc (0 : ℝ) T := by
    have h := ae_slab_time hm hT
    rw [← hf] at h
    exact (ae_map_iff measurable_fst.aemeasurable (measurableSet_Ioc)).mp h |>.mono fun _ hs => ⟨hs.1.le, hs.2⟩
  have th := seam_neutral_constant_pair_moments hT hk hm q b
  have fin := th.2.2.2.mpr ((seam_constant_potential_integrable_iff μ q Prod.fst measurable_fst ht _
    ((UV.SeamResummed.after_cost_measurable hT.le _ _).pow_const 9)).mpr
    (seam_neutral_hop_coulomb_moments hT hk hm b 9))
  obtain ⟨mx,x0⟩ := UV.SeamResummed.physical_cost_data hT b
  haveI : IsFiniteMeasure ν := by
    have hi : Integrable (fun _ => (1:ℝ)) ν := by simpa using fin 0 (by decide)
    exact (integrable_const_iff.mp hi).resolve_left one_ne_zero
  exact ⟨fin, th.2.2.1, laplace_charge_jet_of_moments ν mx x0 fin,
    divergent_twentieth_of_moments ν mx x0 fin th.2.2.1⟩

end UV.SeamAngular
