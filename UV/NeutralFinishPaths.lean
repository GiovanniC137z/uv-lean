import UV.ContinueSeamClockLimit

/-! Controlled logarithmic sums along each positive continuous radial history. -/
noncomputable section
namespace UV.OpticalPairVolume
open Real MeasureTheory Set Filter ProbabilityTheory
open UV.SeamResummed UV.NeutralTipCharge UV.NeutralTipPair UV.NeutralTipMaxwell UV.SectorPlane
open scoped ENNReal Topology
open private UV.SeamAngular.clockGrid UV.SeamAngular.node UV.SeamAngular.mesh_zero
  UV.SeamAngular.right_sum from UV.ContinueSeamClockLimit
open private UV.NeutralTipMaxwell.lattice_coulomb_nonneg from UV.NeutralTipLattice
open private positive_min from UV.OpticalVolumeRadial

private theorem cap_continuous {T : ℝ} (ht : 0<T) (b : CellBasis) (z : Spatial)
    (p : RadialHistory T) :
    ContinuousOn (fun s => neutralCellGaussPotential b z (p.val s)) (Icc 0 T) := by
  obtain ⟨ε,hε,_,low⟩ := positive_min ht.le p
  let A := reciprocalCell b
  let w := fun k s => latticeCoulombMode A (p.val s) z k
  have c (k) : ContinuousOn (w k) (Icc 0 T) := by
    unfold w latticeCoulombMode latticeWeight
    split <;> fun_prop
  have hu := ((lattice_coulomb_bound A (box_volume_pos b)).choose_spec.2 hε z).1
  refine (continuousOn_tsum c hu ?_).div_const (boxVolume b)
  intro k s hs
  rw [Real.norm_of_nonneg (UV.NeutralTipMaxwell.lattice_coulomb_nonneg A _ z k)]
  apply mul_le_mul_of_nonneg_right _ (sub_nonneg.mpr (cos_le_one _))
  unfold latticeWeight
  split
  · exact le_rfl
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply exp_le_exp.mpr
  exact neg_le_neg (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (low s hs) (by norm_num)) (norm_nonneg _))

private theorem log_err {x : ℝ} (hx : x∈Icc (0:ℝ) (1/2)) : ‖log (1-x)+x‖≤2*x^2 := by
  have p : 0<1-x := by linarith [hx.2]
  have e := log_le_sub_one_of_pos (inv_pos.mpr p)
  rw [log_inv,inv_eq_one_div] at e
  have q : 1/(1-x) ≤ 1+x+2*x^2 := by
    rw [div_le_iff₀ p]
    nlinarith [mul_nonneg (sq_nonneg x) (sub_nonneg.mpr hx.2)]
  rw [Real.norm_eq_abs,abs_le]
  constructor <;> linarith [log_le_sub_one_of_pos p,sq_nonneg x]

private def tilt (V : ℝ→ℝ) (h r : ℝ) := log (max (1/2) (min 1 (1-h*V r)))

private theorem tilt_nonpos (V : ℝ→ℝ) (h r : ℝ) : tilt V h r ≤ 0 :=
  log_nonpos (by positivity) (max_le (by norm_num) (min_le_left ..))

private theorem tilt_small {V : ℝ→ℝ} {h r : ℝ} (a : h*V r∈Icc (0:ℝ) (1/2)) :
    tilt V h r=log (1-h*V r) := by
  rw [tilt,min_eq_right (sub_le_self _ a.1),max_eq_right (by linarith [a.2])]

private theorem tilt_limit {T : ℝ} (ht : 0<T) {V : ℝ→ℝ} {C : ℝ} (bd : ∀ r,V r∈Icc 0 C)
    (p : RadialHistory T) (cf : ContinuousOn (fun s => V (p.val s)) (Icc 0 T)) :
    Tendsto (fun n => UV.SeamAngular.clockGrid (tilt V) n p) atTop (𝓝 (-neutralRadialOccupation V p)) := by
  let h (n : ℕ) := T/2^n
  have hz := UV.SeamAngular.mesh_zero T
  have z : Tendsto (fun n => h n*C) atTop (𝓝 0) := by simpa using hz.mul_const C
  have y : Tendsto (fun n => 2*T*h n*C^2) atTop (𝓝 0) := by
    simpa using (hz.const_mul (2*T)).mul_const (C^2)
  have yy := UV.SeamAngular.right_sum ht cf
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have r := yy.neg
  apply tendsto_zero_iff_norm_tendsto_zero.mp
  suffices aux : Tendsto (fun n => UV.SeamAngular.clockGrid (tilt V) n p -
      -(∑ i ∈ Finset.range (2^n),h n*V (p.val (UV.SeamAngular.node T n i)))) atTop (𝓝 0) by
    simpa only [h,neutralRadialOccupation,sub_add_cancel,zero_add,sub_self] using (aux.add r).sub_const (-neutralRadialOccupation V p)
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ y
  filter_upwards [z.eventually_lt_const (show (0:ℝ)<1/2 by norm_num)] with n hn
  unfold UV.SeamAngular.clockGrid
  rw [sub_neg_eq_add,←Finset.sum_add_distrib]
  apply (norm_sum_le ..).trans
  calc
    _ ≤ ∑ _i ∈ Finset.range (2^n), 2*(h n*C)^2 := by
      apply Finset.sum_le_sum
      intro i _
      let r := p.val (UV.SeamAngular.node T n i)
      have pos : 0 ≤ h n := by unfold h; positivity
      have b := mul_le_mul_of_nonneg_left (bd r).2 pos
      have a := mul_nonneg pos (bd r).1
      have sm : h n*V r∈Icc (0:ℝ) (1/2) := ⟨a,b.trans hn.le⟩
      change ‖tilt V (h n) r+h n*V r‖≤_
      rw [tilt_small sm]
      exact (log_err sm).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ a b 2) (by norm_num))
    _ = _ := by
      rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
      unfold h
      push_cast
      field_simp

private theorem endpoint_grid_evaluation (H : ℝ→ℝ) (mH : Measurable H) (step : ℝ → ℝ → ℝ) (ms : ∀ h, Measurable (step h))
    {T : ℝ} (hT : 0 < T) (n : ℕ) :
    (∫⁻ r, ENNReal.ofReal (H (r.val 0)*exp (UV.SeamAngular.clockGrid step n r)) ∂neutralContinuousRadialLaw hT) =
    ∫⁻ p, ENNReal.ofReal (H (p (2^n))*exp (∑ i ∈ Finset.range (2 ^ n), step (T / 2 ^ n) (p i)))
      ∂neutralDyadicGrid T n := by
  let N := (2 : ℕ) ^ n
  let F (p : Fin (N+1) → ℝ) :=
    ENNReal.ofReal (H (p (Fin.last N))*exp (∑ i : Fin N, step (T / 2 ^ n) (p i.castSucc)))
  have mF : Measurable F := by
    unfold F
    apply Measurable.ennreal_ofReal
    apply Measurable.mul (mH.comp (measurable_pi_apply _))
    apply Measurable.exp
    apply Finset.measurable_fun_sum
    intro i _
    exact (ms _).comp (measurable_pi_apply _)
  let read (r : RadialHistory T) (i : Fin (N+1)) := r.val (UV.SeamAngular.node T n i)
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
  have left (r : RadialHistory T) : F (read r) = ENNReal.ofReal (H (r.val 0)*exp (UV.SeamAngular.clockGrid step n r)) :=
    by
      have eq : read r (Fin.last N)=r.val 0 := by
        simp [read,UV.SeamAngular.node,N]
      unfold F
      rw [eq]
      exact congrArg (fun z => ENNReal.ofReal (H (r.val 0)*exp z)) (h (fun i => r.val (UV.SeamAngular.node T n i)))
  have right (p : NeutralGrid) : F (sample p) =
      ENNReal.ofReal (H (p (2^n))*exp (∑ i ∈ Finset.range (2 ^ n), step (T / 2 ^ n) (p i))) :=
    congrArg (fun z => ENNReal.ofReal (H (p (2^n))*exp z)) (h p)
  simpa only [left, right] using eqn

end UV.OpticalPairVolume
