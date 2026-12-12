import UV.OpticalAnnulusTrial

noncomputable section
namespace UV.OpticalPairVolume.Annuli
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.ChargedBridge UV.SeamResummed
open UV.OpticalCurrentCone UV.NeutralTipCharge
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal Topology

open private prepared_weight_measure prepared_weight_measurable preparedWeight from UV.NeutralTipGroundKernel
open private clock_transfer Represents apply_real_smul from UV.NeutralTipGridClock
open private real_pair_read from UV.NeutralTipHeatIncrement

abbrev π₀ := quarticRadiusLaw neutralChargeDensity
private local instance : IsProbabilityMeasure π₀ := neutral_density_data.1
variable {δ h : ℝ}

/-- The killed ground-state transition, evaluated only on bounded tests
which vanish outside the closed annulus. -/
def stepTest (hh : 0<h) (g : Test δ) : Test δ := by
  letI := neutral_ground_kernel_markov hh
  let k := fun r => ∫ s,g.val s ∂neutralGroundKernel h r
  have mk : Measurable k := g.meas.stronglyMeasurable.integral_kernel.measurable
  refine ⟨(Icc δ (2*δ)).indicator k,mk.indicator measurableSet_Icc,?_,
    fun x hx => indicator_of_notMem hx _⟩
  intro x
  by_cases hx : x∈Icc δ (2*δ)
  · rw [indicator_of_mem hx]
    have hi : Integrable g.val (neutralGroundKernel h x) :=
      Integrable.of_bound g.meas.aestronglyMeasurable 1
        (.of_forall fun s => by rw [Real.norm_of_nonneg (g.bounds s).1]; exact (g.bounds s).2)
    refine ⟨integral_nonneg (fun s => (g.bounds s).1),?_⟩
    simpa [k] using integral_mono hi (integrable_const (1:ℝ)) (fun r => (g.bounds r).2)
  · simp [indicator_of_notMem hx]

def pairing (u v : Test δ) := ∫ r, u.val r*v.val r ∂π₀

private theorem matches_exists (u : Test δ) : ∃ v : RadialL2, Matches u v := by
  let a := fun r => (u.val r : ℂ)
  have ma : Measurable a := Complex.measurable_ofReal.comp u.meas
  have cap : ∀ᵐ r ∂radialMeasure, ‖a r‖≤(1:ℝ) := .of_forall fun r => by
    rw [show a r=(u.val r:ℂ) from rfl,Complex.norm_real,Real.norm_of_nonneg (u.bounds r).1]
    exact (u.bounds r).2
  have m : MemLp (fun r => a r*neutralPreparedMode r) 2 radialMeasure :=
    (Lp.memLp neutralPreparedMode).mul' (memLp_top_of_bound ma.aestronglyMeasurable _ cap)
  refine ⟨m.toLp _,?_⟩
  filter_upwards [m.coeFn_toLp,neutral_prepared_mode_coe] with r hr hs
  rw [hr,hs,show a r=(u.val r:ℂ) from rfl,mul_comm,←Complex.ofReal_mul]

private theorem pair_read {u : Test δ} {x y : RadialL2} (hu : Matches u x)
    {g : ℝ→ℝ} (hg : (y : ℝ→ℂ) =ᵐ[radialMeasure] fun r => (↑(r^2*neutralProfile r*g r):ℂ)) :
    (∫ r,u.val r*g r ∂π₀) = (⟪x,y⟫).re := by
  unfold π₀
  rw [prepared_weight_measure,integral_withDensity_eq_integral_toReal_smul
    prepared_weight_measurable (.of_forall fun _ => ENNReal.ofReal_lt_top) _,real_pair_read hu hg]
  apply integral_congr_ae
  exact .of_forall fun r => by
    dsimp only
    rw [preparedWeight,ENNReal.toReal_ofReal (by positivity),smul_eq_mul]
    ring

theorem step_pair (hh : 0<h) {u v : Test δ} {x y : RadialL2} (hu : Matches u x)
    (hv : Matches v y) :
    pairing u (stepTest hh v) = exp (h*neutralFrequency^2)*(⟪x,neutralFriedrichsHeat h y⟫).re := by
  have hr := clock_transfer hh y v.val hv
  change ((neutralFriedrichsHeat (h/2) (exp (h*neutralFrequency^2) •
    neutralFriedrichsHeat (h/2) y)) : ℝ→ℂ) =ᵐ[radialMeasure] _ at hr
  rw [apply_real_smul,←ContinuousLinearMap.mul_apply,←neutral_friedrichs_heat_semigroup
    (half_pos hh) (half_pos hh),add_halves] at hr
  let g := fun r => ∫ s,v.val s ∂neutralGroundKernel h r
  have eq : pairing u (stepTest hh v) = ∫ r,u.val r*g r ∂π₀ := by
    apply integral_congr_ae
    apply Filter.Eventually.of_forall
    intro r
    change u.val r * (Icc δ (2*δ)).indicator g r = u.val r*g r
    by_cases hm : r∈Icc δ (2*δ)
    · rw [indicator_of_mem hm]
    · rw [u.outside r hm,zero_mul,zero_mul]
  rw [eq,pair_read hu (g:=g) hr,RCLike.real_smul_eq_coe_smul (K:=ℂ),inner_smul_right,RCLike.ofReal_eq_complex_ofReal,Complex.re_ofReal_mul]

theorem reversible (hh : 0<h) (u v : Test δ) : pairing u (stepTest hh v) =
    pairing (stepTest hh u) v := by
  obtain ⟨x,hx⟩ := matches_exists u
  obtain ⟨y,hy⟩ := matches_exists v
  have sym (a b : Test δ) : pairing a b = pairing b a := by
    unfold pairing
    simp_rw [mul_comm (a.val _) (b.val _)]
  rw [sym (stepTest hh u),step_pair hh hx hy,step_pair hh hy hx,
    ←(neutralFriedrichsHeat h).adjoint_inner_left,(neutral_friedrichs_heat_selfAdjoint h).adjoint_eq]
  rw [←inner_conj_symm,Complex.conj_re]

private theorem pairing_sq (x y : Test δ) (c : ℝ) :
    2*c*pairing x y - c^2*pairing x x ≤ pairing y y := by
  have int (u v : Test δ) : Integrable (fun r => u.val r*v.val r) π₀ := by
    refine Integrable.of_bound (u.meas.mul v.meas).aestronglyMeasurable 1 (.of_forall fun s => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (u.bounds s).1 (v.bounds s).1)]
    exact (mul_le_of_le_one_right (u.bounds s).1 (v.bounds s).2).trans (u.bounds s).2
  unfold pairing
  rw [←integral_const_mul,←integral_const_mul,←integral_sub ((int x y).const_mul (2*c))
    ((int x x).const_mul (c^2))]
  apply integral_mono (((int x y).const_mul (2*c)).sub ((int x x).const_mul (c^2))) (int y y)
  intro r
  dsimp
  nlinarith [sq_nonneg (y.val r-c*x.val r)]

private theorem symmetric_power (hh : 0<h) (u v : Test δ) (n : ℕ) :
    pairing u ((stepTest hh)^[n] v) = pairing ((stepTest hh)^[n] u) v := by
  induction n generalizing u v with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',reversible hh,ih,Function.iterate_succ_apply]

theorem repeated_lower (hh : 0<h) (u : Test δ) (d : ℝ)
    (low : exp d * pairing u u ≤ pairing u (stepTest hh u)) (n : ℕ) :
    exp (2^n*d)*pairing u u ≤ pairing u ((stepTest hh)^[2^n] u) := by
  induction n with
  | zero => simpa using low
  | succ n ih =>
    rw [pow_succ,pow_succ,mul_two (2^n:ℕ),Function.iterate_add_apply,symmetric_power]
    have e : exp (2^n*2*d)=exp (2^n*d)^2 := by
      rw [sq,←exp_add]
      congr 1
      ring
    rw [e]
    have hi := mul_le_mul_of_nonneg_left ih (exp_nonneg (2^n*d))
    linarith only [hi,pairing_sq u ((stepTest hh)^[2^n] u) (exp (2^n*d))]

open private start step mstart push step_integral from UV.NeutralTipRadialGrid

def confined (δ : ℝ) (n : ℕ) : Set NeutralGrid := {p | ∀ i : ℕ, i≤n → p i∈Icc δ (2*δ)}

theorem confined_meas (δ : ℝ) (n : ℕ) : MeasurableSet (confined δ n) := by
  rw [show confined δ n = ⋂ i : ℕ, ⋂ _ : i≤n, (fun p : NeutralGrid => p i) ⁻¹' Icc δ (2*δ)
    from by ext; simp [confined]]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
    measurableSet_Icc.preimage (measurable_pi_apply _)

private def read (n : ℕ) (u v : Test δ) :=
  (confined δ n).indicator (fun p => ENNReal.ofReal (u.val (p n) * v.val (p 0)))

private theorem mread (n : ℕ) (u v : Test δ) : Measurable (read n u v) :=
  ((u.meas.comp (measurable_pi_apply n)).mul (v.meas.comp (measurable_pi_apply 0))).ennreal_ofReal.indicator
    (confined_meas δ n)

private theorem read_push (n : ℕ) (u v : Test δ) (p : NeutralGrid) (s : ℝ) :
    read (n+1) u v (push (p,s)) =
      (confined δ n).indicator (fun q => ENNReal.ofReal (u.val (q n))) p * ENNReal.ofReal (v.val s) := by
  have hp : push (p,s) ∈ confined δ (n+1) ↔ p ∈ confined δ n ∧ s∈Icc δ (2*δ) := by
    constructor
    · exact fun h => ⟨fun i hi => h (i+1) (by omega),h 0 (by omega)⟩
    · rintro ⟨h,h'⟩ (_|i) hi
      · exact h'
      · exact h i (by omega)
  unfold read
  by_cases h : p∈confined δ n
  · rw [indicator_of_mem h]
    by_cases hs : s∈Icc δ (2*δ)
    · rw [indicator_of_mem (hp.mpr ⟨h,hs⟩),←ENNReal.ofReal_mul (u.bounds _).1]
      rfl
    · rw [indicator_of_notMem (mt hp.mp (fun k => hs k.2)),v.outside s hs,ENNReal.ofReal_zero,mul_zero]
  · rw [indicator_of_notMem (mt hp.mp (fun k => h k.1)),indicator_of_notMem h,zero_mul]

private theorem grid_integral (hh : 0<h) (n : ℕ) (u v : Test δ) :
    (∫⁻ p,read n u v p ∂neutralGridLaw h n) = ENNReal.ofReal (pairing u ((stepTest hh)^[n] v)) := by
  induction n generalizing v with
  | zero =>
    change (∫⁻ p,read 0 u v p ∂π₀.map start) = ENNReal.ofReal (pairing u v)
    have hi : Integrable (fun r => u.val r*v.val r) π₀ := by
      refine Integrable.of_bound (u.meas.mul v.meas).aestronglyMeasurable 1 (.of_forall fun s => ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (u.bounds s).1 (v.bounds s).1)]
      exact (mul_le_of_le_one_right (u.bounds s).1 (v.bounds s).2).trans (u.bounds s).2
    rw [lintegral_map (mread ..) mstart,pairing,ofReal_integral_eq_lintegral_ofReal hi
      (.of_forall fun r => mul_nonneg (u.bounds r).1 (v.bounds r).1)]
    apply lintegral_congr
    intro r
    by_cases hr : r∈Icc δ (2*δ)
    · rw [read,indicator_of_mem (show start r∈confined δ 0 from fun _ _ => hr)]
      rfl
    · rw [read,indicator_of_notMem (show start r∉confined δ 0 from fun h => hr (h 0 le_rfl)),
        u.outside r hr,zero_mul,ENNReal.ofReal_zero]
  | succ n ih =>
    letI := neutral_ground_kernel_markov hh
    rw [Function.iterate_succ_apply,←ih,neutralGridLaw,Measure.lintegral_bind (step h).aemeasurable
      (mread ..).aemeasurable]
    apply lintegral_congr
    intro p
    rw [step_integral hh p _ (mread ..)]
    have hi : Integrable v.val (neutralGroundKernel h (p 0)) :=
      Integrable.of_bound v.meas.aestronglyMeasurable 1
        (.of_forall fun s => by rw [Real.norm_of_nonneg (v.bounds s).1]; exact (v.bounds s).2)
    simp_rw [read_push]
    rw [lintegral_const_mul _ v.meas.ennreal_ofReal,
      ←ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun s => (v.bounds s).1)]
    unfold read
    by_cases hp : p∈confined δ n
    · rw [indicator_of_mem hp,indicator_of_mem hp,←ENNReal.ofReal_mul (u.bounds _).1]
      have eq : (stepTest hh v).val (p 0) = ∫ s,v.val s ∂neutralGroundKernel h (p 0) :=
        indicator_of_mem (hp 0 (Nat.zero_le n)) (fun r => ∫ s,v.val s ∂neutralGroundKernel h r)
      rw [eq]
    · rw [indicator_of_notMem hp,indicator_of_notMem hp,zero_mul]

theorem grid_lower (hh : 0<h) (n : ℕ) (u : Test δ) :
    pairing u ((stepTest hh)^[n] u) ≤ (neutralGridLaw h n).real (confined δ n) := by
  letI := neutral_grid_probability hh n
  have hi : ENNReal.ofReal (pairing u ((stepTest hh)^[n] u)) ≤ neutralGridLaw h n (confined δ n) := by
    rw [←grid_integral,←lintegral_indicator_one (confined_meas δ n)]
    apply lintegral_mono
    intro p
    by_cases hp : p∈confined δ n
    · rw [read,indicator_of_mem hp,indicator_of_mem hp]
      exact ENNReal.ofReal_le_one.mpr
        ((mul_le_of_le_one_right (u.bounds _).1 (u.bounds _).2).trans (u.bounds _).2)
    · rw [read,indicator_of_notMem hp,indicator_of_notMem hp]
  exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).mp hi

theorem lower_from_trial (hh : 0<h) (n : ℕ) (u : Test δ)
    {x : RadialL2} (hx : Matches u x) (D : ℝ)
    (he : exp (-D*h/δ^2)*(⟪x,x⟫).re ≤ (⟪x,neutralFriedrichsHeat h x⟫).re) :
    exp (2^n*(-D*h/δ^2))*(⟪x,x⟫).re ≤ (neutralGridLaw h (2^n)).real (confined δ (2^n)) := by
  have hp : pairing u u = (⟪x,x⟫).re := pair_read hx hx
  have hn : 0 ≤ (⟪x,x⟫).re := by rw [←hp]; exact integral_nonneg (fun r => mul_self_nonneg _)
  have low : exp (-D*h/δ^2)*pairing u u ≤ pairing u (stepTest hh u) := by
    rw [hp,step_pair hh hx hx]
    exact he.trans (le_mul_of_one_le_left ((mul_nonneg (exp_nonneg _) hn).trans he)
      (one_le_exp (by positivity)))
  rw [←hp]
  exact (repeated_lower hh u _ low n).trans (grid_lower hh _ u)

end UV.OpticalPairVolume.Annuli
