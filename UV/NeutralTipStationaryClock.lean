import UV.NeutralTipTimeLaw
import Mathlib.Algebra.Order.Chebyshev

/-! The stationary half-line clock. No independence between consecutive radial
windows, photon marks, and charged separations is needed. -/
noncomputable section
namespace UV.SeamResummed
open Set Filter MeasureTheory Real UV.OpticalPairVolume UV.NeutralTipMaxwell UV.SectorPlane
open scoped Topology ENNReal
instance stationaryPathMeasurableSpace : MeasurableSpace C(ℝ,ℝ) := borel _
instance stationaryPathBorelSpace : BorelSpace C(ℝ,ℝ) := ⟨rfl⟩
variable {Ω : Type*} [MeasurableSpace Ω]

/-- The actual lifted active--spectator Coulomb energy over elapsed time. -/
def stationaryGauss (δ : Fin 3 → ℝ) (V : ℝ) (r : Ω → C(ℝ,ℝ)) (z : Ω × ℝ → Spatial) (τ : ℝ) (ω : Ω) :=
  ∫ t in (0:ℝ)..τ, coulombEnergy δ V ((r ω) t) (z (ω,t))

theorem measurable_stationary_gauss (δ : Fin 3 → ℝ) (V : ℝ) (r : Ω → C(ℝ,ℝ))
    (z : Ω × ℝ → Spatial) (mr : Measurable r) (mz : Measurable z) :
    Measurable (fun p : ℝ × Ω => stationaryGauss δ V r z p.1 p.2) := by
  let f := fun p : (ℝ × Ω) × ℝ => coulombEnergy δ V (r p.1.2 p.2) (z (p.1.2,p.2))
  have ce : Continuous (fun p : C(ℝ,ℝ) × ℝ => p.1 p.2) := continuous_eval
  have ev : Measurable (fun p : (ℝ × Ω) × ℝ => r p.1.2 p.2) :=
    ce.measurable.comp ((mr.comp measurable_fst.snd).prodMk (measurable_snd (α:= ℝ × Ω) (β:=ℝ)))
  have mf : Measurable f := (measurable_coulomb_energy δ V).comp
    (f := fun p : (ℝ × Ω) × ℝ => (r p.1.2 p.2,z (p.1.2,p.2)))
    (ev.prodMk (mz.comp (measurable_fst.snd.prodMk measurable_snd)))
  have lower : MeasurableSet {p : (ℝ × Ω) × ℝ | 0 < p.2 ∧ p.2 ≤ p.1.1} :=
    (measurableSet_lt measurable_const measurable_snd).inter (measurableSet_le measurable_snd measurable_fst.fst)
  have upper : MeasurableSet {p : (ℝ × Ω) × ℝ | p.1.1 < p.2 ∧ p.2 ≤ 0} :=
    (measurableSet_lt measurable_fst.fst measurable_snd).inter (measurableSet_le measurable_snd measurable_const)
  have lo := ((mf.indicator lower).stronglyMeasurable.integral_prod_right' (ν:=(volume : Measure ℝ))).measurable
  have up := ((mf.indicator upper).stronglyMeasurable.integral_prod_right' (ν:=(volume : Measure ℝ))).measurable
  convert lo.sub up using 1
  ext p
  dsimp [stationaryGauss, intervalIntegral]
  rw [←integral_indicator measurableSet_Ioc,←integral_indicator measurableSet_Ioc]
  rfl

omit [MeasurableSpace Ω] in
theorem stationary_gauss_nonneg {d V : ℝ} {δ : Fin 3 → ℝ} (hd : 0 < d)
    (hδ : ∀ i, d ≤ δ i) (hV : 0 < V) (r : Ω → C(ℝ,ℝ))
    (positive : ∀ ω t, 0 ≤ t → 0 < r ω t) (z : Ω × ℝ → Spatial) {τ : ℝ} (hτ : 0 ≤ τ) (ω : Ω) :
    0 ≤ stationaryGauss δ V r z τ ω :=
  intervalIntegral.integral_nonneg hτ fun t ht => (coulomb_energy_bound hd hδ hV (positive ω t ht.1) _).2.1

def stationaryWindow (r : Ω → C(ℝ,ℝ)) (positive : ∀ ω t, 0 ≤ t → 0 < r ω t)
    (j : ℕ) (ω : Ω) : RadialHistory 1 :=
  ⟨(r ω).comp ⟨fun t : ℝ => (j:ℝ)+t, continuous_const.add continuous_id⟩,
    fun _ ht => positive ω _ (add_nonneg (Nat.cast_nonneg _) ht.1)⟩

private theorem measurable_window (r : Ω → C(ℝ,ℝ)) (positive : ∀ ω t, 0 ≤ t → 0 < r ω t)
    (mr : Measurable r) (j : ℕ) : Measurable (stationaryWindow r positive j) := by
  change @Measurable _ _ _ (borel (RadialHistory 1)) _
  rw [show borel (RadialHistory 1) = MeasurableSpace.comap Subtype.val (borel C(ℝ,ℝ)) from borel_comap]
  exact ((ContinuousMap.continuous_precomp (Z:=ℝ) ⟨fun t : ℝ => (j:ℝ)+t, continuous_const.add continuous_id⟩).measurable.comp mr).subtype_mk

/-- The measured unit-window records agree with the observed radius on
[0,1]; their continuous extensions outside that interval are immaterial. -/
def LocalStationaryWindows (μ : Measure Ω) (ν : Measure (RadialHistory 1)) (r : Ω → C(ℝ,ℝ)) : Prop :=
  ∀ j : ℕ, ∃ q : Ω → RadialHistory 1, Measurable q ∧ μ.map q = neutralRadialLaw ν ∧
    ∀ᵐ ω ∂μ, ∀ t ∈ Icc (0:ℝ) 1, (q ω).val t = r ω ((j:ℝ)+t)

theorem localStationaryWindows_of_map {μ : Measure Ω} {ν : Measure (RadialHistory 1)}
    (r : Ω → C(ℝ,ℝ)) (positive : ∀ ω t, 0 ≤ t → 0 < r ω t) (mr : Measurable r)
    (law : ∀ j, μ.map (stationaryWindow r positive j) = neutralRadialLaw ν) :
    LocalStationaryWindows μ ν r := fun j =>
  ⟨_,measurable_window r positive mr j,law j,ae_of_all _ fun _ _ _ => rfl⟩

def stationaryGaussBudget (C : ℝ) (ν : Measure (RadialHistory 1)) :=
  (Nat.factorial 11:ℝ) * ∫ q, exp (coulombClock C q) ∂neutralRadialLaw ν

private theorem bound_by_windows {d V : ℝ} {δ : Fin 3 → ℝ} (hd : 0 < d) (hδ : ∀ i, d ≤ δ i)
    (hV : 0 < V) (r : Ω → C(ℝ,ℝ)) (positive : ∀ ω t, 0 ≤ t → 0 < r ω t)
    (z : Ω × ℝ → Spatial) (mz : Measurable z) {τ : ℝ} (ht : 0 ≤ τ) (ω : Ω) :
    stationaryGauss δ V r z τ ω ≤ ∑ j ∈ Finset.range ⌈τ⌉₊, coulombClock (26/(V*d^3)) (stationaryWindow r positive j ω) := by
  let C := 26/(V*d^3)
  have c0 : 0 ≤ C := by dsimp [C]; positivity
  let f := fun t : ℝ => C*(1+(r ω t)⁻¹)
  have fint (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) : IntervalIntegrable f volume a b := by
    apply ContinuousOn.intervalIntegrable_of_Icc hab
    exact continuousOn_const.mul (continuousOn_const.add ((r ω).continuous.continuousOn.inv₀
      fun t ht => (positive ω _ (ha.trans ht.1)).ne'))
  let R : RadialHistory τ := ⟨r ω,fun t ht => positive ω _ ht.1⟩
  have g := (coulomb_after_clock ht hd hδ hV 0 R (fun t => z (ω,t)) (mz.comp measurable_prodMk_left)).2
  rw [coulomb_after_eq_interval ⟨le_rfl,ht⟩] at g
  calc
    _ ≤ ∫ t in (0:ℝ)..τ, f t := g
    _ ≤ ∫ t in (0:ℝ)..(⌈τ⌉₊:ℝ), f t := by
      apply intervalIntegral.integral_mono_interval le_rfl ht (Nat.le_ceil τ) _
        (fint 0 _ le_rfl (Nat.cast_nonneg _))
      filter_upwards [ae_restrict_mem (μ:=(volume : Measure ℝ)) measurableSet_Ioc] with t ht
      exact mul_nonneg c0 (add_nonneg zero_le_one (inv_nonneg.mpr (positive ω _ ht.1.le).le))
    _ = ∑ j ∈ Finset.range ⌈τ⌉₊, ∫ t in (j:ℝ)..(↑(j+1:ℕ):ℝ), f t := by
      simpa using (intervalIntegral.sum_integral_adjacent_intervals (a:=fun j : ℕ => (j:ℝ)) (n:=⌈τ⌉₊)
        fun j _ => fint _ _ (Nat.cast_nonneg _) (by dsimp; exact_mod_cast Nat.le_succ j)).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j _
      have eq := intervalIntegral.integral_comp_add_left f (a:=(0:ℝ)) (b:=1) (j:ℝ)
      simpa [stationaryWindow,coulombClock,f,C] using eq.symm

/-- A trace through ceil(τ) successive stationary windows costs at most
(1+τ)^11 times the common eleventh-moment budget. -/
theorem stationary_gauss_fibre_moment {d V : ℝ} {δ : Fin 3 → ℝ} (hd : 0 < d) (hδ : ∀ i, d ≤ δ i) (hV : 0 < V)
    (μ : Measure Ω) (ν : Measure (RadialHistory 1)) [IsFiniteMeasure ν]
    (r : Ω → C(ℝ,ℝ)) (positive : ∀ ω t, 0 ≤ t → 0 < r ω t) (mr : Measurable r)
    (windows : LocalStationaryWindows μ ν r)
    (z : Ω × ℝ → Spatial) (mz : Measurable z) {τ : ℝ} (ht : 0 ≤ τ) :
    Integrable (fun ω => stationaryGauss δ V r z τ ω^11) μ ∧
    (∫ ω, stationaryGauss δ V r z τ ω^11 ∂μ) ≤
      (1+τ)^11 * stationaryGaussBudget (26/(V*d^3)) ν := by
  let C := 26/(V*d^3)
  let X := fun j ω => coulombClock C (stationaryWindow r positive j ω)
  let n := ⌈τ⌉₊
  let M := stationaryGaussBudget C ν
  have c0 : 0 ≤ C := by dsimp [C]; positivity
  have M0 : 0 ≤ M := mul_nonneg (by positivity) (integral_nonneg fun _ => (exp_pos _).le)
  have nn (j ω) : 0 ≤ X j ω :=
    intervalIntegral.integral_nonneg zero_le_one fun t ht => mul_nonneg c0 (by
      have := (stationaryWindow r positive j ω).property t ht; positivity)
  have each (j) : Integrable (fun ω => X j ω^11) μ ∧ (∫ ω, X j ω^11 ∂μ) ≤ M :=
    by
      obtain ⟨q,mq,law,record⟩ := windows j
      apply uniform_gauss_moments zero_le_one ν C 11 μ q mq law _
        ((measurable_coulomb_clock zero_le_one C).comp (measurable_window r positive mr j))
        (ae_of_all _ (nn j))
      filter_upwards [record] with ω h
      apply le_of_eq
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le zero_le_one] at ht
      change C * (1 + (r ω ((j:ℝ)+t))⁻¹) = C * (1 + ((q ω).val t)⁻¹)
      rw [h t ht]
  have gn := stationary_gauss_nonneg hd hδ hV r positive z ht
  have cap (ω) : stationaryGauss δ V r z τ ω^11 ≤ (n:ℝ)^10 * ∑ j ∈ Finset.range n, X j ω^11 := by
    apply (pow_le_pow_left₀ (gn ω) (bound_by_windows hd hδ hV r positive z mz ht ω) 11).trans
    simpa [n,X,C] using pow_sum_le_card_mul_sum_pow (s:=Finset.range n) (f:=fun j => X j ω) (fun j _ => nn j ω) 10
  have intSum := (integrable_finset_sum (Finset.range n) fun j _ => (each j).1).const_mul ((n:ℝ)^10)
  have fi : Integrable (fun ω => stationaryGauss δ V r z τ ω^11) μ := intSum.mono'
    ((((measurable_stationary_gauss δ V r z mr mz).comp measurable_prodMk_left).pow_const 11).aestronglyMeasurable)
    (ae_of_all _ fun ω => (Real.norm_of_nonneg (pow_nonneg (gn ω) 11)).symm ▸ cap ω)
  refine ⟨fi,(integral_mono fi intSum cap).trans ?_⟩
  change (∫ ω, (n:ℝ)^10 * ∑ j ∈ Finset.range n, X j ω^11 ∂μ) ≤ _
  rw [integral_const_mul,integral_finset_sum _ (fun j _ => (each j).1)]
  calc
    _ ≤ (n:ℝ)^10 * ∑ _j ∈ Finset.range n, M :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => (each j).2) (by positivity)
    _ = (n:ℝ)^11*M := by rw [Finset.sum_const, Finset.card_range,nsmul_eq_mul]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (Nat.cast_nonneg n) (by simpa [n,add_comm] using (Nat.ceil_lt_add_one ht).le) 11) M0

/-- Finite eleventh moment after averaging all physical durations. -/
theorem joint_stationary_gauss_moment {d V : ℝ} {δ : Fin 3 → ℝ} (hd : 0 < d)
    (hδ : ∀ i, d ≤ δ i) (hV : 0 < V) (σ : Measure ℝ) (μ : Measure Ω) [SFinite μ]
    (ν : Measure (RadialHistory 1)) [IsFiniteMeasure ν]
    (r : Ω → C(ℝ,ℝ)) (positive : ∀ ω t, 0 ≤ t → 0 < r ω t) (mr : Measurable r)
    (windows : LocalStationaryWindows μ ν r)
    (z : Ω × ℝ → Spatial) (mz : Measurable z) (time_nonneg : ∀ᵐ τ ∂σ, 0 ≤ τ)
    (time_moment : Integrable (fun τ : ℝ => (1+τ)^11) σ) :
    Integrable (fun p : ℝ × Ω => stationaryGauss δ V r z p.1 p.2^11) (σ.prod μ) := by
  have mf := (measurable_stationary_gauss δ V r z mr mz).pow_const 11
  have fibre := fun {τ} (hτ : 0 ≤ τ) =>
    stationary_gauss_fibre_moment hd hδ hV μ ν r positive mr windows z mz hτ
  apply (integrable_prod_iff mf.aestronglyMeasurable).mpr
  refine ⟨time_nonneg.mono (fun _ hτ => (fibre hτ).1), ?_⟩
  apply (time_moment.mul_const (stationaryGaussBudget (26/(V*d^3)) ν)).mono'
    (mf.norm.stronglyMeasurable.integral_prod_right').aestronglyMeasurable
  filter_upwards [time_nonneg] with τ hτ
  rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  convert (fibre hτ).2 using 1
  apply integral_congr_ae
  exact ae_of_all _ fun ω => Real.norm_of_nonneg (pow_nonneg
    (stationary_gauss_nonneg hd hδ hV r positive z hτ ω) 11)

/-- The actual rate-2m duration integrates the required polynomial budget. -/
theorem stationary_duration_polynomial {m : ℝ} (hm : 0 < m) :
    Integrable (fun τ : ℝ => (1+τ)^11)
      ((volume.restrict (Ioi (0:ℝ))).withDensity (fun τ => ENNReal.ofReal (2*m*exp (-(2*m*τ))))) := by
  rw [integrable_withDensity_iff_integrable_smul' (by fun_prop)
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have monomial (k : ℕ) : IntegrableOn (fun τ : ℝ => τ^k*exp (-(2*m*τ))) (Ioi 0) := by
    simpa only [Real.rpow_natCast,Real.rpow_one,neg_mul] using
      (integrableOn_rpow_mul_exp_neg_mul_rpow (p:=1) (s:=(k:ℝ)) (b:=2*m)
        (lt_of_lt_of_le (by norm_num : (-1:ℝ)<0) (Nat.cast_nonneg k)) le_rfl (by positivity))
  have poly := (integrable_finset_sum (Finset.range 12) (fun k _ =>
    (monomial k).mul_const (Nat.choose 11 k : ℝ))).const_mul (2*m)
  apply poly.congr
  apply ae_of_all
  intro τ
  dsimp only
  rw [ENNReal.toReal_ofReal (mul_nonneg (by positivity) (exp_pos _).le),smul_eq_mul]
  rw [add_comm (1:ℝ),add_pow]
  simp only [one_pow,mul_one]
  rw [mul_assoc (2*m)]
  apply congrArg (fun u : ℝ => 2*m*u)
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  ring

end UV.SeamResummed
