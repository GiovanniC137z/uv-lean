import UV.NeutralTipStationaryClock

/-! The stationary one-hop charge law on an independent exponential duration.
The integration is performed on the half-line before the charge expansion;
the normalized path law and its Taylor polynomial use the same measure. -/
noncomputable section
namespace UV.SeamResummed
open MeasureTheory ProbabilityTheory Filter Set Real UV.NeutralTipMaxwell UV.NeutralTipCharge UV.OpticalPairVolume
open scoped Topology ENNReal

def stationaryDuration (m : ℝ) : Measure ℝ :=
  (volume.restrict (Ioi (0:ℝ))).withDensity (fun t => ENNReal.ofReal (2*m*exp (-(2*m*t))))

theorem stationary_duration_probability {m : ℝ} (hm : 0 < m) : IsProbabilityMeasure (stationaryDuration m) := by
  have g : IntegrableOn (fun t : ℝ => exp (-(2*m*t))) (Ioi 0) := by
    simpa only [neg_mul] using integrableOn_exp_mul_Ioi (a := -(2*m)) (neg_lt_zero.mpr (by positivity)) 0
  constructor
  rw [stationaryDuration, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
    ←ofReal_integral_eq_lintegral_ofReal (g.const_mul (2*m)) (.of_forall (fun _ => by positivity)),
    integral_const_mul, slab_halfline_mass hm]
  simp [hm.ne', mul_assoc]

theorem stationary_duration_support (m : ℝ) : ∀ᵐ t ∂stationaryDuration m, 0 ≤ t :=
  (withDensity_absolutelyContinuous _ _).ae_le ((ae_restrict_mem measurableSet_Ioi).mono fun _ h => h.le)

theorem stationary_time_integral {m : ℝ} (hm : 0 < m) (f : ℝ → ℝ) :
    (∫ t in Ioi 0, exp (-(2*m*t)) * f t) = (1/(2*m)) * ∫ t, f t ∂stationaryDuration m := by
  rw [stationaryDuration, integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (.of_forall fun _ => ENNReal.ofReal_lt_top), ←integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t _
  change _ = (1/(2*m))*((ENNReal.ofReal (2*m*exp (-(2*m*t)))).toReal * f t)
  rw [ENNReal.toReal_ofReal (by positivity)]
  field_simp

def stationaryHopIntegral {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (m : ℝ) (A : ℝ × Ω → ℝ) (u : ℝ) :=
  ∫ t in Ioi 0, exp (-(2*m*t)) * ∫ x, exp (-(u*A (t,x))) ∂μ

def StationaryChargeExpansion {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (m : ℝ) (A : ℝ × Ω → ℝ) (D : ℝ) : Prop :=
  let η := (stationaryDuration m).prod μ
  let mass := 1/(2*m)
  let P := fun u => mass * chargeMomentPolynomial η A u
  let F := stationaryHopIntegral μ m A
  (∀ u : ℝ, 0 ≤ u → Integrable (fun x => exp (-(u*A x))) η ∧
    0 < F u ∧ F u ≤ mass ∧ F u = mass * ∫ x, exp (-(u*A x)) ∂η) ∧
    (∀ k : ℕ, k ≤ 9 → iteratedDerivWithin k F (Ici 0) 0 =
      mass * ((-1:ℝ)^k * ∫ x, A x^k ∂η)) ∧
    Tendsto (fun u : ℝ => (F u - P u)/(u^10*log (1/u))) (𝓝[>] 0) (𝓝 (D/(2*m*(Nat.factorial 9:ℝ)))) ∧
    Tendsto (fun e : ℝ => (F (e^2) - P (e^2))/e^20) (𝓝[>] 0) atTop

/-- A finite eleventh Coulomb moment on the joint duration--path law
preserves the cubic Maxwell tail in the half-line time integral. -/
theorem halfline_charge_of_gauss_moment {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {m d κ : ℝ} (hm : 0 < m) (hd : 0 < d) (hk : 0 < κ)
    {ρ : ℝ → ℝ} (hρ : Measurable ρ) (nn : ∀ r, 0 < r → 0 ≤ ρ r)
    [IsProbabilityMeasure (quarticRadiusLaw ρ)] {B ρ₀ : ℝ} (hB : 0 ≤ B) (h0 : 0 < ρ₀)
    (bounded : ∀ r, 0 < r → |ρ r| ≤ B) (tip : Tendsto ρ (𝓝[>] 0) (𝓝 ρ₀))
    (hop : Ω → ℝ × HeatStepSpace) (mh : Measurable hop)
    (law : μ.map hop = (quarticRadiusLaw ρ).prod (heatStepLaw κ))
    (G : ℝ × Ω → ℝ) (mG : Measurable G) (ng : ∀ p, 0 ≤ G p)
    (iG : Integrable (fun p => G p^11) ((stationaryDuration m).prod μ)) :
    let A := fun p : ℝ × Ω => cubicChord d (hop p.2) + G p
    StationaryChargeExpansion μ m A (chordConstant κ ρ₀) := by
  intro A
  letI := stationary_duration_probability hm
  let η := (stationaryDuration m).prod μ
  let H := fun p : ℝ × Ω => hop p.2
  have hH : Measurable H := mh.comp measurable_snd
  have mH : η.map H = (quarticRadiusLaw ρ).prod (heatStepLaw κ) := by
    change η.map (hop ∘ Prod.snd) = _
    rw [←Measure.map_map mh measurable_snd]
    simpa [η] using law
  have ma : Measurable (cubicChord d) := heat_chord_measurable hd (by positivity)
  obtain ⟨_,_,nc,_,_,_⟩ := heat_chord_bounds hd
  have mA : Measurable A := (ma.comp hH).add mG
  have nA (p) : 0 ≤ A p := add_nonneg (nc _ _) (ng p)
  have cb (t : ℝ) : η.real {p | t < cubicChord d (H p)} =
      ((quarticRadiusLaw ρ).prod (heatStepLaw κ)).real {x | t < cubicChord d x} := by
    rw [←mH, map_measureReal_apply hH (measurableSet_lt measurable_const ma)]
    rfl
  have tail := cubic_chord_tail hd hk hρ nn hB bounded tip
  have trueTail := tenth_tail_add_coulomb η (cubicChord d ∘ H) G ng (by norm_num : (10:ℝ)<11)
    (by simpa using iG) (by simpa only [Function.comp_apply,cb] using tail)
  let F := stationaryHopIntegral μ m A
  let L := fun u : ℝ => ∫ x, exp (-(u*A x)) ∂η
  let mass := 1/(2*m)
  have cap (u : ℝ) (hu : 0 ≤ u) (p) : exp (-(u*A p)) ≤ 1 :=
    exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hu (nA p)))
  have integ (u : ℝ) (hu : 0 ≤ u) : Integrable (fun p => exp (-(u*A p))) η := by
    apply Integrable.of_bound (by fun_prop) 1 (.of_forall fun p => ?_)
    simpa only [Real.norm_of_nonneg (exp_pos _).le] using cap u hu p
  have idF (u : ℝ) (hu : 0 ≤ u) : F u = mass * L u := by
    rw [show L u = ∫ t, ∫ x, exp (-(u*A (t,x))) ∂μ ∂stationaryDuration m from integral_prod _ (integ u hu)]
    exact stationary_time_integral hm _
  have jet (k : ℕ) : EqOn (iteratedDerivWithin k F (Ici 0))
      (fun u => mass * iteratedDerivWithin k L (Ici 0) u) (Ici 0) := by
    induction k with
    | zero => exact fun _ hu => idF _ hu
    | succ k ih =>
      intro u hu
      change iteratedDerivWithin (k+1) _ _ u = mass * iteratedDerivWithin (k+1) L _ u
      simp only [iteratedDerivWithin_succ]
      rw [derivWithin_congr ih (ih hu), derivWithin_const_mul_field]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro u hu
    have mp : 0 < mass := by dsimp [mass]; positivity
    have leone : L u ≤ 1 := by
      simpa using integral_mono (integ u hu) (integrable_const (1:ℝ)) (cap u hu)
    rw [show stationaryHopIntegral μ m A u = mass * L u from idF u hu]
    exact ⟨integ u hu, mul_pos mp (integral_exp_pos (integ u hu)), mul_le_of_le_one_right mp.le leone, rfl⟩
  · intro k hj
    exact (jet k left_mem_Ici).trans (congrArg (mass * ·) (laplace_charge_jet η mA nA trueTail k hj))
  · have scaled := (charge_log_coefficient η mA nA trueTail).const_mul mass
    have coeff : mass * (chordConstant κ ρ₀ / (Nat.factorial 9:ℝ)) =
        chordConstant κ ρ₀ / (2*m*(Nat.factorial 9:ℝ)) := by dsimp [mass]; ring
    rw [coeff] at scaled
    apply scaled.congr'
    filter_upwards [self_mem_nhdsWithin] with u hu
    change _ = (F u - mass * chargeMomentPolynomial η A u)/_
    rw [idF u (mem_Ioi.mp hu).le]
    dsimp only [L]
    ring
  · have scaled := (positive_tail_twentieth_order η mA nA (by unfold chordConstant; positivity)
        trueTail).const_mul_atTop (show 0 < mass by dsimp [mass]; positivity)
    apply scaled.congr
    intro e
    change _ = (F _ - mass * chargeMomentPolynomial η A _)/_
    rw [idF _ (sq_nonneg e)]
    dsimp only [L]
    ring

/-- The lifted separation is sampled from the initial radius and held
fixed by the onsite evolution. Negative elapsed times have zero duration. -/
def stationaryOneHopCost {Ω : Type*} (d : ℝ) (r : Ω → C(ℝ,ℝ)) (Y : Ω → HeatStepSpace)
    (p : ℝ × Ω) :=
  let z := fun q : Ω × ℝ => sqrt (r q.1 0) • Y q.1
  cubicChord d (r p.2 0, Y p.2) +
    stationaryGauss (fun _ => d) ((2*π/d)^3) r z (max 0 p.1) p.2

theorem stationary_one_hop_cost_eq {Ω : Type*} {τ : ℝ} (ht : 0 ≤ τ) (d : ℝ)
    (r : Ω → C(ℝ,ℝ)) (Y : Ω → HeatStepSpace) (ω : Ω) :
    stationaryOneHopCost d r Y (τ,ω) = cubicChord d (r ω 0,Y ω) +
      ∫ t in (0:ℝ)..τ, coulombEnergy (fun _ => d) ((2*π/d)^3) (r ω t) (sqrt (r ω 0) • Y ω) := by
  simp only [stationaryOneHopCost,max_eq_right ht,stationaryGauss]

/-- For an independent duration of rate 2m, the physical stationary
post-hop path integral has coefficient D/(2m·9!). The joint Maxwell--Gauss
tail follows from the marked law at zero and translated unit-window laws;
no assumption of independent radial windows is needed. -/
theorem stationary_physical_one_hop_obstruction {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {m d κ : ℝ} (hm : 0 < m) (hd : 0 < d) (hk : 0 < κ)
    {ρ : ℝ → ℝ} (hρ : Measurable ρ) (nn : ∀ b, 0 < b → 0 ≤ ρ b)
    [IsProbabilityMeasure (quarticRadiusLaw ρ)] {B ρ₀ : ℝ} (hB : 0 ≤ B) (h0 : 0 < ρ₀)
    (bounded : ∀ b, 0 < b → |ρ b| ≤ B) (tip : Tendsto ρ (𝓝[>] 0) (𝓝 ρ₀))
    (ν : Measure (RadialHistory 1)) [IsFiniteMeasure ν]
    (r : Ω → C(ℝ,ℝ)) (mr : Measurable r) (positive : ∀ ω t, 0 ≤ t → 0 < r ω t)
    (Y : Ω → HeatStepSpace) (mY : Measurable Y)
    (law : μ.map (fun ω => (r ω 0,Y ω)) = (quarticRadiusLaw ρ).prod (heatStepLaw κ))
    (windows : LocalStationaryWindows μ ν r) :
    StationaryChargeExpansion μ m (stationaryOneHopCost d r Y) (chordConstant κ ρ₀) := by
  let V := (2*π/d)^3
  let δ := fun _ : Fin 3 => d
  let z := fun q : Ω × ℝ => sqrt (r q.1 0) • Y q.1
  have hV : 0 < V := by dsimp [V]; positivity
  have mzero : Measurable (fun ω => r ω 0) :=
    (continuous_eval_const (F := C(ℝ,ℝ)) (0:ℝ)).measurable.comp mr
  have mz : Measurable z := (mzero.sqrt.comp measurable_fst).smul (mY.comp measurable_fst)
  let G := fun p : ℝ × Ω => stationaryGauss δ V r z (max 0 p.1) p.2
  have mG : Measurable G := (measurable_stationary_gauss δ V r z mr mz).comp
    (f := fun p : ℝ × Ω => (max 0 p.1,p.2)) ((measurable_const.max measurable_fst).prodMk measurable_snd)
  have ng (p : ℝ × Ω) : 0 ≤ G p :=
    stationary_gauss_nonneg hd (fun _ => le_rfl) hV r positive z (le_max_left _ _) p.2
  letI := stationary_duration_probability hm
  have supp : ∀ᵐ p : ℝ × Ω ∂(stationaryDuration m).prod μ, 0 ≤ p.1 :=
    Measure.quasiMeasurePreserving_fst.ae (stationary_duration_support m)
  have higher := joint_stationary_gauss_moment hd (fun _ => le_rfl) hV (stationaryDuration m) μ ν r positive mr windows z mz
    (stationary_duration_support m) (stationary_duration_polynomial hm)
  have iG : Integrable (fun p => G p^11) ((stationaryDuration m).prod μ) := by
    apply higher.congr
    filter_upwards [supp] with p hp
    simp only [G, δ, max_eq_right hp]
  exact halfline_charge_of_gauss_moment μ hm hd hk hρ nn hB h0 bounded tip _ (mzero.prodMk mY)
    law G mG ng iG

end UV.SeamResummed
