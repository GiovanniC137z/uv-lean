import UV.CompletionWilsonSoftRadiusPolarization

/-! Passage of the literal connected coefficient through the source limit.

The deterministic amputated interval is bounded on the allowed
history cube, so the same measured-source moment theorem applies
to it as to the actual Gaussian interval. Consequently both sides
of the finite connected identity have their own proved expectation
and derivative limits. Equality of those limits gives the actual
full-source identity, before any vacuum division or Taylor factor.
-/

noncomputable section
open MeasureTheory Finset Filter Set
open scoped Topology ComplexConjugate ENNReal
open UV.ExtendCurvaturePotential UV.FurtherCurvatureShell UV.WilsonCharge

namespace UV.WilsonSoft

private abbrev Mtorus := normalizedTorusVolume

theorem soft_quadrature_geometry_measurable (p : TorusMode) (probe : Fin 4)
    (a : ℂ) (j : Fin 4) (b : Bool) :
    Measurable (fun q : WilsonGeometry × Torus =>
      softQuadratureProfile (fun k => (q.1.2 k : ℝ)) p probe a j b q.2) := by
  by_cases hj : j = probe
  · simp only [softQuadratureProfile, if_pos hj]
    exact ((measurable_subtype_coe.comp ((measurable_pi_apply j).comp measurable_fst.snd)).const_mul _).mul
      ((Complex.continuous_re.measurable.comp
        ((torusCharacter p).continuous.measurable.const_mul (conj a))).comp measurable_snd)
  · simp only [softQuadratureProfile, if_neg hj]
    exact measurable_const

theorem soft_quadrature_geometry_bound (g : WilsonGeometry) (p : TorusMode) (probe : Fin 4)
    (a : ℂ) (j : Fin 4) (b : Bool) (x : Torus) :
    ‖softQuadratureProfile (fun k => (g.2 k : ℝ)) p probe a j b x‖ ≤ 2 * ‖a‖ := by
  by_cases hj : j = probe
  · have realpart : |(conj a * torusCharacter p x).re| ≤ ‖a‖ := by
      simpa only [norm_mul, Complex.norm_conj, torusCharacter_point_norm, mul_one] using
        Complex.abs_re_le_norm (conj a * torusCharacter p x)
    have length : |(g.2 j : ℝ)| ≤ 2 := by
      rw [abs_of_nonneg (zero_le_one.trans (g.2 j).2.1)]
      exact (g.2 j).2.2
    have sign : |portSign b| = 1 := by cases b <;> norm_num [portSign]
    simpa only [softQuadratureProfile, if_pos hj, Real.norm_eq_abs, abs_mul, sign, one_mul] using
      mul_le_mul length realpart (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 2)
  · simp only [softQuadratureProfile, if_neg hj, norm_zero]
    positivity

theorem soft_quadrature_geometry_moments (ρ : Measure WilsonGeometry) [IsProbabilityMeasure ρ]
    (p : TorusMode) (probe : Fin 4) (a : ℂ) (j : Fin 4) (b : Bool) (n : ℕ) :
    MemLp (fun q : WilsonGeometry × Torus =>
      |softQuadratureProfile (fun k => (q.1.2 k : ℝ)) p probe a j b q.2| ^ n) 2
        (ρ.prod Mtorus) := by
  apply MemLp.of_bound (((soft_quadrature_geometry_measurable p probe a j b).abs).pow_const n).aestronglyMeasurable
    ((2 * ‖a‖) ^ n)
  apply Filter.Eventually.of_forall
  intro q
  simpa only [Real.norm_eq_abs, abs_pow, abs_abs] using
    pow_le_pow_left₀ (abs_nonneg _) (soft_quadrature_geometry_bound q.1 p probe a j b q.2) n

theorem soft_radius_quadrature_observable_orders {R : ℝ} (hR : 1 ≤ R)
    (M : ℝ) {w : ℝ} (hw : 0 ≤ w) (ρ : Measure WilsonGeometry) [IsProbabilityMeasure ρ]
    (p : TorusMode) (probe : Fin 4) (a : ℂ)
    (f : WilsonGeometry → ℂ) (hf : MemLp f 2 ρ) :
    let N := fun e (g : WilsonGeometry) => softNonlinearWeight hR M w 1
      (fun b => (g.2 b : ℝ)) probe p (e • softQuadratureAmplitudes a)
    let cut := fun s e (g : WilsonGeometry) => softNonlinearCutWeight hR M w 1
      (fun b => (g.2 b : ℝ)) probe p (spinBox s) (e • softQuadratureAmplitudes a)
    ContDiff ℝ (⊤ : ℕ∞) (fun e => ∫ g, f g * N e g ∂ρ) ∧
      (∀ s (n : ℕ) (e : ℝ),
        Integrable (fun g => f g * iteratedDeriv n (fun v => cut s v g) e) ρ ∧
        iteratedDeriv n (fun v => ∫ g, f g * cut s v g ∂ρ) e =
          ∫ g, f g * iteratedDeriv n (fun v => cut s v g) e ∂ρ) ∧
      ∀ (n : ℕ) (e : ℝ),
        Integrable (fun g => f g * iteratedDeriv n (fun v => N v g) e) ρ ∧
        iteratedDeriv n (fun v => ∫ g, f g * N v g ∂ρ) e =
          ∫ g, f g * iteratedDeriv n (fun v => N v g) e ∂ρ ∧
        Tendsto (fun s => iteratedDeriv n (fun v => ∫ g, f g * cut s v g ∂ρ) e)
          atTop (𝓝 (iteratedDeriv n (fun v => ∫ g, f g * N v g ∂ρ) e)) := by
  intro N cut
  let h := fun g : WilsonGeometry => fun j => (g.2 j : ℝ)
  have mh (j) : Measurable (fun g : WilsonGeometry => h g j) :=
    measurable_subtype_coe.comp ((measurable_pi_apply j).comp measurable_snd)
  have hh (g) (j) : h g j ∈ Icc (1 : ℝ) 2 := (g.2 j).2
  let X := fun g => softQuadratureProfile (h g) p probe a
  let mX := soft_quadrature_geometry_measurable p probe a
  have joint := soft_quadrature_geometry_moments ρ p probe a
  have source : softRadiusRandomWeight (X := X) hR M w h mX = N := by
    funext e g
    refine (congrFun (soft_radius_random_weight_on_good (X := X) hR M w h mX g
      (soft_quadrature_profile_moments (h g) p probe a)) e).trans ?_
    exact soft_radius_quadrature_weight hR M w (h g) p probe a e
  have finite (s : Finset TorusMode) :
      (fun e g => softRadiusSampleWeight s R M w (h g)
        (fun j b x => phaseMark 0 e (X g j b x))) = cut s := by
    funext e g
    have curve := soft_radius_sample_curve_cut hR M w (h g)
      (fun j b => (soft_quadrature_profile_continuous (h g) p probe a j b).measurable)
      (soft_quadrature_profile_moments (h g) p probe a) s
    rw [congrFun curve e, Function.comp_apply]
    rw [show softRadiusMeasuredSource hR M w (h g) _ _ 0 e = _ from
      soft_radius_quadrature_source hR M w (h g) p probe a e]
    rfl
  have point (s : Finset TorusMode) (e : ℝ) (g : WilsonGeometry) :
      softRadiusSampleWeight s R M w (h g) (fun j b x => phaseMark 0 e (X g j b x)) = cut s e g :=
    congrFun (congrFun (finite s) e) g
  have full := soft_radius_averaged_sample_orders (μ := ρ) (X := X) hR M hw h mh hh mX joint f hf
  simp only [source, point] at full
  refine ⟨full.1, fun s n e => ?_, full.2.2⟩
  have finiteOrders := (soft_radius_finite_average_orders (μ := ρ) (X := X) hR M hw h mh hh mX joint s f hf).2 n e
  simpa only [point] using finiteOrders

def softRadiusTransferSquare (R : ℝ) (p : TorusMode) (g : WilsonGeometry) : ℝ :=
  wilsonBoundaryTransfer g.1 (softRadiusEnergy R p) ^ 2

theorem soft_radius_transfer_square_mem_two {R : ℝ} (hR : 1 ≤ R)
    {p : TorusMode} (hp : p ≠ 0) (ρ : Measure WilsonGeometry) [IsProbabilityMeasure ρ] :
    MemLp (fun g => (softRadiusTransferSquare R p g : ℂ)) 2 ρ := by
  have hz : 0 < softRadiusEnergy R p :=
    div_pos (mode_energy_pos hp) (sq_pos_of_pos (zero_lt_one.trans_le hR))
  have meas : Measurable (fun g : WilsonGeometry => wilsonBoundaryTransfer g.1 (softRadiusEnergy R p)) := by
    simp only [wilson_boundary_transfer_formula (Subtype.property _) hz]
    fun_prop
  apply MemLp.of_bound (Complex.continuous_ofReal.measurable.comp (meas.pow_const 2)).aestronglyMeasurable 1
  apply Filter.Eventually.of_forall
  intro g
  have bounds := wilson_boundary_transfer_range g.1.2.le hz.le
  have hn : 0 ≤ wilsonBoundaryTransfer g.1 (softRadiusEnergy R p) :=
    (Real.exp_pos _).le.trans bounds.1
  simpa only [Function.comp_apply, softRadiusTransferSquare, Complex.norm_real, Real.norm_eq_abs,
    abs_pow, abs_of_nonneg hn, one_pow] using pow_le_pow_left₀ hn bounds.2 2

def softRadiusCenteredPartition {R : ℝ} (hR : 1 ≤ R) (M w : ℝ)
    {Z : IntervalSlot → PhotonSample → ℝ}
    (hZ : Measurable (fun q : IntervalSlot × PhotonSample => Z q.1 q.2))
    (η : Measure (Fin 4 → HopLength)) (ν : Measure PhotonSample) (d : ℝ)
    (a b : FourierBoundaryPort) (e : ℝ) : ℂ :=
  ∫ t : SoftRadiusGeometrySample, (softRadiusCenteredBoundary hR Z t.1 a b t.2 : ℂ) *
    softRadiusJointWeight hR M w hZ e t ∂((normalizedReturn d).prod η).prod (ν.prod ν)

/-- Equality of the two independently justified cutoff limits gives
the actual connected second derivative of the full source average. -/
theorem soft_radius_full_source_connected_second {R d : ℝ} (hR : 1 ≤ R) (hd : 0 < d)
    (M : ℝ) {w : ℝ} (hw : 0 ≤ w)
    (η : Measure (Fin 4 → HopLength)) [IsProbabilityMeasure η]
    {ν : Measure PhotonSample} [IsProbabilityMeasure ν]
    {Z : IntervalSlot → PhotonSample → ℝ} (field : IsRadiusIntervalField hR ν Z)
    (hZ : Measurable (fun q : IntervalSlot × PhotonSample => Z q.1 q.2))
    {p : TorusMode} (hp : p ≠ 0) (probe : Fin 4) (hpj : p probe = 0) (a : ℂ) :
    let ρ := (normalizedReturn d).prod η
    let A : FourierBoundaryPort := (⟨p, hp⟩, probe, a)
    (softRadiusEnergy R p : ℂ) ^ 2 *
        iteratedDeriv 2 (softRadiusCenteredPartition hR M w hZ η ν d A A) 0 =
      2 * ∫ g, (softRadiusTransferSquare R p g : ℂ) *
        iteratedDeriv 2 (fun e : ℝ => softNonlinearWeight hR M w 1
          (fun b => (g.2 b : ℝ)) probe p (e • softQuadratureAmplitudes a)) 0 ∂ρ := by
  letI : IsProbabilityMeasure (normalizedReturn d) := normalized_return_probability hd
  intro ρ A
  let f := fun t : SoftRadiusGeometrySample => (softRadiusCenteredBoundary hR Z t.1 A A t.2 : ℂ)
  let τ := fun g : WilsonGeometry => (softRadiusTransferSquare R p g : ℂ)
  have joint := soft_radius_joint_observable_orders hR hd M hw η field hZ f
    (soft_radius_centered_boundary_mem_two hR hd η field A A)
  have quad := soft_radius_quadrature_observable_orders hR M hw ρ p probe a τ
    (soft_radius_transfer_square_mem_two hR hp ρ)
  have finite (s : Finset TorusMode) :
      (softRadiusEnergy R p : ℂ) ^ 2 *
        iteratedDeriv 2 (fun e => ∫ t, f t * softRadiusJointCutWeight s R M w Z e t
          ∂ρ.prod (ν.prod ν)) 0 =
      2 * iteratedDeriv 2 (fun e : ℝ => ∫ g, τ g * softNonlinearCutWeight hR M w 1
        (fun b => (g.2 b : ℝ)) probe p (spinBox s) (e • softQuadratureAmplitudes a) ∂ρ) 0 := by
    rw [(joint.2.1 s 2 0).2, (quad.2.1 s 2 0).2]
    have exactFinite := (soft_radius_finite_source_connected_second hR hd s M hw η field hZ hp probe hpj a).2.2
    refine exactFinite.trans ?_
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with g
    simp only [τ, softRadiusTransferSquare, Complex.ofReal_mul, Complex.ofReal_ofNat, mul_assoc]
  have left := (tendsto_const_nhds (x := (softRadiusEnergy R p : ℂ) ^ 2)).mul (joint.2.2 2 0).2.2
  have right := (tendsto_const_nhds (x := (2 : ℂ))).mul (quad.2.2 2 0).2.2
  have equal := tendsto_nhds_unique left (right.congr (fun s => (finite s).symm))
  rw [(quad.2.2 2 0).2.1] at equal
  exact equal

end UV.WilsonSoft
