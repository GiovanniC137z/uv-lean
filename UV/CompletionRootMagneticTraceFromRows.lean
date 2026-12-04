import UV.CompletionRootMagneticLocalTrace

/-! Reusable local trace argument for actual represented self-adjoint
half-time operators. The magnetic and free instantiations derive the
row representation and finite row norm from their constructed Fourier
operators; this lemma only assembles the Hilbert--Schmidt/trace step.
-/

noncomputable section
open scoped Function
open scoped NNReal
open MeasureTheory Filter Set
open scoped ENNReal InnerProductSpace
open UV.RootMagneticLocalTrace

namespace UV.RootMagneticTraceFromRows

theorem separableHilbertBasis_countable {H ι : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [SecondCountableTopology H]
    (B : HilbertBasis ι ℂ H) : Countable ι := by
  have hd : Pairwise (Disjoint on (fun i => Metric.ball (B i) (1 / 2 : ℝ))) := by
    intro i j hij
    apply Metric.ball_disjoint_ball
    have hsq : dist (B i) (B j) ^ 2 = 2 := by
      rw [dist_eq_norm, @norm_sub_sq ℂ]
      rw [B.orthonormal.norm_eq_one, B.orthonormal.norm_eq_one,
        B.orthonormal.inner_eq_zero hij]
      norm_num
    nlinarith [dist_nonneg (x := B i) (y := B j)]
  exact hd.countable_of_isOpen_disjoint (fun _ => Metric.isOpen_ball)
    (fun i => ⟨B i, Metric.mem_ball_self (by norm_num)⟩)

private theorem basis_parseval {H ι : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (B : HilbertBasis ι ℂ H) (f : H) :
    (∑' i, ENNReal.ofReal (‖⟪f, B i⟫_ℂ‖ ^ 2)) = ENNReal.ofReal (‖f‖ ^ 2) := by
  have h := lp.hasSum_norm (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) (B.repr f)
  have hs : HasSum (fun i => ‖⟪f, B i⟫_ℂ‖ ^ 2) (‖f‖ ^ 2) := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two, B.repr_apply_apply,
      LinearIsometryEquiv.norm_map, norm_inner_symm] using h
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) hs.summable, hs.tsum_eq]

variable {X : Type*} [MeasurableSpace X] (μ : Measure X)

theorem represented_local_columns {ι : Type*} [Countable ι]
    (B : HilbertBasis ι ℂ (Lp ℂ 2 μ)) (H : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)
    (rows : X → Lp ℂ 2 μ) (D : ℝ) (hNorm : ∀ x, ‖rows x‖ ^ 2 = D)
    (hRows : ∀ f, ⇑(H f) =ᵐ[μ] fun x => ⟪rows x, f⟫_ℂ)
    (S : Set X) (hS : MeasurableSet S) :
    (∑' i, ENNReal.ofReal (‖localProjection μ S hS (H (B i))‖ ^ 2)) =
      μ S * ENNReal.ofReal D := by
  simp_rw [localProjection_norm_square]
  rw [← lintegral_tsum (fun i =>
    (((Lp.aestronglyMeasurable (H (B i))).norm.aemeasurable.pow_const 2).ennreal_ofReal).mono_measure Measure.restrict_le_self)]
  have hAll : ∀ᵐ x ∂μ, ∀ i, H (B i) x = ⟪rows x, B i⟫_ℂ :=
    ae_all_iff.mpr (fun i => hRows (B i))
  calc
    _ = ∫⁻ _x in S, ENNReal.ofReal D ∂μ := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_of_ae hAll] with x hx
      simp_rw [hx]
      rw [basis_parseval B, hNorm]
    _ = _ := by simp [mul_comm]

/-- The conclusion is an actual positive localized operator trace.
All spectral, differential and kernel identifications must be supplied
by proved instantiations of the explicit row hypotheses. -/
theorem represented_local_trace {ι : Type*} [Countable ι]
    (B : HilbertBasis ι ℂ (Lp ℂ 2 μ)) (H K : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)
    (hH : H.adjoint = H) (hK : H.comp H = K)
    (rows : X → Lp ℂ 2 μ) (D : ℝ) (hD : 0 ≤ D)
    (hNorm : ∀ x, ‖rows x‖ ^ 2 = D)
    (hRows : ∀ f, ⇑(H f) =ᵐ[μ] fun x => ⟪rows x, f⟫_ℂ)
    (S : Set X) (hS : MeasurableSet S) (hfin : μ S ≠ ∞) :
    let P := localProjection μ S hS
    Summable (fun i => (⟪P (K (P (B i))), B i⟫_ℂ).re) ∧
      (∑' i, (⟪P (K (P (B i))), B i⟫_ℂ).re) = μ.real S * D := by
  let P := localProjection μ S hS
  let A := P.comp H
  have hcols := represented_local_columns μ B H rows D hNorm hRows S hS
  have htop : (∑' i, ENNReal.ofReal (‖A (B i)‖ ^ 2)) ≠ ∞ := by
    change (∑' i, ENNReal.ofReal (‖P (H (B i))‖ ^ 2)) ≠ ∞
    rw [hcols]
    exact ENNReal.mul_ne_top hfin ENNReal.ofReal_ne_top
  have hs : Summable (fun i => ‖A (B i)‖ ^ 2) :=
    (ENNReal.summable_toReal htop).congr (fun i => ENNReal.toReal_ofReal (sq_nonneg _))
  have hval : (∑' i, ‖A (B i)‖ ^ 2) = μ.real S * D := by
    change (∑' i, ENNReal.ofReal (‖A (B i)‖ ^ 2)) = _ at hcols
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) hs] at hcols
    have h := congrArg ENNReal.toReal hcols
    simpa only [ENNReal.toReal_ofReal (tsum_nonneg (fun _ => sq_nonneg _)),
      ENNReal.toReal_mul, ENNReal.toReal_ofReal hD, Measure.real] using h
  have hfac : P.comp (K.comp P) = A.comp A.adjoint := by
    dsimp [A]
    rw [ContinuousLinearMap.adjoint_comp, hH, localProjection_adjoint]
    ext1 f
    change P (K (P f)) = P (H (H (P f)))
    rw [← hK]
    rfl
  have hdiag (i : ι) : (⟪P (K (P (B i))), B i⟫_ℂ).re = ‖A.adjoint (B i)‖ ^ 2 := by
    change (⟪(P.comp (K.comp P)) (B i), B i⟫_ℂ).re = _
    rw [hfac]
    simpa only [ContinuousLinearMap.adjoint_adjoint] using
      (ContinuousLinearMap.apply_norm_sq_eq_inner_adjoint_left A.adjoint (B i)).symm
  constructor
  · exact (UV.ExpandedHilbertSchmidt.adjoint_columns_bound B B A hs).1.congr
      (fun i => (hdiag i).symm)
  · exact (tsum_congr hdiag).trans ((UV.ExpandedHilbertSchmidt.adjoint_columns_eq B B A hs).trans hval)

end UV.RootMagneticTraceFromRows

run_cmd do
  if ← Lean.MonadLog.hasErrors then
    throwError "Earlier source errors prevent the represented local-trace assembly audit"
  let env ← Lean.getEnv
  let roots : Array Lean.Name := #[
    `UV.RootMagneticTraceFromRows.separableHilbertBasis_countable,
    `UV.RootMagneticTraceFromRows.represented_local_columns,
    `UV.RootMagneticTraceFromRows.represented_local_trace
  ]
  for name in roots do
    unless env.contains name do throwError "Missing represented local-trace assembly theorem {name}"
  let names := env.constants.toList.filterMap fun (name, _) =>
    if (`UV.RootMagneticTraceFromRows).isPrefixOf name ||
        name.toString.startsWith "_private.UV.CompletionRootMagneticTraceFromRows"
      then some name else none
  let action : Lean.CollectAxioms.M Unit := do
    for name in names do Lean.CollectAxioms.collect name
  let (_, state) := (action.run env).run {}
  let allowed : Array Lean.Name := #[`propext, `Classical.choice, `Quot.sound]
  for name in state.axioms do
    unless allowed.contains name do throwError "Unapproved represented local-trace assembly axiom {name}"
  Lean.logInfo m!"Represented local-trace assembly public roots: {roots.size}"
  Lean.logInfo m!"Represented local-trace assembly compiled declarations: {names.length}"
  Lean.logInfo m!"Represented local-trace assembly transitive axioms: {state.axioms.toList}"
