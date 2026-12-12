import UV.TipFinishResolvent
import UV.NeutralTipCappedTransfer

/-!
Reduction to the bounded-potential matrix identity.  Only the free inverse
gap is used. Positivity, the perturbed gap, removal of the pointwise cap,
the shifted operator integral and its logarithm are consequences.
-/
noncomputable section
namespace UV.SeamResummed
open MeasureTheory Set Filter Real UV.OpticalPairVolume UV.NeutralTipCharge UV.NeutralTipMaxwell
open scoped Topology ComplexInnerProductSpace
open WindowChain

private abbrev Op (H : Type*) [NormedAddCommGroup H] [NormedSpace ℂ H] := H →L[ℂ] H
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private theorem contraction_inverse {D : Op H} (nn : 0 ≤ D) :
    0 ≤ Ring.inverse (1+D) ∧ ‖Ring.inverse (1+D)‖ ≤ 1 := by
  have sa := (ContinuousLinearMap.nonneg_iff_isPositive _).mp nn |>.isSelfAdjoint
  have pos (x : ℝ) (hx : x ∈ spectrum ℝ D) : 1 ≤ 1+x :=
    le_add_of_nonneg_right (spectrum_nonneg_of_nonneg nn hx)
  have idc := cfc_inv (fun x : ℝ => 1+x) D (fun x hx => (zero_lt_one.trans_le (pos x hx)).ne')
    (by fun_prop) sa
  rw [cfc_add D (fun _ => 1) (fun x => x) continuousOn_const continuousOn_id,
    cfc_const_one ℝ D sa,cfc_id' ℝ D sa] at idc
  rw [←idc]
  constructor
  · exact cfc_nonneg (fun x hx => inv_nonneg.mpr (zero_le_one.trans (pos x hx)))
  · apply norm_cfc_le zero_le_one
    intro x hx
    rw [Real.norm_of_nonneg (inv_nonneg.mpr (zero_le_one.trans (pos x hx)))]
    exact inv_le_one_of_one_le₀ (pos x hx)

/-- Adding a nonnegative Coulomb form cannot close the free pair gap. -/
theorem coulomb_inverse_pair_gap [Nontrivial H] {U D : Op H} {m E : ℝ}
    (sU : IsSelfAdjoint U) (nn : 0 ≤ D) (hE : 0 ≤ E+2*m)
    (free : (E+2*m)*‖U‖^2 ≤ 1) (e : ℝ) :
    0 ≤ formResolvent U D (e^2) ∧ InversePairGap (formResolvent U D (e^2)) E m := by
  have h := contraction_inverse (smul_nonneg (sq_nonneg e) nn)
  have pos : 0 ≤ formResolvent U D (e^2) := sU.conjugate_nonneg h.1
  refine ⟨pos,fun x hx => ⟨spectrum_nonneg_of_nonneg pos hx,?_⟩⟩
  have bd : ‖formResolvent U D (e^2)‖ ≤ ‖U‖^2 := by
    rw [formResolvent,sq ‖U‖]
    apply (norm_mul_le ..).trans
    exact mul_le_mul_of_nonneg_right ((norm_mul_le ..).trans
      (mul_le_of_le_one_right (norm_nonneg _) h.2)) (norm_nonneg _)
  apply le_trans _ free
  exact mul_le_mul_of_nonneg_left ((le_abs_self x).trans
    ((spectrum.norm_le_norm_of_mem hx).trans bd)) hE

/-- Restrict the same half-line trajectory and its mark to a slab. -/
def markedRestriction (t : ℝ) (x : NeutralWindows × HeatStepSpace) : NeutralHopSample t :=
  (⟨markedRadius x,fun s hs => neutral_halfline_positive x.1 s hs.1⟩,x.2)

def markedRestrictionLaw (κ t : ℝ) := (markedHalflineLaw κ).map (markedRestriction t)

private theorem measurable_restriction (t : ℝ) : Measurable (markedRestriction t) := by
  apply Measurable.prodMk _ measurable_snd
  change @Measurable _ _ _ (borel (RadialHistory t)) _
  rw [show borel (RadialHistory t) = MeasurableSpace.comap Subtype.val (borel C(ℝ,ℝ)) from borel_comap]
  exact (neutral_halfline_measurable.comp measurable_fst).subtype_mk

theorem halfline_restriction_response {t d : ℝ} (ht : 0 < t) (hd : 0 < d) (κ e : ℝ) :
    (∫ p,exp (-(e^2*timedPhysicalCost d (0,p))) ∂markedRestrictionLaw κ t) =
    ∫ x,exp (-(e^2*stationaryOneHopCost d markedRadius Prod.snd (t,x))) ∂markedHalflineLaw κ := by
  have mh : Measurable (fun p : NeutralHopSample t => timedHop (0,p)) :=
    measurable_timedHop.comp measurable_prodMk_left
  have mc : Measurable (fun p : NeutralHopSample t => timedPhysicalCost d (0,p)) := by
    refine ((heat_chord_measurable hd (by positivity : 0 < (2*π/d)^3)).comp mh).add ?_
    exact measurable_coulomb_after ht.le _ (fun _ => 0) Prod.fst
      (fun q => sqrt (timedHop (0,q.1)).1 • (timedHop (0,q.1)).2) measurable_const
      measurable_fst (((measurable_fst.comp mh).sqrt.smul (measurable_snd.comp mh)).comp measurable_fst)
  rw [markedRestrictionLaw,integral_map (measurable_restriction t).aemeasurable
    (mc.const_mul (e^2)).neg.exp.aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards with x
  rw [stationary_one_hop_cost_eq ht.le,timedPhysicalCost,
    coulomb_after_eq_interval (show (0:ℝ) ∈ Icc 0 t from ⟨le_rfl,ht.le⟩)]
  rfl

/-- For each duration and each cap, the only transfer input is the
unperturbed finite-time heat pairing. The reduced resolvent is derived. -/
theorem neutral_reduced_pair_of_capped [Nontrivial H] {m d κ E M : ℝ}
    (hm : 0 < m) (hd : 0 < d) (hk : 0 < κ)
    {U D : Op H} (sU : IsSelfAdjoint U) (nn : 0 ≤ D)
    (hE : 0 ≤ E+2*m) (free : (E+2*m)*‖U‖^2 ≤ 1)
    (Dn : ℕ → Op H) (sn : ∀ n, IsSelfAdjoint (Dn n))
    (bound : ∀ n : ℕ, 0<n → ‖D-Dn n‖≤M/n) (pair w : H) (e : ℝ)
    (boundedFK : ∀ t : ℝ, 0 < t → ∀ n : ℕ,
      ⟪pair,cfc (inverseHeat t) (formResolvent U (Dn n) (e^2)) w⟫ =
        ((exp (-(E*t))*exp (-(2*m*t))*
          (∫ p,exp (-(e^2*cappedHopCost d 0 n p)) ∂markedRestrictionLaw κ t):ℝ):ℂ)) :
    ⟪pair,reducedPairResolvent (formResolvent U D (e^2)) E w⟫ =
      (stationaryHopIntegral (markedHalflineLaw κ) m
        (stationaryOneHopCost d markedRadius Prod.snd) (e^2) : ℂ) := by
  letI := neutral_window_probability
  letI := heat_step_probability hk
  haveI : IsProbabilityMeasure (markedHalflineLaw κ) := by unfold markedHalflineLaw; infer_instance
  obtain ⟨pos,gap⟩ := coulomb_inverse_pair_gap sU nn hE free e
  have sa := (ContinuousLinearMap.nonneg_iff_isPositive _).mp pos |>.isSelfAdjoint
  rw [reduced_pair_heat_pairing hm sa gap,stationaryHopIntegral,←integral_complex_ofReal]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  have ht0 : 0 < t := ht
  haveI : IsProbabilityMeasure (markedRestrictionLaw κ t) :=
    Measure.isProbabilityMeasure_map (measurable_restriction t).aemeasurable
  have h := uncapped_pair_matrix_of_bounded_feynman_kac hd
    (show (0:ℝ) ∈ Icc 0 t from ⟨le_rfl,ht0.le⟩) (markedRestrictionLaw κ t)
    U D Dn sU nn sn bound pair w e (exp (-(E*t))*exp (-(2*m*t)))
    (by simpa only [sub_zero] using boundedFK t ht)
  rw [sub_zero,halfline_restriction_response ht0 hd] at h
  dsimp only
  rw [h,←Complex.ofReal_mul,←mul_assoc,←mul_assoc,←exp_add,add_neg_cancel,exp_zero,one_mul]


/-- The nine Taylor coefficients and the logarithmic coefficient for the
operator matrix element. The finite-cap heat identity is explicit and
remains a separate requirement on the realization of the pair sector. -/
theorem neutral_reduced_pair_log_of_capped [Nontrivial H] {m d κ E M : ℝ}
    (hm : 0 < m) (hd : 0 < d) (hk : 0 < κ)
    {U D : Op H} (sU : IsSelfAdjoint U) (nn : 0 ≤ D)
    (hE : 0 ≤ E+2*m) (free : (E+2*m)*‖U‖^2 ≤ 1)
    (Dn : ℕ → Op H) (sn : ∀ n, IsSelfAdjoint (Dn n))
    (bound : ∀ n : ℕ, 0<n → ‖D-Dn n‖≤M/n) (pair : H) (w : ℝ → H)
    (boundedFK : ∀ e t : ℝ, 0 < t → ∀ n : ℕ,
      ⟪pair,cfc (inverseHeat t) (formResolvent U (Dn n) (e^2)) (w e)⟫ =
        ((exp (-(E*t))*exp (-(2*m*t))*
          (∫ p,exp (-(e^2*cappedHopCost d 0 n p)) ∂markedRestrictionLaw κ t):ℝ):ℂ)) :
    let A := stationaryOneHopCost d markedRadius Prod.snd
    let η := (stationaryDuration m).prod (markedHalflineLaw κ)
    let F := fun u : ℝ => ⟪pair,reducedPairResolvent (formResolvent U D u) E (w (sqrt u))⟫.re
    let P := fun u => 1/(2*m) * chargeMomentPolynomial η A u
    (∀ k : ℕ, k ≤ 9 → iteratedDerivWithin k F (Ici 0) 0 =
      1/(2*m) * ((-1:ℝ)^k * ∫ x, A x^k ∂η)) ∧
    Tendsto (fun u : ℝ => (F u - P u)/(u^10*log (1/u))) (𝓝[>] 0)
      (𝓝 (chordConstant κ (neutralTipValue^2)/(2*m*(Nat.factorial 9:ℝ)))) := by
  intro A η F P
  have eq : EqOn F (stationaryHopIntegral (markedHalflineLaw κ) m A) (Ici 0) := by
    intro u hu
    have z := neutral_reduced_pair_of_capped hm hd hk sU nn hE free Dn sn bound pair
      (w (sqrt u)) _ (boundedFK (sqrt u))
    rw [sq_sqrt hu] at z
    exact congrArg Complex.re z
  obtain ⟨_,jet,lim,_⟩ := neutral_halfline_charge_expansion hm hd hk
  refine ⟨fun k hk' => (iteratedDerivWithin_congr eq Set.left_mem_Ici).trans (jet k hk'),?_⟩
  apply lim.congr'
  filter_upwards [self_mem_nhdsWithin] with u hu
  rw [eq (show u ∈ Ici 0 from (show 0 < u from hu).le)]

end UV.SeamResummed
