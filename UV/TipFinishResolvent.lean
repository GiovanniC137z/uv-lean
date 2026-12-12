import UV.TipFinishHalfline
import UV.NeutralTipDuhamelColumn

/-!
The reduced resolvent on the gapped pair sector.  If R is the positive
inverse Hamiltonian on that sector and E is the vacuum energy, the
reduced resolvent there is R (1 − E R)⁻¹.  The CFC proof of its half-line
representation includes zero in the inverse spectrum.  It applies in
infinite dimension without an eigenbasis or a finite energy cutoff.
-/
noncomputable section
namespace UV.SeamResummed
open MeasureTheory Set Filter Real UV.OpticalPairVolume UV.NeutralTipCharge
open scoped Topology ComplexInnerProductSpace

private abbrev Op (H : Type*) [NormedAddCommGroup H] [NormedSpace ℂ H] := H →L[ℂ] H
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The inverse spectrum of a sector with energy at least E + 2m. -/
def InversePairGap (R : Op H) (E m : ℝ) : Prop :=
  ∀ x ∈ spectrum ℝ R, 0 ≤ x ∧ (E+2*m)*x ≤ 1

def reducedPairResolvent (R : Op H) (E : ℝ) : Op H :=
  R * Ring.inverse (1 - E • R)

private def shifted (E t x : ℝ) := exp (E*t)*inverseHeat t x

private theorem energy_gap {x E m : ℝ} (hx : 0 < x) (gap : (E+2*m)*x ≤ 1) :
    E - 1/x ≤ -(2*m) := by
  have h := (le_div_iff₀ hx).mpr gap
  linarith

private theorem shifted_positive {E t x : ℝ} (ht : 0 < t) (hx : 0 < x) :
    shifted E t x = exp ((E-1/x)*t) := by
  rw [shifted,inverseHeat_positive_energy hx ht,←exp_add]
  congr 1
  ring

private theorem shifted_bound {x E t m : ℝ} (ht : 0 < t) (hx : 0 ≤ x)
    (gap : (E+2*m)*x ≤ 1) : ‖shifted E t x‖ ≤ exp (-(2*m)*t) := by
  rcases hx.eq_or_lt with rfl | hp
  · simp [shifted,inverseHeat,(exp_pos _).le]
  rw [shifted_positive ht hp,Real.norm_of_nonneg (exp_pos _).le]
  exact exp_le_exp.mpr (mul_le_mul_of_nonneg_right (energy_gap hp gap) ht.le)

private theorem shifted_integral {E x m : ℝ} (hm : 0 < m) (hx : 0 ≤ x)
    (gap : (E+2*m)*x ≤ 1) : (∫ t in Ioi 0, shifted E t x) = x/(1-E*x) := by
  rcases hx.eq_or_lt with rfl | hp
  · simp [shifted,inverseHeat]
  have ne : E-1/x < 0 := (energy_gap hp gap).trans_lt (by linarith)
  have den : 0 < 1-E*x := by nlinarith
  rw [setIntegral_congr_fun measurableSet_Ioi (g:=fun t => exp ((E-1/x)*t))
    (fun t ht => shifted_positive ht hp),integral_exp_mul_Ioi ne 0,mul_zero,exp_zero]
  rw [div_eq_div_iff ne.ne den.ne']
  field_simp
  ring

private theorem shifted_continuous (E : ℝ) (R : Op H) :
    ContinuousOn (Function.uncurry (shifted E)) (Ioi 0 ×ˢ spectrum ℝ R) := by
  change ContinuousOn (fun z : ℝ×ℝ => exp (E*z.1)*expNegInvGlue (z.2/z.1)) _
  apply ContinuousOn.mul (by fun_prop)
  apply (expNegInvGlue.contDiff (n:=1)).continuous.comp_continuousOn
  exact continuous_snd.continuousOn.div continuous_fst.continuousOn
    (fun z h => (show 0 < z.1 from h.1).ne')

private theorem denominator_nonzero {R : Op H} {m E : ℝ} (hm : 0 < m) (gap : InversePairGap R E m) :
    ∀ x ∈ spectrum ℝ R, 1-E*x ≠ 0 := by
  intro x hx
  obtain ⟨x0,cap⟩ := gap x hx
  rcases x0.eq_or_lt with rfl | hp
  · simp
  exact ne_of_gt (by nlinarith)

theorem reduced_pair_denominator_unit {R : Op H} {m E : ℝ} (hm : 0 < m) (sa : IsSelfAdjoint R)
    (gap : InversePairGap R E m) : IsUnit (1 - E • R) := by
  have h := (isUnit_cfc_iff (fun x => 1-E*x) R (by fun_prop) sa).mpr (denominator_nonzero hm gap)
  rwa [cfc_sub (fun _ => 1) (fun x => E*x) R continuousOn_const (by fun_prop),
    cfc_const_one ℝ R sa,cfc_const_mul_id E R sa] at h

/-- The gap gives an integrable norm majorant, so the inverse above is
the Bochner integral of the vacuum-energy-shifted pair heat operators. -/
theorem reduced_pair_heat_integral {R : Op H} {m E : ℝ} (hm : 0 < m)
    (sa : IsSelfAdjoint R) (gap : InversePairGap R E m) :
    IntegrableOn (fun t => exp (E*t) • cfc (inverseHeat t) R) (Ioi 0) ∧
    reducedPairResolvent R E = ∫ t in Ioi 0, exp (E*t) • cfc (inverseHeat t) R := by
  letI : SecondCountableTopologyEither ℝ C(spectrum ℝ R, ℝ) := ⟨Or.inl inferInstance⟩
  have hi := integrableOn_exp_mul_Ioi (a:=-(2*m)) (neg_lt_zero.mpr (by positivity)) 0
  have bd : ∀ᵐ t : ℝ ∂volume.restrict (Ioi 0), ∀ x ∈ spectrum ℝ R,
      ‖shifted E t x‖ ≤ exp (-(2*m)*t) :=
    (ae_restrict_mem measurableSet_Ioi).mono fun _ ht x hx =>
      shifted_bound ht (gap x hx).1 (gap x hx).2
  have eq (t : ℝ) : cfc (shifted E t) R = exp (E*t) • cfc (inverseHeat t) R := by
    apply cfc_const_mul
    exact (expNegInvGlue.contDiff (n:=1)).continuous.comp_continuousOn (by fun_prop)
  have int := integrableOn_cfc measurableSet_Ioi (shifted E) (fun t => exp (-(2*m)*t))
    R (shifted_continuous E R) bd hi.hasFiniteIntegral sa
  have op := cfc_setIntegral measurableSet_Ioi (shifted E) (fun t => exp (-(2*m)*t))
    R (shifted_continuous E R) bd hi.hasFiniteIntegral sa
  simp_rw [eq] at int op
  refine ⟨int,?_⟩
  rw [←op]
  symm
  calc
    _ = cfc (fun x => x/(1-E*x)) R :=
      cfc_congr (fun x hx => shifted_integral hm (gap x hx).1 (gap x hx).2)
    _ = reducedPairResolvent R E := by
      rw [cfc_map_div (fun x => x) (fun x => 1-E*x) R (denominator_nonzero hm gap)
        continuousOn_id (by fun_prop) sa,cfc_id' ℝ R sa,
        cfc_sub (fun _ => 1) (fun x => E*x) R continuousOn_const (by fun_prop),
        cfc_const_one ℝ R sa,cfc_const_mul_id E R sa]
      rfl

theorem reduced_pair_heat_pairing {R : Op H} {m E : ℝ} (hm : 0 < m)
    (sa : IsSelfAdjoint R) (gap : InversePairGap R E m) (pair w : H) :
    ⟪pair,reducedPairResolvent R E w⟫ =
      ∫ t in Ioi 0, (exp (E*t):ℂ)*⟪pair,cfc (inverseHeat t) R w⟫ := by
  obtain ⟨hi,eq⟩ := reduced_pair_heat_integral hm sa gap
  let L := (innerSL ℂ pair).comp (ContinuousLinearMap.apply ℂ H w)
  rw [eq]
  change L (∫ t in Ioi (0:ℝ), _) = _
  rw [←L.integral_comp_comm hi]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t _
  change ⟪pair,(exp (E*t):ℂ) • (cfc (inverseHeat t) R w)⟫ = _
  rw [inner_smul_right]

end UV.SeamResummed
