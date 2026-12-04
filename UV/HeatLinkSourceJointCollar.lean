import UV.HeatLinkSourceCollar
import UV.ExpandedRadialOperatorHeatPreparation

/-! One shared normal readout at the jointly short endpoint. The spectral
construction supplies the actual heat operator on the charged Friedrichs
basis. The prepared vacuum has positive mass for every nonzero bounded
positive input, and weighted graph columns satisfy the same joint integral. -/
noncomputable section
open MeasureTheory Set Real UV.ChargedBridge UV.HeatLinkDeterminant UV.CollarEigenmode
open UV.ExpandedRadialOperator UV.ContinueCollarHSIdentity UV.ExpandedHilbertSchmidt
open scoped ENNReal
namespace UV.HeatLinkMarks.ChordGraph
variable {G : Shape} {b : NormalReciprocalBasis} {x : ℕ} (D : ChordGraph G b x)

theorem weight_meas (b : NormalReciprocalBasis) (m κ N : ℝ) : Measurable (bareWeight b m κ N) :=
  measurable_exp.comp ((measurable_const.mul measurable_log).add (radialVacuumLog_measurable b m κ))

theorem envelope_scales {A C : ℝ} (hC : 0≤C) {r : ℝ} (hr : r∈Ioc (0:ℝ) 1) :
    C*exp (logWeight A r) ≤ exp (logWeight (A+C) r) := by
  have h1 : 1≤1-log r := by linarith [log_nonpos hr.1.le hr.2]
  have h2 : (1:ℝ)≤1/r^2 := (one_le_div (sq_pos_of_pos hr.1)).mpr (pow_le_one₀ hr.1.le hr.2)
  have H : C≤logWeight C r := by
    unfold logWeight
    calc
      C ≤ C*(1/r^2) := le_mul_of_one_le_right hC h2
      _ = C/r^2 := by ring
      _ ≤ _ := le_mul_of_one_le_right (div_nonneg hC (sq_nonneg _)) (one_le_pow₀ h1)
  have eq : logWeight (A+C) r=logWeight C r+logWeight A r := by unfold logWeight; ring
  rw [eq,exp_add]
  exact mul_le_mul_of_nonneg_right ((le_of_lt (lt_add_one C)).trans ((add_one_le_exp C).trans (exp_le_exp.mpr H))) (exp_pos _).le

abbrev basis (J : AngularCharge) := complexRadialBasis (chargedBasis J).basis
abbrev heat (J : AngularCharge) := complexRadialHeat (angularScale_pos J) (chargedBasis J).basis
  (fun i => ((chargedBasis J).energy i)⁻¹) (chargedBasis J).eigen

/-- The time and radius integrations are simultaneous and the vacuum
weight is the full reciprocal-lattice determinant. -/
theorem joint_vacuum (J : AngularCharge) {m κ N : ℝ} (hm : 0<m) (hκ : 0<κ) (hN : 0≤N) :
    ∃ A : ℝ→RadialL2→L[ℂ]RadialL2,
      (∀ t,0<t → (∀ f, ∀ᵐ r ∂radialMeasure,A t f r=
        weightedCollarMultiplier (bareWeight b m κ N) t r * heat J t f r) ∧
        Summable (fun i => ‖A t (basis J i)‖^2)) ∧
      ∀ P : RadialL2→L[ℂ]RadialL2, P.IsPositive → P≠0 → ∀ T : ℝ, 0<T →
        0<(∫⁻ t in Ioc (0:ℝ) T,ENNReal.ofReal (1/(2*Real.pi*t))*preparedRadialTrace (basis J) (A t) P) ∧
        (∫⁻ t in Ioc (0:ℝ) T,ENNReal.ofReal (1/(2*Real.pi*t))*preparedRadialTrace (basis J) (A t) P)≠⊤ := by
  obtain ⟨a,_,ha,_,H⟩ := bareWeight_envelopes b hm hκ hN
  exact exists_actual_prepared_joint_collar (angularScale_pos J) ha (chargedBasis J).basis _
    (chargedBasis J).eigen (bareWeight b m κ N) (weight_meas b m κ N).aestronglyMeasurable
    (fun _ _ => exp_pos _) (fun r hr => (H r hr).2)

/-- A bounded square root S may precede the collar. The graph multiplier
contains the joint absolute mode sum, including all open and closed words. -/
theorem joint_graph (J : AngularCharge) {m κ : ℝ} (hm : 0<m) (hκ : 0<κ) :
    ∃ A : ℝ→RadialL2→L[ℂ]RadialL2,
      (∀ t,0<t → (∀ f, ∀ᵐ r ∂radialMeasure,A t f r =
        weightedCollarMultiplier (D.collarDensity m κ) t r * heat J t f r) ∧
        Summable (fun i => ‖A t (basis J i)‖^2)) ∧
      ∀ (S : RadialL2→L[ℂ]RadialL2) (T : ℝ),
      (∫⁻ t in Ioc (0:ℝ) T,ENNReal.ofReal (1/(2*Real.pi*t))*collarHSSq (basis J) ((A t).comp S))≠⊤ := by
  obtain ⟨N,C,hC,H⟩ := D.collar_majorant hm hκ
  obtain ⟨a,_,ha,_,H'⟩ := bareWeight_envelopes b hm hκ (Nat.cast_nonneg N)
  have upper r (hr : r∈Ioc (0:ℝ) 1) := (H r hr).trans
    ((mul_le_mul_of_nonneg_left (H' r hr).2 hC).trans (envelope_scales hC hr))
  obtain ⟨A,rep,joint⟩ := exists_actual_joint_retained_collar (angularScale_pos J) (add_pos_of_pos_of_nonneg ha hC)
    (chargedBasis J).basis _ (chargedBasis J).eigen (D.collarDensity m κ) (D.measurable_collar hm hκ)
    (fun _ _ => mul_nonneg (exp_pos _).le (tsum_nonneg fun _ => norm_nonneg _)) upper
  refine ⟨A,fun t ht => ⟨(rep t ht).1,(rep t ht).2.1⟩,?_⟩
  intro S T
  let K := ENNReal.ofReal (‖S‖^2)
  have Hs (t : ℝ) (ht : 0<t) : collarHSSq (basis J) ((A t).comp S) ≤ K*collarHSSq (basis J) (A t) := by
    have V := (rep t ht).2.1
    have W := right_comp_columns_bound (basis J) (A t) S V
    unfold collarHSSq
    simp only [ContinuousLinearMap.comp_apply]
    rw [←ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) W.1,
      ←ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) V,←ENNReal.ofReal_mul (sq_nonneg ‖S‖)]
    exact ENNReal.ofReal_le_ofReal W.2
  apply ne_top_of_le_ne_top (ENNReal.mul_ne_top (a:=K) ENNReal.ofReal_ne_top (joint T))
  rw [←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  exact (mul_le_mul_left' (Hs t ht.1) (ENNReal.ofReal (1/(2*Real.pi*t)))).trans_eq (mul_left_comm _ K _)

end UV.HeatLinkMarks.ChordGraph
