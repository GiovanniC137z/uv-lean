import UV.HeatLinkJointVacuum
import UV.HeatLinkGramContinuity

/-! Continuity in the actual real electric charge, including the matched
radial coefficient. Endpoint Wilson phases vary at fixed background. -/

noncomputable section
open MeasureTheory Filter Real Set UV.SectorPlane UV.HeatLinkDeterminant UV.HeatLinkGround
open scoped ENNReal ComplexInnerProductSpace ComplexConjugate
attribute [local instance] Measure.Subtype.measureSpace
namespace UV.HeatLinkMarks

theorem endpoint_charge_continuous (b : NormalReciprocalBasis) {σ : ℝ} (hσ : 0<σ)
    (A : OSFourSpace → OSFourSpace) (x y : OSFourSpace) (i j : Fin 4) :
    Continuous (fun e => endpointSpin b σ e A x y (i,j)) := by
  simp_rw [entry_sum b hσ]
  apply continuous_tsum (u := fun k : NormalReciprocalLattice b => liftSize σ ((k:OSFourSpace)+(y-x))) _
    (lift_sum b hσ (y-x)) (fun k e => lift_entry_le hσ e A x ((k:OSFourSpace)+(y-x)) i j)
  intro k
  unfold liftedEntry chordPhase; fun_prop

private theorem bounded_gram_continuous {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (K : ℝ → SlabKernel.Bounded X) (B : ℝ) (hb : ∀ e x y, ‖(K e).val x y‖ ≤ B)
    (hk : ∀ x y, Continuous (fun e => (K e).val x y)) (v w : Lp ℂ 2 μ) :
    Continuous (fun e => inner ℂ (SlabKernel.operator μ (K e) v) (SlabKernel.operator μ (K e) w)) := by
  let F := fun (v : Lp ℂ 2 μ) e x => ∫ y, (K e).val x y * v y ∂μ
  let V := fun (v : Lp ℂ 2 μ) => B*(∫ y, ‖v y‖ ∂μ)
  have hL (v : Lp ℂ 2 μ) := ((Lp.memLp v).integrable (by norm_num : (1:ℝ≥0∞)≤2)).norm
  have hf (v : Lp ℂ 2 μ) (e x) : Measurable (fun y => (K e).val x y*v y) :=
    ((K e).measurable.comp measurable_prodMk_left).mul (Lp.stronglyMeasurable v).measurable
  have hD (v : Lp ℂ 2 μ) (e x y) : ‖(K e).val x y*v y‖≤B*‖v y‖ := by
    rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hb e x y) (norm_nonneg _)
  have hFm (v : Lp ℂ 2 μ) (e) : Measurable (F v e) :=
    ((K e).measurable.mul ((Lp.stronglyMeasurable v).measurable.comp measurable_snd)).stronglyMeasurable.integral_prod_right'.measurable
  have hFc (v : Lp ℂ 2 μ) (x) : Continuous (fun e => F v e x) :=
    continuous_of_dominated (fun e => (hf v e x).aestronglyMeasurable)
      (fun e => ae_of_all _ (hD v e x)) ((hL v).const_mul B) (ae_of_all _ fun y => (hk x y).mul continuous_const)
  have hFb (v : Lp ℂ 2 μ) (e x) : ‖F v e x‖≤V v := by
    calc
      _ ≤ ∫ y, ‖(K e).val x y*v y‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ y, B*‖v y‖ ∂μ := integral_mono
        (((hL v).const_mul B).mono' (hf v e x).aestronglyMeasurable (ae_of_all _ (hD v e x))).norm
        ((hL v).const_mul B) (hD v e x)
      _ = V v := integral_const_mul ..
  have hE (e) : inner ℂ (SlabKernel.operator μ (K e) v) (SlabKernel.operator μ (K e) w) =
      ∫ x, F w e x * conj (F v e x) ∂μ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [SlabKernel.operator_coe μ (K e) v,SlabKernel.operator_coe μ (K e) w] with x hv hw
    rw [RCLike.inner_apply,hv,hw]
  simp_rw [hE]
  apply continuous_of_dominated (bound := fun _ => V w*V v)
    (fun e => ((hFm w e).mul (Complex.continuous_conj.measurable.comp (hFm v e))).aestronglyMeasurable) _
    (integrable_const _) (ae_of_all _ fun x => (hFc w x).mul (Complex.continuous_conj.comp (hFc v x)))
  intro e; exact ae_of_all _ fun x => by
    change ‖F w e x*conj (F v e x)‖≤_
    rw [norm_mul,RCLike.norm_conj]
    exact mul_le_mul (hFb w e x) (hFb v e x) (norm_nonneg _) ((norm_nonneg _).trans (hFb w e x))

private theorem bounded_vacuum_continuous {X I : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsFiniteMeasure μ] [Countable I] [DecidableEq I] (d : HilbertBasis I ℂ (Lp ℂ 2 μ))
    (K : ℝ → SlabKernel.Bounded X) (B : ℝ) (hb : ∀ e x y, ‖(K e).val x y‖≤B)
    (hc : ∀ x y, Continuous (fun e => (K e).val x y)) :
    Continuous (fun e => chiralVacuum (fun i => SlabKernel.operator μ (K e) (d i))) := by
  let U := fun e => SlabKernel.operator μ (K e)
  have hgram (i j : I) : Continuous (fun e => inner ℂ (U e (d i)) (U e (d j))) :=
    bounded_gram_continuous μ K B hb hc (d i) (d j)
  refine chiral_vacuum_continuous (fun e i => U e (d i)) hgram ?_ (fun e => SlabKernel.operator_square_columns μ (K e) d) ?_
  · intro i
    have hN : Continuous (fun e => (inner ℂ (U e (d i)) (U e (d i))).re) := Complex.continuous_re.comp (hgram i i)
    exact hN.congr (fun e => (norm_sq_eq_re_inner (𝕜 := ℂ) (U e (d i))).symm)
  · have hr (e) : (∑' i, ‖U e (d i)‖^2) = ∫ p : X × X, ‖(K e).val p.1 p.2‖^2 ∂μ.prod μ := by
      have h := congrArg ENNReal.toReal (columns_cost μ (K e) d)
      rw [ENNReal.toReal_ofReal (tsum_nonneg (fun _ => sq_nonneg _))] at h
      rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => sq_nonneg _) ((K e).measurable.norm.pow_const 2).aestronglyMeasurable]
      simpa only [ENNReal.ofReal_pow (norm_nonneg _),ofReal_norm_eq_enorm] using h
    simp_rw [hr]
    apply continuous_of_dominated (bound := fun _ => B^2)
      (fun e => ((K e).measurable.norm.pow_const 2).aestronglyMeasurable) _ (integrable_const _)
      (ae_of_all _ fun p => (hc p.1 p.2).norm.pow 2)
    intro e; exact ae_of_all _ fun p => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hb e p.1 p.2) 2

private theorem kernel_bound_eq (b : NormalReciprocalBasis) {σ : ℝ} (hσ : 0<σ)
    (e m : ℝ) {A : OSFourSpace → OSFourSpace} (hA : Continuous A) :
    (chiralKernel false b hσ e m hA).bound = ‖(m:ℂ)⁻¹‖ * (endpoint_entry_bound b hσ).choose := rfl

private theorem kernel_charge_continuous (b : NormalReciprocalBasis) {σ : ℝ} (hσ : 0<σ)
    (m : ℝ) {A : OSFourSpace → OSFourSpace} (hA : Continuous A) (x y : ChiralPoint) :
    Continuous (fun e => (chiralKernel false b hσ e m hA).val x y) := by
  change Continuous (fun e => (m:ℂ)⁻¹ * endpointSpin b σ e A x.1 y.1 (spinSlot false x.2,spinSlot true y.2))
  exact (continuous_const (y := (m:ℂ)⁻¹)).mul (endpoint_charge_continuous b hσ A x.1 y.1 (spinSlot false x.2) (spinSlot true y.2))

theorem fixed_vacuum_continuous (b : NormalReciprocalBasis) {σ : ℝ} (hσ : 0<σ)
    (m : ℝ) {A : OSFourSpace → OSFourSpace} (hA : Continuous A)
    {I : Type} [DecidableEq I] (d : HilbertBasis I ℂ (ChiralSpace b)) :
    Continuous (fun e => chiralVacuum (fun i => hopping false b hσ e m hA (d i))) := by
  letI : Countable I := chiral_index_countable d
  unfold hopping
  exact bounded_vacuum_continuous (chiralVolume b) d (fun e => chiralKernel false b hσ e m hA) _
    (fun e x y => ((chiralKernel false b hσ e m hA).bounded x y).trans_eq (kernel_bound_eq b hσ e m hA))
    (kernel_charge_continuous b hσ m hA)

end UV.HeatLinkMarks
