import UV.NeutralTipGroundHop

/-! Squared Hilbert–Schmidt norm of the physical one-hop kernel before
photon averaging. One factor uses the pointwise bound and the other the
unit row mass of the periodized heat kernel. -/
noncomputable section
namespace UV.NeutralTipPair
open UV.SectorPlane UV.NeutralTipCharge Real MeasureTheory Set
open scoped ENNReal
open private UV.NeutralTipCharge.heatMass_pos from UV.NeutralTipChargeTail

/-- The spatial squared Hilbert–Schmidt norm is O(r^(-3/2)) with a
constant independent of the field, charge and positive depth r ≤ 1. -/
theorem squared_hop_kernel_budget (b : CellBasis) {κ : ℝ} (hk : 0<κ) :
    ∃ C : ℝ, 0≤C ∧ ∀ r∈Ioc (0:ℝ) 1, ∀ (F : Spatial→Spatial→ℂ),
      Measurable (Function.uncurry F) → (∀ x z,‖F x z‖≤1) →
      (∫ q, ‖liftedPairKernel b (κ*r) F q.1 q.2‖^2 ∂pairMeasure b) ≤ C/(sqrt r)^3 := by
  obtain ⟨B,hB,bd⟩ := quartic_kernel_bound b hk
  refine ⟨B*boxVolume b,mul_nonneg hB (box_volume_pos b).le,?_⟩
  intro r hr F me cap
  let t := κ*r
  have ht : 0<t := mul_pos hk hr.1
  letI := heat_step_probability ht
  let k := fun q : Spatial×Spatial => liftedPairKernel b t F q.1 q.2
  let g := fun q : Spatial×Spatial => ∑' w : Periods b, heatDensity t ((w:Spatial)+(q.2-q.1))
  have nn (q : Spatial×Spatial) (w : Periods b) : 0≤heatDensity t ((w:Spatial)+(q.2-q.1)) :=
    div_nonneg (exp_pos _).le (UV.NeutralTipCharge.heatMass_pos ht).le
  have eqg (q : Spatial×Spatial) : liftedPairKernel b t (fun _ _ => 1) q.1 q.2 = (g q:ℂ) := by
    simp only [liftedPairKernel,g,mul_one,Complex.ofReal_tsum]
  have exactg (q) : ‖liftedPairKernel b t (fun _ _ => 1) q.1 q.2‖=g q := by
    rw [eqg,Complex.norm_real,Real.norm_of_nonneg (tsum_nonneg (nn q))]
  have hi : Integrable g (pairMeasure b) := by
    have hi := (lifted_pair_memLp b ht (fun _ _ => 1) measurable_const (by simp)).integrable (by norm_num : 1≤(2:ℝ≥0∞))
    exact hi.norm.congr (.of_forall exactg)
  have mass : (∫ q,g q ∂pairMeasure b)=boxVolume b := by
    rw [integral_prod g hi]
    have row (x : Spatial) : (∫ y,g (x,y) ∂cellMeasure b)=1 := by
      have h := lifted_pair_row ht b x (fun _ _ => 1) measurable_const (by simp)
      simp [Measure.real] at h
      simp_rw [show ∀ y,liftedPairKernel b t (fun _ _ => 1) x y=(g (x,y):ℂ) from fun y => eqg (x,y)] at h
      rw [integral_complex_ofReal] at h
      exact_mod_cast h
    simp_rw [row]
    simp [cellMeasure,boxVolume,Measure.real]
  have dom (q) : ‖k q‖≤g q := by
    let f := fun w : Periods b => (heatDensity t ((w:Spatial)+(q.2-q.1)):ℂ)*F q.1 ((w:Spatial)+(q.2-q.1))
    have le (w) : ‖f w‖≤heatDensity t ((w:Spatial)+(q.2-q.1)) := by
      simp only [f,norm_mul,Complex.norm_real,Real.norm_of_nonneg (nn q w)]
      exact mul_le_of_le_one_right (nn q w) (cap ..)
    obtain ⟨_,ss⟩ := periodized_heat_bound b ht
    have s := Summable.of_nonneg_of_le (fun w => norm_nonneg (f w)) le (ss (q.2-q.1)).1
    exact (norm_tsum_le_tsum_norm s).trans (s.tsum_le_tsum le (ss _).1)
  have hk2 := lifted_pair_memLp b ht F me cap
  have hpoint (q : Spatial×Spatial) : r^2*‖k q‖^2 ≤ B*sqrt r*g q := by
    rw [pow_two (‖k q‖),←mul_assoc]
    exact mul_le_mul (bd r hr q.1 q.2 F (cap q.1)) (dom q) (norm_nonneg _) (mul_nonneg hB (sqrt_nonneg _))
  have hint := integral_mono (((memLp_two_iff_integrable_sq_norm hk2.1).1 hk2).const_mul (r^2))
    (hi.const_mul (B*sqrt r)) hpoint
  rw [integral_const_mul,integral_const_mul,mass] at hint
  apply (le_div_iff₀ (pow_pos (sqrt_pos.mpr hr.1) 3)).mpr
  let I := ∫ q,‖k q‖^2 ∂pairMeasure b
  change I*(sqrt r)^3 ≤ B*boxVolume b
  apply le_of_mul_le_mul_left _ (sqrt_pos.mpr hr.1)
  calc
    sqrt r*(I*(sqrt r)^3) = ((sqrt r)^2)^2*I := by ring
    _ = r^2*I := by rw [sq_sqrt hr.1.le]
    _ ≤ B*sqrt r*boxVolume b := hint
    _ = _ := by ring

open UV.NeutralTipMaxwell
open private UV.NeutralTipMaxwell.feature_strong from UV.NeutralTipWilsonVacuum

/-- With no post-hop weight, the real constant-pair overlap after photon
averaging is strictly positive at every charge and positive depth. -/
theorem wilson_pair_overlap_pos {κ d V r : ℝ} {δ : Fin 3→ℝ}
    (hk : 0<κ) (hd : 0<d) (hδ : ∀ i,d≤δ i) (hV : 0<V) (hr : 0<r) (e : ℝ) :
    0 < ∫ z, exp (-(e^2*variance δ V r z)/2) ∂heatStepLaw (κ*r) := by
  letI := heat_step_probability (mul_pos hk hr)
  have mv : Measurable (fun z => variance δ V r z) := by
    have mf := (UV.NeutralTipMaxwell.feature_strong hd hδ hV).comp_measurable
      (measurable_const.prodMk (measurable_const.prodMk measurable_id) :
        Measurable (fun z : Spatial => ((⟨r,hr⟩,0,z):ChordSlot)))
    have sq (z : Spatial) : ‖chordFeature hd hδ hV (⟨r,hr⟩,0,z)‖^2 = variance δ V r z :=
      chord_feature_variance hd hδ hV _
    simp_rw [←sq]
    exact mf.norm.measurable.pow_const (2:ℕ)
  apply integral_exp_pos
  apply Integrable.of_bound (C:=1) (by fun_prop)
  refine ae_of_all _ fun z => ?_
  rw [Real.norm_of_nonneg (exp_pos _).le,exp_le_one_iff]
  have nn : 0≤variance δ V r z := div_nonneg (tsum_nonneg fun k => (transverse_le_scalar δ r z k).1) (by positivity)
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (mul_nonneg (sq_nonneg e) nn)) (by norm_num)

end UV.NeutralTipPair
