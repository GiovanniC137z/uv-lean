import UV.SelectionFinishSpatial

/-! From split Hamiltonian matrix elements to the normalized one-hop
coefficients. This step performs the physical insertion-time integral and
restores its mass. -/
noncomputable section
namespace UV.SeamAngular
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.ChargedBridge UV.OpticalPairVolume
open UV.OpticalCurrentCone UV.SeamResummed UV.NeutralTipPair UV.NeutralTipCharge UV.NeutralTipMaxwell UV.SectorPlane
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology ComplexInnerProductSpace
open private UV.SeamResummed.physical_cost_data from UV.NeutralTipContinuousCharge
variable {V : ℝ→ℝ} (mV : Measurable V) (pV : ∀ r,0≤V r)

/-- One-hop readout with the incoming vacuum heat divided out. -/
def selectionHopAmplitude (b : CellBasis) (κ m T e : ℝ) (x : RadialL2) : ℂ :=
  ∫ s in (0:ℝ)..T,(slabWeight m T s:ℂ)*
    (∫ z : Spatial,limUnder atTop (selectionSlice mV pV b κ T s e x z))

set_option maxHeartbeats 350000 in
theorem selection_hop_amplitude (cV : ContinuousOn V (Ioc 0 1))
    {T κ m : ℝ} (hT : 0<T) (hk : 0<κ) (hm : 0<m) (b : CellBasis) (e : ℝ)
    (x : RadialL2) (f : ℝ→ℝ) (mf : Measurable f) {C : ℝ} (bf : ∀ r,f r∈Icc 0 C)
    (hx : ∀ᵐ r ∂radialMeasure,x r=((r^2*neutralProfile r*f r:ℝ):ℂ)) :
    let μ := neutralContinuousHopLaw m κ hT
    let ν := μ.withDensity fun p => ENNReal.ofReal (markedPairDensity (selectionSlabWeight V f) p)
    selectionHopAmplitude mV pV b κ m T e x =
      (↑(slabMass m T * ∫ p,exp (-(e^2*cellTimedCost b p)) ∂ν):ℂ) := by
  intro μ ν
  letI := neutral_continuous_radial_probability hT
  letI := heat_step_probability hk
  letI := slab_time_probability hm hT
  letI : IsProbabilityMeasure μ := neutral_continuous_hop_probability hT hk hm
  let K := Kernel.const ℝ ((neutralContinuousRadialLaw hT).prod (heatStepLaw κ))
  let d := @markedPairDensity T (selectionSlabWeight V f)
  let F := fun p : ℝ×NeutralHopSample T => d p * exp (-(e^2*cellTimedCost b p))
  obtain ⟨mw,bw⟩ := selection_slab_data (T:=T) V f mV pV mf bf
  have md : Measurable d := mw.comp (f:=fun p : ℝ×NeutralHopSample T => (p.1,p.2.1)) (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  obtain ⟨mc,nn⟩ := UV.SeamResummed.physical_cost_data hT b
  have hi : Integrable F (slabTimeLaw m T ⊗ₘ K) := by
    apply Integrable.of_bound (C:=C) (md.mul (mc.const_mul (e^2)).neg.exp).aestronglyMeasurable
    apply ae_of_all
    intro y
    have bd : d y ∈ Icc 0 C := bw y.1 y.2.1
    rw [norm_mul,Real.norm_of_nonneg bd.1,Real.norm_of_nonneg (exp_pos _).le]
    exact (mul_le_of_le_one_right bd.1
      (exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (sq_nonneg _) (nn _))))).trans bd.2
  have density : (∫ p,exp (-(e^2*cellTimedCost b p)) ∂ν)=∫ p,F p ∂μ := by
    rw [show ν=μ.withDensity (fun p => ENNReal.ofReal (d p)) from rfl,
      integral_withDensity_eq_integral_toReal_smul md.ennreal_ofReal (.of_forall fun _ => ENNReal.ofReal_lt_top)]
    apply integral_congr_ae
    apply ae_of_all
    intro p
    have bd : 0≤d p := (bw p.1 p.2.1).1
    simp only [ENNReal.toReal_ofReal bd,smul_eq_mul,F]
  have time : (∫ s in (0:ℝ)..T, slabWeight m T s * ∫ p,F (s,p) ∂(K s)) =
      slabMass m T*(∫ p,F p ∂μ) := by
    rw [slab_time_integral hm hT]
    exact congrArg (slabMass m T * ·) (Measure.integral_compProd hi).symm
  rw [density,←time,selectionHopAmplitude,intervalIntegral.integral_of_le hT.le,
    integral_Ioc_eq_integral_Ioo,intervalIntegral.integral_of_le hT.le,
    integral_Ioc_eq_integral_Ioo,←integral_complex_ofReal]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro s hs
  dsimp only
  rw [(selection_hop_at_mark mV pV cV hT hs hk b e x f mf bf hx).2,←Complex.ofReal_mul]
  rfl


/-- Physical coefficients for the angularly singular preparation. The
incoming normalized radial column and the terminal column are related
by precisely the bounded physical ground-state ratio. -/
theorem singular_pair_amplitude {T κ m : ℝ} (hT : 0<T) (hk : 0<κ) (hm : 0<m)
    {q : ℤ} (hq : q≠0) (b : CellBasis) {E : ℝ} {u g : ℝ→ℝ}
    (hU : NormalizedDirichletMode (3*seamPairScale q) E u g)
    (f : ℝ→ℝ) (mf : Measurable f) {C : ℝ} (cap : ∀ r,f r∈Icc 0 C)
    (fr : ∀ r ∈ Ioo 0 1,(r^2*neutralProfile r)*f r=u r) :
    ∃ x : RadialL2,(∀ᵐ r ∂radialMeasure,x r=(u r:ℂ)) ∧ ∀ e : ℝ,
      selectionHopAmplitude (singular_pair_data q).1 (singular_pair_data q).2.1 b κ m T e x =
        (↑(slabMass m T * ∫ p,exp (-(e^2*cellTimedCost b p)) ∂singularPairLaw hT m κ q f):ℂ) := by
  have hj := seam_pair_scale_pos hq
  obtain ⟨F,_,hx⟩ := selection_charge_green (by positivity) hU
  refine ⟨complexNeutralGreen (radialComplexLift F),hx,fun e => ?_⟩
  apply selection_hop_amplitude _ _ (singular_pair_data q).2.2 hT hk hm b e _ f mf cap
  have inside : ∀ᵐ r ∂radialMeasure,r∈Ioo (0:ℝ) 1 :=
    radial_measure_eq_open ▸ ae_restrict_mem measurableSet_Ioo
  filter_upwards [hx,inside] with r he hr
  rw [fr r hr]
  exact he

private theorem constant_pair_weight {T s : ℝ} (q : ℤ) (p : RadialHistory T) (hs : s≤T) :
    selectionSlabWeight (fun _ => 2*(q:ℝ)^2) (fun _ => 1) s p=seamConstantPairWeight q T s := by
  rw [selectionSlabWeight,←intervalIntegral.integral_of_le hs,intervalIntegral.integral_const,
    smul_eq_mul,mul_one,seamConstantPairWeight]
  congr 1
  ring

/-- For M₂ the same matrix amplitude reduces to the constant post-hop
angular factor and the original neutral radial mode. -/
theorem constant_pair_amplitude {T κ m : ℝ} (hT : 0<T) (hk : 0<κ) (hm : 0<m)
    (q : ℤ) (b : CellBasis) (e : ℝ) :
    selectionHopAmplitude (V:=fun _ => 2*(q:ℝ)^2) measurable_const (fun _ => by positivity)
      b κ m T e neutralPreparedMode =
      (↑(slabMass m T * ∫ p,exp (-(e^2*cellTimedCost b p)) ∂constantPairLaw hT m κ q):ℂ) := by
  have h := selection_hop_amplitude (V:=fun _ => 2*(q:ℝ)^2) measurable_const (fun _ => by positivity)
    continuousOn_const hT hk hm b e neutralPreparedMode (fun _ => 1) measurable_const
    (C:=1) (fun _ => ⟨zero_le_one,le_rfl⟩) (by simpa only [mul_one] using neutral_prepared_mode_coe)
  let μ := neutralContinuousHopLaw m κ hT
  letI := neutral_continuous_radial_probability hT
  letI := heat_step_probability hk
  letI := slab_time_probability hm hT
  have hf : μ.map Prod.fst = slabTimeLaw m T := by
    unfold μ neutralContinuousHopLaw
    exact Measure.fst_compProd _ _
  have ht := ae_slab_time hm hT
  rw [←hf] at ht
  have ht' := (ae_map_iff measurable_fst.aemeasurable measurableSet_Ioc).mp ht
  have same : μ.withDensity (fun p => ENNReal.ofReal (markedPairDensity
      (selectionSlabWeight (fun _ => 2*(q:ℝ)^2) (fun _ => 1)) p)) = constantPairLaw hT m κ q := by
    apply withDensity_congr_ae
    exact ht'.mono fun p hp => congrArg ENNReal.ofReal (constant_pair_weight q p.2.1 hp.2)
  dsimp only at h
  rw [←same]
  exact h

end UV.SeamAngular
