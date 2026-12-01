import UV.RelativeChordTorus
import UV.HeatLinkPeriodicGauge

/-! Torus trace pairing for the relative Wilson chord and the ordinary
massive Dirac kernel. The weak singularity is integrated at the same
width as the chord. -/
noncomputable section
namespace UV.RelativeSoft
open Real MeasureTheory Set Metric UV.HeatLinkMarks
open scoped ENNReal Matrix.Norms.L2Operator
open private envelope_mass endpoint_envelope from UV.RelativeChordEndpoint
open private phase_slice_meas from UV.RelativeChordGreen
local instance : MeasurableSpace DiracMatrix := borel _
local instance : BorelSpace DiracMatrix := ⟨rfl⟩

private theorem lift_pointwise {σ : ℝ} (hs : 0<σ) (h1 : σ≤1) (z : OSFourSpace) :
    liftSize σ z ≤ (exp 4/(4*π)^2)/σ^5 * exp (-‖z‖) := by
  let u := ‖z‖/σ
  have hu : 0≤u := by dsimp [u]; positivity
  have hzu : ‖z‖≤u := (le_div_iff₀ hs).mpr (mul_le_of_le_one_right (norm_nonneg _) h1)
  have scalar : u*exp (-u^2/4) ≤ exp 4*exp (-‖z‖) := by
    have hu' : u ≤ exp u := by linarith only [add_one_le_exp u]
    apply (mul_le_mul_of_nonneg_right hu' (exp_pos _).le).trans
    rw [←exp_add,←exp_add,exp_le_exp]; nlinarith [sq_nonneg (u-4)]
  rw [liftSize,density_eq,show -‖z‖^2/(4*σ^2) = -u^2/4 by dsimp [u]; ring]
  have fac : ‖z‖*(exp (-u^2/4)/(4*π*σ^2)^2)/σ^2 =
      (((4*π)^2*σ^5)⁻¹)*(u*exp (-u^2/4)) := by dsimp [u]; ring
  rw [fac]
  apply (mul_le_mul_of_nonneg_left scalar (by positivity)).trans_eq
  ring

/-- Uniform sharp height of the full periodized derivative envelope. -/
theorem relative_chord_lift_sup (b : NormalReciprocalBasis) :
    ∃ A : ℝ, 0≤A ∧ ∀ σ ∈ Ioc (0:ℝ) 1, ∀ z : OSFourSpace,
      liftEnvelope b σ z ≤ ENNReal.ofReal (A/σ^5) := by
  obtain ⟨B,hB,H⟩ := normal_lattice_exponential_shifts b zero_lt_one
  let c := exp 4/(4*π)^2
  have hc : 0≤c := by dsimp [c]; positivity
  refine ⟨c*B,mul_nonneg hc hB,?_⟩
  intro σ hs z
  let f := fun k : OSFourSpace => exp (-1*‖k+z‖)
  have mf : Measurable f := by dsimp [f]; fun_prop
  have h := (integrable_map_measure mf.aestronglyMeasurable measurable_subtype_coe.aemeasurable).mp (H z).1
  have sm : Summable (fun k : NormalReciprocalLattice b => f k) := (integrable_count_iff.mp h).congr (fun k => Real.norm_of_nonneg (exp_pos _).le)
  have hb : (∑' k : NormalReciprocalLattice b, f k) ≤ B := by
    have hh := (H z).2
    change (∫ k, f k ∂(normalLatticeMeasure b)) ≤ B at hh
    rw [normalLatticeMeasure,integral_map measurable_subtype_coe.aemeasurable mf.aestronglyMeasurable] at hh
    change (∫ k, (f ∘ Subtype.val) k ∂(Measure.count : Measure (NormalReciprocalLattice b))) ≤ B at hh
    rw [integral_countable' h] at hh
    simpa only [measureReal_def,Measure.count_singleton,ENNReal.toReal_one,one_smul] using hh
  let a := c/σ^5
  have ha : 0≤a := div_nonneg hc (pow_nonneg hs.1.le _)
  have upper (w : NormalReciprocalLattice b) :
      liftSize σ ((w:OSFourSpace)+z) ≤ a*f w := by simpa [a,c,f] using lift_pointwise hs.1 hs.2 ((w:OSFourSpace)+z)
  apply (ENNReal.tsum_le_tsum (fun w => ENNReal.ofReal_le_ofReal (upper w))).trans
  rw [←ENNReal.ofReal_tsum_of_nonneg (fun _ => mul_nonneg ha (exp_pos _).le) (sm.mul_left a),tsum_mul_left]
  exact ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left hb ha).trans_eq (by dsimp [a]; ring))

private def cutInverse (σ : ℝ) (z : OSFourSpace) : ℝ :=
  if ‖z‖≤σ then (‖z‖^3)⁻¹ else 0

private theorem cut_mass {σ : ℝ} (hs : 0<σ) :
    (∫⁻ z,ENNReal.ofReal (cutInverse σ z)) =
      ENNReal.ofReal ((4*volume.real (ball (0:OSFourSpace) 1))*σ) := by
  let f := fun r : ℝ => if r≤σ then (r^3)⁻¹ else 0
  have cut (r : ℝ) (hr : 0<r) :
      r^(Module.finrank ℝ OSFourSpace-1) • f r = (Ioc (0:ℝ) σ).indicator (fun _ => (1:ℝ)) r := by
    dsimp only [f]; rw [finrank_euclideanSpace_fin]; norm_num
    split <;> simp_all [Set.indicator,hr.ne']
  have hI : IntegrableOn ((Ioc (0:ℝ) σ).indicator (fun _ => (1:ℝ))) (Ioi 0) :=
    ((integrableOn_const (μ := volume) (s := Ioc (0:ℝ) σ) (C := (1:ℝ)) (hs := measure_Ioc_lt_top.ne)).integrable_indicator measurableSet_Ioc).integrableOn
  have hi : Integrable (cutInverse σ) := (integrable_fun_norm_addHaar volume (f := f)).mpr
    (hI.congr_fun (fun r hr => (cut r hr).symm) measurableSet_Ioi)
  rw [←ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun z => by unfold cutInverse; split <;> positivity)]
  apply congrArg ENNReal.ofReal
  change (∫ z : OSFourSpace, f ‖z‖) = _
  rw [integral_fun_norm_addHaar volume f,setIntegral_congr_fun measurableSet_Ioi (fun r hr => cut r hr),
    setIntegral_indicator measurableSet_Ioc,inter_eq_right.mpr Ioc_subset_Ioi_self, setIntegral_const]
  simp [Real.volume_real_Ioc_of_le hs.le,smul_eq_mul,nsmul_eq_mul,mul_assoc]

private def cutImages (b : NormalReciprocalBasis) (σ : ℝ) (z : OSFourSpace) :=
  ∑' w : NormalReciprocalLattice b, ENNReal.ofReal (cutInverse σ ((w:OSFourSpace)+z))

private theorem cut_meas (b : NormalReciprocalBasis) (σ : ℝ) : Measurable (cutImages b σ) := by
  unfold cutImages
  apply Measurable.ennreal_tsum; intro w
  unfold cutInverse
  exact ENNReal.measurable_ofReal.comp ((Measurable.ite (measurableSet_le
    (measurable_const.add measurable_id).norm measurable_const) (by fun_prop) measurable_const))

private theorem cut_cell (b : NormalReciprocalBasis) {σ : ℝ} (hs : 0<σ) (y : OSFourSpace) :
    (∫⁻ z in ZSpan.fundamentalDomain b, cutImages b σ (z-y)) =
      ENNReal.ofReal ((4*volume.real (ball (0:OSFourSpace) 1))*σ) := by
  let L := NormalReciprocalLattice b
  letI : MeasurableVAdd L OSFourSpace := inferInstanceAs (MeasurableVAdd (NormalReciprocalLattice b).toAddSubgroup OSFourSpace)
  letI : VAddInvariantMeasure L OSFourSpace volume := inferInstanceAs (VAddInvariantMeasure (NormalReciprocalLattice b).toAddSubgroup OSFourSpace volume)
  have mf : Measurable (fun z => ENNReal.ofReal (cutInverse σ z)) := by
    unfold cutInverse; apply ENNReal.measurable_ofReal.comp
    exact Measurable.ite (measurableSet_le measurable_id.norm measurable_const) (by fun_prop) measurable_const
  unfold cutImages
  simp_rw [←add_sub_assoc]
  rw [lintegral_tsum (f := fun (w:L) z => ENNReal.ofReal (cutInverse σ (((w:OSFourSpace)+z)-y)))
    (fun w => (mf.comp ((measurable_const.add measurable_id).sub_const y)).aemeasurable)]
  refine ((ZSpan.isAddFundamentalDomain b volume).lintegral_eq_tsum'' (fun z => ENNReal.ofReal (cutInverse σ (z-y)))).symm.trans ?_
  exact (lintegral_add_right_eq_self _ (-y)).trans (cut_mass hs)

private theorem green_split (b : NormalReciprocalBasis) {m : ℝ} (hm : 0<m) :
    ∃ T : ℝ, 0≤T ∧ ∀ σ∈Ioc (0:ℝ) 1, ∀ x : OSFourSpace, x ∉ NormalReciprocalLattice b →
        ‖diracTorusKernel b m x‖ₑ ≤ ENNReal.ofReal (T/σ^3)+ENNReal.ofReal T*cutImages b σ x := by
  obtain ⟨B,hB,H⟩ := relative_chord_torus_green_bound b hm
  let c := ((4*π)^2)⁻¹
  let Q := c*(4*m+16)
  have hc : 0≤c := by dsimp [c]; positivity
  have hQ : 0≤Q := by dsimp [Q]; positivity
  let T := B+Q
  refine ⟨T,add_nonneg hB hQ,?_⟩
  intro σ hs x hx
  let d := infDist x (NormalReciprocalLattice b : Set OSFourSpace)
  obtain ⟨hd,h⟩ := H x hx
  have hσ := hs.1
  have hσ1 := hs.2
  have hp : 0<d := hd
  have s3 : σ^3 ≤ 1 := pow_le_one₀ hσ.le hσ1
  have Bσ : B ≤ T/σ^3 := (le_div_iff₀ (pow_pos hσ _)).mpr
    ((mul_le_of_le_one_right hB s3).trans (le_add_of_nonneg_right hQ))
  have major (a : ℝ) (ha : 0<a) (h2 : a^3≤d^2) (h3 : a^3≤d^3) :
      ‖diracTorusKernel b m x‖ ≤ B+Q/a^3 := by
    apply h.trans
    simp only [Q,add_div,mul_add,←mul_div_assoc]
    gcongr
  rw [←ofReal_norm]
  by_cases near : d≤σ
  · have d1 := near.trans hσ1
    have hsmall := major d hp (by rw [pow_succ]; exact mul_le_of_le_one_right (sq_nonneg _) d1) le_rfl
    let L := NormalReciprocalLattice b
    have cl : IsClosed (L:Set OSFourSpace) := by
      change IsClosed (L.toAddSubgroup : Set OSFourSpace); exact AddSubgroup.isClosed_of_discrete
    obtain ⟨w,hw,he⟩ := cl.exists_infDist_eq_dist ⟨0,L.zero_mem⟩ x
    let v : L := ⟨-w,L.neg_mem hw⟩
    have de : ‖(v:OSFourSpace)+x‖=d := by
      change ‖-w+x‖ = infDist x _
      rw [he,dist_eq_norm]; congr 1; abel
    have single : ENNReal.ofReal ((d^3)⁻¹) ≤ cutImages b σ x := by
      have hterm := ENNReal.le_tsum v (f := fun j : L => ENNReal.ofReal (cutInverse σ ((j:OSFourSpace)+x)))
      simpa only [cutImages,cutInverse,de,if_pos near] using hterm
    apply (ENNReal.ofReal_le_ofReal hsmall).trans
    rw [ENNReal.ofReal_add hB (div_nonneg hQ (pow_nonneg hp.le _)),div_eq_mul_inv,ENNReal.ofReal_mul hQ]
    exact add_le_add (ENNReal.ofReal_le_ofReal Bσ)
      (mul_le_mul' (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_left hB)) single)
  · have hdσ := le_of_not_ge near
    have Hs := major σ hσ (by
      calc σ^3 ≤ σ^2 := by rw [pow_succ]; exact mul_le_of_le_one_right (sq_nonneg _) hσ1
           _ ≤ _ := pow_le_pow_left₀ hσ.le hdσ 2) (pow_le_pow_left₀ hσ.le hdσ 3)
    apply (ENNReal.ofReal_le_ofReal (Hs.trans (show B+Q/σ^3 ≤ T/σ^3 by
      dsimp only [T]; rw [add_div]; gcongr
      exact (le_div_iff₀ (pow_pos hσ _)).mpr (mul_le_of_le_one_right hB s3)))).trans
    exact le_add_right le_rfl

/-- The two factors may have independent translations. This permits averaging
the returning propagator against a positive Fourier summation kernel. -/
theorem relative_chord_shifted_pairing (b : NormalReciprocalBasis) {m : ℝ} (hm : 0<m) :
    ∃ C : ℝ, 0≤C ∧ ∀ σ∈Ioc (0:ℝ) 1, ∀ y v : OSFourSpace,
      (∫⁻ z in ZSpan.fundamentalDomain b, ‖diracTorusKernel b m (z-y)‖ₑ*liftEnvelope b σ (z-v)) ≤
        ENNReal.ofReal (C/σ^4) := by
  obtain ⟨T,hT,H⟩ := green_split b hm
  obtain ⟨A,hA,sup⟩ := relative_chord_lift_sup b
  let J := 4*volume.real (ball (0:OSFourSpace) 1)
  have hJ : 0≤J := by dsimp [J]; positivity
  have hΓ : 0 < Gamma (5/2) := Gamma_pos_of_pos (by norm_num)
  refine ⟨T*(2*Gamma (5/2))+T*A*J,by positivity,?_⟩
  intro σ hs y v
  have hσ := hs.1
  let L := NormalReciprocalLattice b
  let S := ZSpan.fundamentalDomain b
  have hnull : volume (L:Set OSFourSpace)=0 := Set.Countable.measure_zero (Set.countable_coe_iff.mp (inferInstance : Countable L)) _
  have off : ∀ᵐ z ∂volume, z ∉ (L:Set OSFourSpace) := ae_iff.mpr (by simpa using hnull)
  have shifted := (measurePreserving_add_right volume (-y)).quasiMeasurePreserving.ae off
  have hpt : ∀ᵐ z ∂volume.restrict S, _ := (ae_restrict_of_ae (s := S) shifted).mono (fun z hz =>
    (mul_le_mul_right' (H σ hs (z-y) hz) (liftEnvelope b σ (z-v))).trans (show _ ≤
      ENNReal.ofReal (T/σ^3)*liftEnvelope b σ (z-v) +
        (ENNReal.ofReal T*ENNReal.ofReal (A/σ^5))*cutImages b σ (z-y) by
      rw [add_mul]; apply add_le_add_left; rw [mul_right_comm (ENNReal.ofReal T)]; gcongr; exact sup σ hs (z-v)))
  apply (lintegral_mono_ae hpt).trans
  have mcut : Measurable (fun z : OSFourSpace => (ENNReal.ofReal T*ENNReal.ofReal (A/σ^5))*cutImages b σ (z-y)) :=
    measurable_const.mul ((cut_meas b σ).comp (measurable_id.sub_const y))
  rw [lintegral_add_right (f := fun z => ENNReal.ofReal (T/σ^3)*liftEnvelope b σ (z-v))
    mcut,lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top),cut_cell b hσ y]
  have mass := envelope_mass b hσ v
  rw [mass,←ENNReal.ofReal_mul (by positivity),←ENNReal.ofReal_mul hT,←ENNReal.ofReal_mul (by positivity),
    ←ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal; apply le_of_eq; dsimp only [J]; field_simp

/-- Absolute period-cell pairing of the full Wilson envelope and the
actual massive free spin kernel, uniformly as the width tends to zero. -/
theorem relative_chord_torus_pairing (b : NormalReciprocalBasis) {m : ℝ} (hm : 0<m) :
    ∃ C : ℝ, 0≤C ∧ ∀ σ∈Ioc (0:ℝ) 1, ∀ y : OSFourSpace,
      (∫⁻ z in ZSpan.fundamentalDomain b, ‖diracTorusKernel b m (z-y)‖ₑ*liftEnvelope b σ (z-y)) ≤
        ENNReal.ofReal (C/σ^4) := by
  obtain ⟨C,hC,H⟩ := relative_chord_shifted_pairing b hm
  exact ⟨C,hC,fun σ hs y => H σ hs y y⟩

private theorem lift_even (b : NormalReciprocalBasis) (σ : ℝ) (z : OSFourSpace) :
    liftEnvelope b σ (-z) = liftEnvelope b σ z := by
  apply Eq.trans _ ((Equiv.neg (NormalReciprocalLattice b)).tsum_eq (fun w : NormalReciprocalLattice b =>
    ENNReal.ofReal (liftSize σ ((w:OSFourSpace)+z))))
  apply tsum_congr; intro w
  change ENNReal.ofReal (liftSize σ ((w:OSFourSpace)+ -z)) = ENNReal.ofReal (liftSize σ (-(w:OSFourSpace)+z))
  rw [show -(w:OSFourSpace)+z = -((w:OSFourSpace)+ -z) by abel]
  simp only [liftSize,density_eq,norm_neg]

def relativeTraceContraction (b : NormalReciprocalBasis) (m σ e : ℝ)
    (A : OSFourSpace → OSFourSpace) (x y : OSFourSpace) : ℂ :=
  ∑ i : Fin 4, ∑ j : Fin 4, relativeChordEndpoint b σ e A x y (i,j) * diracTorusKernel b m (x-y) j i

/-- Absolute integral of the actual sixteen-entry spin contraction.
The estimate is uniform in the real charge and in the Wilson field. -/
theorem relative_chord_spin_pairing (b : NormalReciprocalBasis) {m : ℝ} (hm : 0<m) :
    ∃ C : ℝ, 0≤C ∧ ∀ σ∈Ioc (0:ℝ) 1, ∀ e (A : OSFourSpace → OSFourSpace),
      let S := ZSpan.fundamentalDomain b
      (∫⁻ y in S, ∫⁻ x in S, ‖relativeTraceContraction b m σ e A x y‖ₑ) ≤
        volume S * ENNReal.ofReal (C/σ^4) := by
  obtain ⟨K,hK,H⟩ := relative_chord_torus_pairing b hm
  refine ⟨32*K,by positivity,?_⟩
  intro σ hs e A S
  have each (x y : OSFourSpace) : ‖relativeTraceContraction b m σ e A x y‖ₑ ≤
      32*(‖diracTorusKernel b m (x-y)‖ₑ*liftEnvelope b σ (x-y)) := by
    have hY := endpoint_envelope b hs.1 e A x y
    rw [show y-x = -(x-y) by abel,lift_even] at hY
    let Y := relativeChordEndpoint b σ e A x y
    let G := diracTorusKernel b m (x-y)
    have pt (i j : Fin 4) : ‖Y (i,j)*G j i‖ₑ ≤ (2*liftEnvelope b σ (x-y))*‖G‖ₑ := by
      rw [enorm_mul]
      apply mul_le_mul'
      · apply le_trans _ hY
        rw [←ofReal_norm_eq_enorm,←ofReal_norm_eq_enorm]; exact ENNReal.ofReal_le_ofReal (PiLp.norm_apply_le Y (i,j))
      · rw [←ofReal_norm_eq_enorm,←ofReal_norm_eq_enorm]; exact ENNReal.ofReal_le_ofReal (wilson_matrix_entry_le_opnorm G j i)
    apply (enorm_sum_le _ _).trans
    apply (Finset.sum_le_sum (fun i _ => (enorm_sum_le _ _).trans (Finset.sum_le_sum (fun j _ => pt i j)))).trans_eq
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
    dsimp only [G]; ring
  have iy (y : OSFourSpace) : (∫⁻ x in S, ‖relativeTraceContraction b m σ e A x y‖ₑ) ≤ 32*ENNReal.ofReal (K/σ^4) :=
    (lintegral_mono (fun x => each x y)).trans
    ((lintegral_const_mul' 32 _ (by norm_num)).le.trans (mul_le_mul_left' (H σ hs y) 32))
  apply (lintegral_mono fun y => iy y).trans_eq
  rw [lintegral_const,Measure.restrict_apply_univ,mul_comm (volume S)]
  congr 1
  rw [show (32:ℝ≥0∞)=ENNReal.ofReal (32:ℝ) by norm_num,←ENNReal.ofReal_mul (by norm_num)]
  congr 1; ring

private theorem torus_green_measurable (b : NormalReciprocalBasis) (m : ℝ) :
    Measurable (diracTorusKernel b m) := by
  let L := NormalReciprocalLattice b
  have mg : Measurable (diracGreenLift m) := by
    simpa [diracGreenLift,phase] using
      ((phase_slice_meas m 0).stronglyMeasurable.integral_prod_left' (μ := volume.restrict (Ioi 0))).measurable
  have mF : Measurable (fun p : OSFourSpace × L => diracGreenLift m ((p.2:OSFourSpace)+p.1)) :=
    mg.comp ((measurable_subtype_coe.comp measurable_snd).add measurable_fst)
  have eqn z : diracTorusKernel b m z = ∫ w : L, diracGreenLift m ((w:OSFourSpace)+z) ∂Measure.count := by
    by_cases h : Integrable (fun w : L => diracGreenLift m ((w:OSFourSpace)+z)) Measure.count
    · simpa only [diracTorusKernel,measureReal_def,Measure.count_singleton,ENNReal.toReal_one,one_smul] using (integral_countable' h).symm
    · have ns : ¬Summable (fun w : L => diracGreenLift m ((w:OSFourSpace)+z)) :=
        fun sm => h (integrable_count_iff.mpr sm.norm)
      exact (tsum_eq_zero_of_not_summable ns).trans (integral_undef h).symm
  simp_rw [funext eqn]
  exact (mF.stronglyMeasurable.integral_prod_right' (ν := Measure.count)).measurable

/-- For a continuous Wilson readout, the spin contraction is Bochner
integrable on the two period cells. Coordinates are (y,x), so its second
factor is the free kernel returning from y to x. -/
theorem relative_chord_pair_integrable (b : NormalReciprocalBasis) {m σ : ℝ} (hm : 0<m)
    (hs : σ∈Ioc (0:ℝ) 1) (e : ℝ) {A : OSFourSpace → OSFourSpace} (hA : Continuous A) :
    let μ := volume.restrict (ZSpan.fundamentalDomain b)
    Integrable (fun p : OSFourSpace × OSFourSpace => relativeTraceContraction b m σ e A p.2 p.1) (μ.prod μ) := by
  intro μ
  let f := fun p : OSFourSpace × OSFourSpace => relativeTraceContraction b m σ e A p.2 p.1
  have mY (i j : Fin 4) : Measurable (fun p : OSFourSpace × OSFourSpace =>
      relativeChordEndpoint b σ e A p.2 p.1 (i,j)) := by
    change Measurable ((fun q : OSFourSpace × OSFourSpace =>
      endpointSpin b σ e A q.1 q.2 (i,j)-endpointSpin b σ 0 A q.1 q.2 (i,j)) ∘ Prod.swap)
    apply Measurable.comp _ measurable_swap
    exact (endpoint_entry_measurable b hs.1 e hA i j).sub (endpoint_entry_measurable b hs.1 0 hA i j)
  have mG (i j : Fin 4) : Measurable (fun p : OSFourSpace × OSFourSpace => diracTorusKernel b m (p.2-p.1) j i) :=
    (Matrix.entryLinearMap ℂ ℂ j i).toContinuousLinearMap.continuous.measurable.comp
      ((torus_green_measurable b m).comp (measurable_snd.sub measurable_fst))
  have mf : Measurable f := Finset.measurable_sum Finset.univ (fun i _ => Finset.measurable_sum Finset.univ
    (fun j _ => (mY i j).mul (mG i j)))
  refine ⟨mf.aestronglyMeasurable,?_⟩
  obtain ⟨C,_,H⟩ := relative_chord_spin_pairing b hm
  change (∫⁻ p, ‖f p‖ₑ ∂μ.prod μ)<⊤
  rw [lintegral_prod _ mf.enorm.aemeasurable]
  exact (H σ hs e A).trans_lt (ENNReal.mul_lt_top (ZSpan.fundamentalDomain_isBounded b).measure_lt_top ENNReal.ofReal_lt_top)

end UV.RelativeSoft
