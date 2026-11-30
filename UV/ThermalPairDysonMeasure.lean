import UV.ThermalPairHamiltonian

/-! Exact Euclidean Dyson covariance from the standing-mode Hamiltonian and its
Gibbs transition measures. The result assumes the common invariant spectral
core. Identifying the measures with Fourier coefficients of time-ordered
correlators in the full torus Fock realization is a separate step. -/

noncomputable section
namespace UV.ThermalPair
open Real Set MeasureTheory MeasureTheory.Measure
open scoped ENNReal ComplexInnerProductSpace

/-- The Lehmann resolvent at positive Euclidean frequency squared. -/
def energyResolvent (ρ : Measure ℝ) (x : ℝ) : ℝ := ∫ s, (x+s)⁻¹ ∂ρ

/-- Integrating the setwise transition identity produces the Dyson covariance.
A finite first photon moment suffices for the weighted current resolvent.
For nonzero coupling the unweighted current integral also exists. -/
theorem dyson_from_energy_measures {ρ η : Measure ℝ} [IsProbabilityMeasure ρ]
    {k c x : ℝ} (hx : 0<x) (hs : ∀ᵐ s ∂ρ, 0≤s)
    (hi : Integrable (fun s : ℝ => s) ρ) (hm : ∫ s, s ∂ρ = k^2)
    (hrel : ρ.withDensity (fun s => ENNReal.ofReal ((s-k^2)^2)) = ENNReal.ofReal (c^2) • η) :
    Integrable (fun s : ℝ => (x+s)⁻¹) ρ ∧
    Integrable (fun s : ℝ => (x+s)⁻¹) (ENNReal.ofReal (c^2) • η) ∧
    (c ≠ 0 → Integrable (fun s : ℝ => (x+s)⁻¹) η) ∧
    energyResolvent ρ x = (x+k^2)⁻¹ + c^2*((x+k^2)⁻¹)^2*energyResolvent η x := by
  have hxa : 0<x+k^2 := add_pos_of_pos_of_nonneg hx (sq_nonneg _)
  let r := fun s : ℝ => (x+s)⁻¹
  let f := fun s : ℝ => (s-k^2)^2*r s
  let d := fun s : ℝ => (x+k^2)^2*r s+s-(x+2*k^2)
  have hr : Integrable r ρ := by
    apply (integrable_const (μ := ρ) (x⁻¹)).mono' ((measurable_const.add measurable_id).inv.aestronglyMeasurable)
    filter_upwards [hs] with s h
    change ‖(x+s)⁻¹‖ ≤ x⁻¹
    rw [Real.norm_of_nonneg (inv_nonneg.mpr (add_nonneg hx.le h))]
    exact inv_anti₀ hx (le_add_of_nonneg_right h)
  have hdm := hr.const_mul ((x+k^2)^2)
  have hd : Integrable d ρ := (hdm.add hi).sub (integrable_const _)
  have hfd : f =ᵐ[ρ] d := by
    filter_upwards [hs] with s h
    dsimp [f,d,r]
    field_simp [(add_pos_of_pos_of_nonneg hx h).ne']
    ring
  have hf := hd.congr hfd.symm
  let w := fun s : ℝ => ENNReal.ofReal ((s-k^2)^2)
  have hw : Measurable w := by dsimp [w]; fun_prop
  have hfin : ∀ᵐ s ∂ρ, w s < ∞ := Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have hw_int : Integrable r (ρ.withDensity w) := by
    apply (integrable_withDensity_iff_integrable_smul' hw hfin).mpr
    simpa only [w,ENNReal.toReal_ofReal (sq_nonneg _),smul_eq_mul] using hf
  have hc_int : Integrable r (ENNReal.ofReal (c^2) • η) := hrel ▸ hw_int
  refine ⟨hr,hc_int,fun hc => (integrable_smul_measure
    (ENNReal.ofReal_ne_zero_iff.mpr (sq_pos_of_ne_zero hc)) ENNReal.ofReal_ne_top).mp hc_int,?_⟩
  have hval : (∫ s, f s ∂ρ) = (x+k^2)^2*energyResolvent ρ x+k^2-(x+2*k^2) := by
    rw [integral_congr_ae hfd]
    dsimp only [d]
    rw [integral_sub (f := fun s => (x+k^2)^2*r s+s) (g := fun _ => x+2*k^2)
      (hdm.add hi) (integrable_const _),integral_add hdm hi,integral_const_mul,hm,integral_const]
    simp only [measureReal_univ_eq_one,one_smul,energyResolvent,r]
  have hj : (∫ s, f s ∂ρ) = c^2*energyResolvent η x := calc
    _ = ∫ s, r s ∂ρ.withDensity w := by
      rw [integral_withDensity_eq_integral_toReal_smul hw hfin]
      simp only [w,ENNReal.toReal_ofReal (sq_nonneg _),smul_eq_mul,f]
    _ = _ := by
      rw [show ρ.withDensity w = _ from hrel,integral_smul_measure]
      simp only [ENNReal.toReal_ofReal (sq_nonneg _),smul_eq_mul,r,energyResolvent]
  have h := hval.symm.trans hj
  field_simp [hxa.ne']
  linarith only [h]

/-- At zero coupling the setwise identity forces the photon to be supported
on its free shell even for a current measure of infinite mass. -/
theorem free_shell_of_zero_coupling {ρ : Measure ℝ} {k : ℝ}
    (hrel : ρ.withDensity (fun s => ENNReal.ofReal ((s-k^2)^2)) = 0) :
    ∀ᵐ s ∂ρ, s=k^2 := by
  have hw : Measurable (fun s : ℝ => ENNReal.ofReal ((s-k^2)^2)) := by fun_prop
  filter_upwards [(withDensity_eq_zero_iff hw.aemeasurable).mp hrel] with s h
  change ENNReal.ofReal ((s-k^2)^2)=0 at h
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (ENNReal.ofReal_eq_zero.mp h) (sq_nonneg _)))

variable {D K ι : Type*} [NormedAddCommGroup D] [InnerProductSpace ℂ D]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]

/-- A bounded thermal current has a finite positive-frequency response even
at zero coupling. The Gibbs-weighted row-square bound permits unbounded
currents as well. The current spectral measure itself need not be finite. -/
theorem gibbs_resolvent_integrable_of_rows {β Z x : ℝ} (hβ : 0<β) (hZ : 0<Z) (hx : 0<x)
    (E : ι → ℝ) (J : ι → ι → ℂ)
    (rows : Summable (fun p : ι×ι => exp (-β*E p.1)/Z*‖J p.1 p.2‖^2)) :
    Integrable (fun s : ℝ => (x+s)⁻¹) (gibbsSpectrum β Z E J) := by
  let m := fun z : Upward E => exp (-β*E z.val.1)/Z*‖J z.val.1 z.val.2‖^2
  let a := fun z : Upward E => gibbsFactor β Z z * ‖J z.val.1 z.val.2‖^2 * (x+gap z^2)⁻¹
  have hm : Summable m := rows.subtype {p | E p.1 < E p.2}
  have ha (z : Upward E) : 0≤a z :=
    mul_nonneg (mul_nonneg (gibbs_factor_pos hβ hZ z).le (sq_nonneg _))
      (inv_nonneg.mpr (add_nonneg hx.le (sq_nonneg _)))
  have hsum : Summable a := by
    apply (hm.mul_left ((sqrt x)⁻¹)).of_nonneg_of_le ha
    intro z
    let w := exp (-β*E z.val.1)
    let v := exp (-β*E z.val.2)
    have hv : 0≤v := (exp_pos _).le
    have hg : 0≤gap z := (sub_pos.mpr z.property).le
    have hh : 2*gap z*(w-v) ≤ 2*gap z*w :=
      mul_le_mul_of_nonneg_left (sub_le_self _ hv) (by positivity)
    have hgap : 2*gap z/(x+gap z^2) ≤ (sqrt x)⁻¹ := by
      rw [div_le_iff₀ (add_pos_of_pos_of_nonneg hx (sq_nonneg _)),inv_mul_eq_div,
        le_div_iff₀ (sqrt_pos.mpr hx)]
      nlinarith [sq_nonneg (sqrt x-gap z),Real.sq_sqrt hx.le]
    have he : gibbsFactor β Z z ≤ 2*gap z*w/Z := (div_le_div_iff_of_pos_right hZ).mpr hh
    change gibbsFactor β Z z * ‖J z.val.1 z.val.2‖^2 * (x+gap z^2)⁻¹ ≤ _
    calc
      _ ≤ (2*gap z*w/Z)*‖J z.val.1 z.val.2‖^2*(x+gap z^2)⁻¹ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he (sq_nonneg _)) (by positivity)
      _ = (2*gap z/(x+gap z^2))*m z := by dsimp [m,w]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hgap (by dsimp [m]; positivity)
  refine ⟨(measurable_const.add measurable_id).inv.aestronglyMeasurable,?_⟩
  rw [hasFiniteIntegral_iff_ofReal ((gibbs_positive_energy β Z E J).mono fun s hs =>
    inv_nonneg.mpr (add_nonneg hx.le hs.le))]
  calc
    (∫⁻ s : ℝ, ENNReal.ofReal ((x+s)⁻¹) ∂gibbsSpectrum β Z E J) =
        ∑' z : Upward E, ENNReal.ofReal (a z) := by
      simp only [gibbsSpectrum,lintegral_sum_measure,lintegral_smul_measure,lintegral_dirac,
        smul_eq_mul,a,ENNReal.ofReal_mul (mul_nonneg (gibbs_factor_pos hβ hZ _).le (sq_nonneg _))]
    _ = ENNReal.ofReal (∑' z : Upward E, a z) := (ENNReal.ofReal_tsum_of_nonneg ha hsum).symm
    _ < ∞ := ENNReal.ofReal_lt_top

/-- The Gibbs norm bound on each eigenvector controls the complete pair
sum for the same symmetric current, by Parseval. -/
theorem bounded_current_gibbs_rows
    (embed : D →ₗᵢ[ℂ] K) (b : HilbertBasis ι ℂ K) (u : ι → D) (basis : ∀ i, embed (u i)=b i)
    (J : D →ₗ[ℂ] D) (hj : J.IsSymmetric) {M : ℝ} (bound : ∀ i, ‖J (u i)‖ ≤ M)
    (p : ι → ℝ) (hpos : ∀ i, 0≤p i) (hs : Summable p) :
    Summable (fun z : ι×ι => p z.1*‖⟪u z.1,J (u z.2)⟫‖^2) := by
  have row (i : ι) : HasSum (fun j => ‖⟪u i,J (u j)⟫‖^2) (‖J (u i)‖^2) := by
    have h : HasSum (fun j => ‖⟪b j,embed (J (u i))⟫‖^2) (‖embed (J (u i))‖^2) := by
      simpa only [ENNReal.toReal_ofNat,Real.rpow_two,b.repr_apply_apply,LinearIsometryEquiv.norm_map] using
        lp.hasSum_norm (by norm_num : (0:ℝ) < (2:ℝ≥0∞).toReal) (b.repr (embed (J (u i))))
    rw [embed.norm_map] at h
    apply h.congr_fun
    intro j
    rw [←basis j,embed.inner_map_map,←hj (u i) (u j),norm_inner_symm]
  have nonneg (z : ι×ι) : 0 ≤ p z.1*‖⟪u z.1,J (u z.2)⟫‖^2 := mul_nonneg (hpos _) (sq_nonneg _)
  apply (summable_prod_of_nonneg nonneg).mpr
  refine ⟨fun i => ((row i).mul_left (p i)).summable,?_⟩
  have rowSum (i : ι) : (∑' j, p i*‖⟪u i,J (u j)⟫‖^2) = p i*‖J (u i)‖^2 :=
    ((row i).mul_left (p i)).tsum_eq
  change Summable (fun i => ∑' j, p i*‖⟪u i,J (u j)⟫‖^2)
  apply Summable.congr _ (fun i => (rowSum i).symm)
  apply (hs.mul_right (M^2)).of_nonneg_of_le (fun i => mul_nonneg (hpos i) (sq_nonneg _))
  intro i
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (bound i) 2) (hpos i)

/-- For the explicit Hamiltonian on a transverse standing-mode spectral core,
both Lehmann integrals exist and satisfy the exact Dyson covariance at every
positive squared frequency. The Gibbs partition is that of this Hamiltonian,
and the result includes zero magnetic coupling. -/
theorem standing_dyson_covariance [Nonempty ι]
    (embed : D →ₗᵢ[ℂ] K) (b : HilbertBasis ι ℂ K) (u : ι → D)
    (basis : ∀ i, embed (u i)=b i) (R A P J : Module.End ℂ D)
    (hr : R.IsSymmetric) (ha : A.IsSymmetric) (hp : P.IsSymmetric) (hj : J.IsSymmetric)
    {β k : ℝ} (hβ : 0<β) (hk : 0<k) (c : ℝ)
    (can : ⁅A,P⁆ = Complex.I • 1) (rA : Commute R A) (rP : Commute R P)
    (jA : Commute J A) (jP : Commute J P)
    (E : ι → ℝ) (eig : ∀ i, standingHamiltonian R A P J k c (u i)=(E i:ℂ) • u i)
    {B M : ℝ} (rest : ∀ i, -B ≤ (⟪u i,R (u i)⟫).re) (current : ∀ i, ‖J (u i)‖≤M)
    (half : Summable (fun i => exp (-(β/2)*E i))) :
    let Z := ∑' i, exp (-β*E i)
    let ρ := gibbsSpectrum β Z E (fun i j => ⟪u i,A (u j)⟫)
    let η := gibbsSpectrum β Z E (fun i j => ⟪u i,J (u j)⟫)
    ∀ x : ℝ, 0<x →
      Integrable (fun s : ℝ => (x+s)⁻¹) ρ ∧
      Integrable (fun s : ℝ => (x+s)⁻¹) η ∧
      energyResolvent ρ x = (x+k^2)⁻¹ + c^2*((x+k^2)⁻¹)^2*energyResolvent η x := by
  intro Z ρ η x hx
  have summ : Summable (fun i => exp (-β*E i)) := by
    apply (half.mul_left (∑' i, exp (-(β/2)*E i))).of_nonneg_of_le (fun i => (exp_pos _).le)
    intro i
    rw [show -β*E i=(-(β/2)*E i)+(-(β/2)*E i) by ring,exp_add]
    exact mul_le_mul_of_nonneg_right (half.le_tsum i (fun j _ => (exp_pos _).le)) (exp_pos _).le
  have zpos : 0<Z := summ.tsum_pos (fun i => (exp_pos _).le) (Classical.arbitrary ι) (exp_pos _)
  obtain ⟨mass,first,mean,_⟩ := standing_photon_weight embed b u basis
    R A P J hr ha hp hj hβ hk c can rA rP jA jP E eig rest current half
  letI : IsProbabilityMeasure ρ := ⟨mass⟩
  have ht := (oscillator_transition_spectrum hβ zpos k c (standingHamiltonian R A P J k c) A J
    (standing_symmetric R A P J k c hr ha hp hj jA.symm) u E eig
    (standing_double_commutator R A P J k c can rA rP jA jP)).1
  have h := dyson_from_energy_measures (ρ := ρ) (η := η) hx
    ((gibbs_positive_energy _ _ _ _).mono fun _ => le_of_lt) first mean ht
  have rows := bounded_current_gibbs_rows embed b u basis J hj current
    (fun i => exp (-β*E i)/Z) (fun _ => (div_pos (exp_pos _) zpos).le) (summ.div_const Z)
  exact ⟨h.1,gibbs_resolvent_integrable_of_rows hβ zpos hx E _ rows,h.2.2.2⟩

end UV.ThermalPair
