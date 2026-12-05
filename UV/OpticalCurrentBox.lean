import UV.OpticalCurrentCalibration
import UV.ContinueOrderedTorusGaussian
import Mathlib.Analysis.Fourier.AddCircle

/-! Every relative box momentum of the calibrated optical atom and the
positive diagonal sum over independent final normal states. -/
noncomputable section
namespace UV.OpticalCurrentCone
open Real MeasureTheory Set UV.SectorPlane
open scoped Topology ENNReal

private theorem box_cost {t T : ℝ} (ht : 0<t) (hT : 0<T) :
    (sqrt (t/T))⁻¹^3=(T/(2*π))^((3:ℝ)/2)*orderedHopGaussianMass (t/2) := by
  have h : 0<t/T := div_pos ht hT
  rw [orderedHopGaussianMass,←mul_rpow (by positivity) (by positivity),
    show T/(2*π)*(π/(t/2))=(t/T)⁻¹ by field_simp [pi_ne_zero,ht.ne',hT.ne'],
    inv_rpow h.le,show (3:ℝ)/2=(1/2:ℝ)*(3:ℕ) by norm_num,rpow_mul_natCast h.le,←sqrt_eq_rpow,inv_pow]

/-- Corresponding joint budget on the complete reciprocal lattice at any
positive spacings, with the shift varying along the Wilson chord. -/
theorem box_gaussian_budget (μ : Measure ℝ) [IsFiniteMeasure μ] {τ : ℝ → ℝ} {T : ℝ} (hT : 0<T)
    (hτ : Measurable τ) (tpos : ∀ r, 0<τ r) (upper : ∀ r, τ r≤T)
    (moment : Integrable (fun r => orderedHopGaussianMass (τ r/2)) μ)
    (δ : Fin 3→ℝ) (hd : ∀ i,0<δ i) (P : Three) :
    Integrable (fun w : (ℝ×ℝ)×OrderedHopWinding => exp (-(τ w.1.1/2)*‖orderedTorusMomentum δ w.2+w.1.2 • P‖^2))
      ((μ.prod chord).prod Measure.count) := by
  let M := μ.prod chord
  let G := fun (w : (ℝ×ℝ)×OrderedHopWinding) => exp (-(τ w.1.1/2)*‖orderedTorusMomentum δ w.2+w.1.2 • P‖^2)
  have mapMeas : Measurable (orderedTorusMomentum δ) := measurable_of_countable _
  have mg : Measurable G := by dsimp [G]; fun_prop
  obtain ⟨B,hB,budget⟩ := ordered_torus_gaussian_shift hd (half_pos hT)
  let D := B*(T/(2*π))^((3:ℝ)/2)
  have row (z : ℝ×ℝ) :
      Integrable (fun n => G (z,n)) Measure.count ∧
      (∫ n,G (z,n) ∂Measure.count)≤D*orderedHopGaussianMass (τ z.1/2) := by
    let t := τ z.1
    have ht := tpos z.1
    obtain ⟨S,bound⟩ := budget (t/T) (div_pos ht hT) ((div_le_one hT).mpr (upper _)) (z.2 • P)
    have scale : T/2*(t/T)=t/2 := by field_simp [hT.ne']
    rw [scale] at S bound
    have ig : Integrable (fun n => G (z,n)) Measure.count := integrable_count_iff.mpr (by
      simpa only [G,Real.norm_of_nonneg (exp_pos _).le] using S)
    refine ⟨ig,?_⟩
    rw [integral_countable' ig]
    simp only [Measure.real,Measure.count_singleton,ENNReal.toReal_one,one_smul]
    change (∑' n,exp (-(t/2)*‖orderedTorusMomentum δ n+z.2 • P‖^2))≤_
    rw [box_cost ht hT,←mul_assoc] at bound
    exact bound
  change Integrable G (M.prod Measure.count)
  apply (integrable_prod_iff mg.aestronglyMeasurable).mpr
  refine ⟨.of_forall (fun z => (row z).1),?_⟩
  apply ((moment.comp_fst chord).const_mul D).mono' mg.stronglyMeasurable.norm.integral_prod_right'.aestronglyMeasurable
  filter_upwards with z
  simp only [G, Real.norm_of_nonneg (exp_pos _).le,Real.norm_of_nonneg (integral_nonneg fun _ => (exp_pos _).le)]
  exact (row z).2

/-- Each positive finite radial overlap with the heat-volume moment
has an absolutely summable spin weight on the complete matter lattice.
The estimate is uniform in the position of the straight Wilson mark. -/
theorem projected_box (μ : Measure ℝ) [IsFiniteMeasure μ] {T : ℝ} (hT : 0<T)
    {a τ : ℝ→ℝ} (ha : Measurable a) (hτ : Measurable τ) (apos : ∀ r,0≤a r)
    (tpos : ∀ r,0<τ r) (upper : ∀ r,τ r≤T)
    (moment : Integrable (fun r => orderedHopGaussianMass (τ r/2)) μ)
    (δ : Fin 3→ℝ) (hd : ∀ i,0<δ i) (v : ℝ) (u : UnitVector Three) (P : Three) :
    Summable (fun n => transitionSquare (projected μ a τ v u P (orderedTorusMomentum δ n))) := by
  have I := projected_integrable_of_gaussian Measure.count _ (measurable_of_countable _) μ ha hτ apos tpos v u P (box_gaussian_budget μ hT hτ tpos upper moment δ hd P)
  apply (integrable_count_iff.mp I).congr
  intro n
  exact Real.norm_of_nonneg (by rw [transition_square]; positivity)

/-- With an angularly unchanged neutral ground, the same positive, normalized
radial state produces a positive box spectral atom at energy 2m. The box
sum includes the entire reciprocal lattice and uses the cubic volume. -/
theorem calibrated_neutral_box {κ m v L : ℝ} (hκ : 0<κ) (hm : 0<m) (hv : v≠0) (hL : 0<L)
    (u : UnitVector Three) (J : OrderedHopWinding)
    (trans : inner ℝ (orderedTorusMomentum (fun _ => 2*π/L) J) u.val=0) :
    let δ := fun _ : Fin 3 => 2*π/L
    let P := orderedTorusMomentum δ J
    let μ := radialOverlap neutralProfile neutralProfile
    let τ := calibratedWidth κ
    let a := fun r => sqrt (τ r)
    let W := fun k => transitionSquare (projected μ a τ v u P k)
    let total := (∑' n,W (orderedTorusMomentum δ n))/L^3
    let ρ := ENNReal.ofReal total • Measure.dirac (2*m)
    Summable (fun n => W (orderedTorusMomentum δ n)) ∧ 0<total ∧ 0<ρ {2*m} ∧
      (2*m<‖P‖ → 0<ρ (Iio ‖P‖)) ∧ (∀ t : ℝ,0<∫ y,exp (-t*y) ∂ρ) := by
  intro δ P μ τ a W total ρ
  obtain ⟨hφ,hp,⟨C,hc⟩,hi,_⟩ := neutral_profile_normalized
  obtain ⟨fin,mass,moment⟩ := calibrated_overlap hφ hφ (fun r hr => ⟨hp r hr,hp r hr⟩) hc hi hκ
  letI : IsFiniteMeasure μ := fin
  have ht : Measurable τ := width_measurable _
  have ha : Measurable a := continuous_sqrt.measurable.comp ht
  have tp : ∀ r,0<τ r := width_pos hκ
  have S := projected_box μ hκ ha ht (fun _ => sqrt_nonneg _) tp (width_upper hκ) moment δ (fun _ => div_pos (by positivity) hL) v u P
  have z : orderedTorusMomentum δ 0=0 := by ext i; simp [orderedTorusMomentum]
  have pos : 0<total := by
    apply div_pos _ (pow_pos hL _)
    apply S.tsum_pos (fun n => by rw [transition_square]; positivity) 0
    rw [z]
    exact (calibrated_neutral_atom hκ hm hv u P trans).2.1
  refine ⟨S,pos,?_,?_,?_⟩
  · simp [ρ,ENNReal.ofReal_pos.mpr pos]
  · intro beyond
    change 0 < (ENNReal.ofReal total • Measure.dirac (2*m)) (Iio ‖P‖)
    rw [Measure.smul_apply,Measure.dirac_apply_of_mem (show 2*m∈Iio ‖P‖ from beyond),smul_eq_mul,mul_one]
    exact ENNReal.ofReal_pos.mpr pos
  · intro t
    rw [integral_smul_measure,integral_dirac,ENNReal.toReal_ofReal pos.le,smul_eq_mul]
    exact mul_pos pos (exp_pos _)

/-- Additional normal bands with positive transition squares preserve a
detected atom at the energy of the selected band, including degeneracies. -/
theorem diagonal_band_atom {ι : Type*} (j : ι) (energy w : ι→ℝ) (m initial : ℝ) (hj : 0<w j)
    (P : Three) :
    let E := fun i => 2*m+energy i-initial
    let ρ := Measure.sum fun i => ENNReal.ofReal (w i) • Measure.dirac (E i)
    ENNReal.ofReal (w j) ≤ ρ {E j} ∧ (E j<‖P‖ → 0<ρ (Iio ‖P‖)) := by
  intro E ρ
  have le : ENNReal.ofReal (w j) • Measure.dirac (E j) ≤ ρ := Measure.le_sum _ _
  constructor
  · simpa only [Measure.smul_apply,Measure.dirac_apply_of_mem (mem_singleton _),smul_eq_mul,mul_one] using le {E j}
  · intro h
    apply lt_of_lt_of_le _ (le (Iio ‖P‖))
    rw [Measure.smul_apply,Measure.dirac_apply_of_mem (show E j∈Iio ‖P‖ from h),smul_eq_mul,mul_one]
    exact ENNReal.ofReal_pos.mpr hj



local instance anglePeriod : Fact (0<(2*π:ℝ)) := ⟨by positivity⟩

/-- The character at a hop from the neutral state selects its angular
sector. Its conjugate occurs at the other end of the same current. -/
theorem angular_ground_selection (ell j : ℤ) :
    (∫ θ : AddCircle (2*π), (fourier ell θ)*star (fourier j θ) ∂AddCircle.haarAddCircle) =
      if j=ell then 1 else 0 := by
  simpa only [fourierLp,ContinuousMap.inner_toLp] using
    (orthonormal_iff_ite.mp (orthonormal_fourier (T:=2*π))) j ell

/-- Every chosen positive final radial ground function of finite quartic
norm couples to the explicit neutral state. Its energy and angular
label are retained at both ends of the projected response. -/
theorem calibrated_angular_band {κ v L : ℝ} (hκ : 0<κ) (hv : v≠0) (hL : 0<L)
    (m : ℝ) (ell : ℤ) (energy : ℤ→ℝ) {χ : ℝ→ℝ} (hχ : Measurable χ)
    (positive : ∀ r∈Ioo (0:ℝ) 1,0<χ r) (normχ : Integrable (fun r => r^4*χ r^2) interior)
    (u : UnitVector Three) (P : Three) (trans : inner ℝ P u.val=0) :
    let E := 2*m+energy ell-energy 0
    let μ := radialOverlap neutralProfile χ
    let τ := calibratedWidth κ
    let a := fun r => sqrt (τ r)
    let W := fun k => transitionSquare (projected μ a τ v u P k)
    let box := fun n => W (orderedTorusMomentum (fun _ => 2*π/L) n)
    let B := (∑' n,box n)/L^3
    let A := (∫ k,W k)/(2*π)^3
    let ρ := ENNReal.ofReal A • Measure.dirac E
    Integrable W ∧ Summable box ∧ 0<B ∧ 0<A ∧ 0<ρ {E} ∧ (E<‖P‖ → 0<ρ (Iio ‖P‖)) ∧
      (∀ t : ℝ,(∫ y,exp (-t*y) ∂ρ)=A*exp (-t*E)) := by
  intro E μ τ a W box B A ρ
  obtain ⟨hφ,hp,⟨C,hc⟩,_,_⟩ := neutral_profile_normalized
  obtain ⟨fin,mass,moment⟩ := calibrated_overlap hφ hχ (fun r hr => ⟨hp r hr,positive r hr⟩) hc normχ hκ
  letI : IsFiniteMeasure μ := fin
  have ht : Measurable τ := width_measurable _
  have ha : Measurable a := continuous_sqrt.measurable.comp ht
  have tp : ∀ r,0<τ r := width_pos hκ
  have S := projected_box μ hκ ha ht (fun _ => sqrt_nonneg _) tp (width_upper hκ) moment _ (fun _ => div_pos (by positivity : 0<2*π) hL) v u P
  have pos : 0<B := by
    apply div_pos _ (pow_pos hL _)
    apply S.tsum_pos (fun n => by rw [transition_square]; positivity) 0
    have z : orderedTorusMomentum (fun _ => 2*π/L) 0=0 := by ext i; simp [orderedTorusMomentum]
    rw [z]
    exact (positive_projected_band μ mass ha ht (fun _ => sqrt_nonneg _) (fun r => (tp r).le) hv u P trans).1
  exact ⟨continuum_atom_integrable μ ha ht (fun _ => sqrt_nonneg _) tp moment v u P,S,pos,
    projected_spectral_atom μ mass ha ht (fun _ => sqrt_nonneg _) tp moment hv u P trans m (energy 0) (energy ell)⟩

end UV.OpticalCurrentCone
