import UV.OpticalCurrentWaveBudget
import UV.OpticalIntegratedSpectrum
import UV.OpticalCurrentOrderSelection

/-! Separated-time current at order g²e² in the degree-one optical model.
The full angular radial Hilbert space is propagated between two first
Wilson variations. Both momentum readouts include every pair state, and
the positive weight detected in the ground sector survives this sum. -/
noncomputable section
namespace UV.OpticalCurrentCone
open MeasureTheory Real Set UV.SectorPlane UV.CollarEigenmode
open UV.ContinueCollarHSIdentity (radialMeasure)
open scoped InnerProductSpace Topology ENNReal

private theorem ground_budget_le {κ : ℝ} (hκ : 0<κ) (v m : ℝ) (u : UnitVector Three) (P : Three)
    {ι K : Type*} [Countable ι] [MeasurableSpace K]
    (ell : ℤ) (b : HilbertBasis ι ℝ RealRadialL2) (energy : ι → ℝ)
    (hb : ∀ i, sectorGreen ell (b i) = (energy i)⁻¹ • b i)
    (η : Measure K) (p : K → Three) (mp : Measurable p)
    (g : RealRadialL2) (χ : ℝ → ℝ) (unit : ‖g‖=1)
    (eigen : sectorGreen ell g = (characterEnergy ell)⁻¹ • g)
    (hm : Measurable χ) (hp : ∀ r∈Ioo (0:ℝ) 1,0<χ r)
    (hn : Integrable (fun r => r^4*χ r^2) interior) (hg : ∀ᵐ r ∂radialMeasure, g r=r^2*χ r) :
    let s := 2*m-characterEnergy 0
    let τ := calibratedWidth κ
    let W := fun k => transitionSquare (projected (radialOverlap neutralProfile χ) (fun r => sqrt (τ r)) τ v u P (p k))
    let X := fun k i => currentVector hκ v u P (p k) i
    Integrable W η → ENNReal.ofReal (∫ k, W k ∂η) ≤ integratedSpectrum b energy s η X {s+characterEnergy ell} := by
  intro s τ W X hI
  have hx : ∀ i j, Measurable (fun k => ⟪b j,X k i⟫_ℝ) := fun i j => (currentVector_projection_meas hκ v u P i (b j)).comp mp
  have pos (k) : 0≤W k := by dsimp [W]; rw [transition_square]; positivity
  rw [ofReal_integral_eq_lintegral_ofReal hI (.of_forall pos)]
  apply le_trans _ (integratedSpectrum_eigen_atom b energy s η X hx (sectorGreen ell) (sector_green_symmetric ell) hb g eigen unit)
  rw [←lintegral_const_mul' (2:ℝ≥0∞) _ (by norm_num)]
  apply lintegral_mono
  intro k
  change ENNReal.ofReal (transitionSquare _) ≤ _
  rw [current_ground_trace hκ v u P (p k) g χ hm hp hn hg,ENNReal.ofReal_mul (by norm_num : 0≤(2:ℝ)),
    ENNReal.ofReal_sum_of_nonneg (fun i _ => sq_nonneg _)]
  norm_num [X]

/-- The exact two-fermion transfer weight at each fully resolved outgoing
radial mode. Squaring the pair creation matrix in the CAR vacuum produces
the same spin factor used in the entire momentum-integrated spectrum. -/
theorem current_mode_Fock_response {κ : ℝ} (hκ : 0<κ) (v m t : ℝ) (u : UnitVector Three)
    (P k : Three) (f : RealRadialL2)
    (H J C : Matrix UV.PairCurvature.Vacuum.Slot UV.PairCurvature.Vacuum.Slot ℂ)
    (D : DiracMatrix) :
    let z : Three := WithLp.toLp 2 (fun i => ⟪f,currentVector hκ v u P k i⟫_ℝ)
    (UV.PairCurvature.Vacuum.timeResponse m m t H J C (opticalPair z) (opticalPair z) D).re =
      exp (-(2*m)*t) * (2*∑ i, ⟪f,currentVector hκ v u P k i⟫_ℝ^2) := by
  intro z
  rw [optical_pair_Fock_response, current_mode_trace]

/-- For every actual Green eigenbasis of the outgoing angular sector,
the positive finite measures of the complete continuum and box currents
detect the ground transition and violate cone support at |P|>E*. -/
theorem full_current_cone_atom {κ L : ℝ} (hκ : 0<κ) (hL : 0<L) {v : ℝ} (hv : v≠0) (m : ℝ)
    (ell : ℤ) (u : UnitVector Three) (P : Three) (trans : inner ℝ P u.val=0)
    {ι : Type*} (b : HilbertBasis ι ℝ RealRadialL2) (energy : ι → ℝ) (he : ∀ j, 0<energy j)
    (hb : ∀ j, sectorGreen ell (b j)=(energy j)⁻¹ • b j) :
    let s := 2*m-characterEnergy 0
    let E := 2*m+characterEnergy ell-characterEnergy 0
    let p := orderedTorusMomentum (fun _ => 2*π/L)
    let X := fun k i => currentVector hκ v u P k i
    let ρ := ENNReal.ofReal ((2*π)^3)⁻¹ • integratedSpectrum b energy s volume X
    let ρL := ENNReal.ofReal (L^3)⁻¹ • integratedSpectrum b energy s Measure.count (fun n => X (p n))
    IsFiniteMeasure ρ ∧ IsFiniteMeasure ρL ∧ 0<ρ {E} ∧ 0<ρL {E} ∧
      (E<‖P‖ → 0<ρ (Iio ‖P‖) ∧ 0<ρL (Iio ‖P‖)) := by
  intro s E p X ρ ρL
  letI : Countable ι := sector_green_index_countable ell b energy he hb
  obtain ⟨g,χ,unit,_,eigen,hm,hp,hg,hn⟩ := sector_green_ground ell
  let W := fun k => transitionSquare (projected (radialOverlap neutralProfile χ) (fun r => sqrt (calibratedWidth κ r)) (calibratedWidth κ) v u P k)
  obtain ⟨hi,hs,hbox,hvol,_,_,_⟩ := calibrated_angular_band hκ hv hL m ell characterEnergy hm hp hn u P trans
  have pos (k) : 0≤W k := by dsimp [W]; rw [transition_square]; positivity
  have Ib : Integrable (fun n => W (p n)) Measure.count := integrable_count_iff.mpr (by simpa only [Real.norm_of_nonneg (pos _)] using hs)
  have full := ground_budget_le hκ v m u P ell b energy hb volume id measurable_id g χ unit eigen hm hp hn hg hi
  have cell := ground_budget_le hκ v m u P ell b energy hb Measure.count p (measurable_of_countable _) g χ unit eigen hm hp hn hg Ib
  have hA : 0 < ∫ k, W k := (div_pos_iff_of_pos_right (by positivity : 0<(2*π)^3)).mp hvol
  have hB : 0 < ∫ n, W (p n) ∂Measure.count := by
    rw [integral_countable' Ib]
    simpa only [Measure.real,Measure.count_singleton,ENNReal.toReal_one,one_smul] using (div_pos_iff_of_pos_right (pow_pos hL 3)).mp hbox
  have energy_id : E=s+characterEnergy ell := by dsimp [E,s]; ring
  have V : 0 < ρ {E} := by
    change 0 < (_ • integratedSpectrum b energy s volume X) {E}
    rw [Measure.smul_apply,smul_eq_mul,energy_id]
    exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by positivity)).ne' ((ENNReal.ofReal_pos.mpr hA).trans_le full).ne'
  have B : 0 < ρL {E} := by
    change 0 < (_ • integratedSpectrum b energy s Measure.count (fun n => X (p n))) {E}
    rw [Measure.smul_apply,smul_eq_mul,energy_id]
    exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by positivity)).ne' ((ENNReal.ofReal_pos.mpr hB).trans_le cell).ne'
  have Vfin := integratedSpectrum_finite b energy s volume X
    (fun i j => currentVector_projection_meas hκ v u P i (b j)) (fun i => (full_current_trace_finite hκ hL v u P i).1)
  have Bfin := integratedSpectrum_finite b energy s Measure.count (fun n => X (p n))
    (fun _ _ => measurable_of_countable _) (fun i => integrable_count_iff.mpr (by
      simpa only [Real.norm_of_nonneg (sq_nonneg _)] using (full_current_trace_finite hκ hL v u P i).2))
  have finite_scale (μ : Measure ℝ) (a : ℝ) (hf : IsFiniteMeasure μ) : IsFiniteMeasure (ENNReal.ofReal a • μ) := by
    exact ⟨by rw [Measure.smul_apply,smul_eq_mul]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.measure_univ_lt_top⟩
  refine ⟨finite_scale _ _ Vfin,finite_scale _ _ Bfin,V,B,?_⟩
  intro hout
  have sub : ({E}:Set ℝ) ⊆ Iio ‖P‖ := singleton_subset_iff.mpr hout
  exact ⟨V.trans_le (measure_mono sub),B.trans_le (measure_mono sub)⟩

theorem transverse_polarization {P : Three} (hn : P≠0) :
    ∃ u : UnitVector Three, inner ℝ P u.val=0 := by
  letI : Fact (Module.finrank ℝ Three = 2+1) := ⟨by simp [Three,ChargeSpatialMomentum]⟩
  let b := OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜:=ℝ) 2 hn
  exact ⟨⟨(b 0 : Three),b.norm_eq_one 0⟩,Submodule.mem_orthogonal_singleton_iff_inner_right.mp (b 0).property⟩

open UV.ExpandedRadialOperator

/-- The very same measures have the separated-time correlator for their
Laplace transform. The factor outside the Friedrichs transfer subtracts the
prepared neutral energy and adds the onsite particle and hole energies.
The two normalization constants give the respective densities per volume. -/
theorem full_current_time_response {κ L : ℝ} (hκ : 0<κ) (hL : 0<L) (v m : ℝ) (u : UnitVector Three)
    (P : Three) {t : ℝ} (ht : 0≤t) (ell : ℤ) {ι : Type*}
    (b : HilbertBasis ι ℝ RealRadialL2) (energy : ι → ℝ)
    (he : ∀ j,0<energy j) (hb : ∀ j,sectorGreen ell (b j)=(energy j)⁻¹ • b j) :
    let s := 2*m-characterEnergy 0
    let p := orderedTorusMomentum (fun _ => 2*π/L)
    let X := fun k i => currentVector hκ v u P k i
    let T := spectralMultiplier b (fun j => exp (-t*energy j)) (opticalHeatBound energy (fun j => (he j).le) ht)
    let f := fun k i => exp (-t*s)*⟪X k i,T (X k i)⟫_ℝ
    let ρ := ENNReal.ofReal ((2*π)^3)⁻¹ • integratedSpectrum b energy s volume X
    let ρL := ENNReal.ofReal (L^3)⁻¹ • integratedSpectrum b energy s Measure.count (fun n => X (p n))
    (∫ y,exp (-t*y) ∂ρ)=((2*π)^3)⁻¹*(2*∑ i,∫ k,f k i) ∧
    (∫ y,exp (-t*y) ∂ρL)=(L^3)⁻¹*(2*∑ i,∫ n,f (p n) i ∂Measure.count) := by
  intro s p X T f ρ ρL
  letI : Countable ι := sector_green_index_countable ell b energy he hb
  have hp := fun i j => currentVector_projection_meas hκ v u P i (b j)
  have hI := fun i => full_current_trace_finite hκ hL v u P i
  have hB (i) : Integrable (fun n => ‖X (p n) i‖^2) Measure.count := integrable_count_iff.mpr (by
    simpa only [Real.norm_of_nonneg (sq_nonneg _)] using (hI i).2)
  constructor
  · rw [show ρ = _ from rfl,integral_smul_measure,ENNReal.toReal_ofReal (by positivity),smul_eq_mul]
    exact congrArg (((2*π)^3)⁻¹ * ·) (integratedSpectrum_laplace b energy s volume X hp (fun j => (he j).le) ht (fun i => (hI i).1))
  · rw [show ρL = _ from rfl,integral_smul_measure,ENNReal.toReal_ofReal (by positivity),smul_eq_mul]
    exact congrArg ((L^3)⁻¹ * ·) (integratedSpectrum_laplace b energy s Measure.count (fun n => X (p n))
      (fun _ _ => measurable_of_countable _) (fun j => (he j).le) ht hB)

end UV.OpticalCurrentCone
