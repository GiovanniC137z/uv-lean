import UV.ThermalPairStandingBulk

/-! The zero-transfer limit of the actual finite-box connected current
is the Stieltjes transform of the continuum pair density. The spatially
constant magnetic photon has zero curl; the limit here is for the current. -/
noncomputable section
namespace UV.ThermalPair.Smeared.Interaction.Cube
open Real MeasureTheory Set Filter UV.SectorPlane UV.FurtherOptical UV.EuclideanLattice
open scoped Topology ENNReal

/-- The continuum susceptibility with the physical Fourier normalization
equals the Stieltjes transform of the printed strictly positive
two-particle spectral density above the threshold. -/
theorem bulk_zero_transfer_transform {m σ : ℝ} (hm : 0<m) (hσ : 0<σ) (ν : ℝ)
    (u : UnitVector Spatial) :
    let T := Ioi (4*m^2)
    let H := fun s => freeCurrentDensity m σ s/(ν^2+s)
    IntegrableOn H T ∧ 0 < ∫ s in T, H s ∧
      (2/(2*π)^3)*(∫ p : Spatial, continuumPairLine (σ^2) m ν 0 p) = ∫ s in T, H s := by
  intro T H
  let V := (2*π)^3
  let F := fun s : ℝ => ENNReal.ofReal (ν^2+s)⁻¹
  have measurableF : Measurable F := by dsimp [F]; fun_prop
  have density := continuum_free_current (EuclideanSpace.basisFun (Fin 3) ℝ) u hm σ F measurableF
  let f := continuumPairLine (σ^2) m ν 0
  have fi := bulk_current_integrable_positive hm (sq_pos_of_pos hσ) ν 0
  have Hnonneg (s) (hs : s∈T) : 0≤H s := by
    have h := freeCurrentDensity_pos (σ:=σ) hs
    exact div_nonneg h.le (add_nonneg (sq_nonneg _) ((by positivity : (0:ℝ)≤4*m^2).trans hs.le))
  have Hmeas : Measurable H := by unfold H freeCurrentDensity; fun_prop
  have IH : IntegrableOn H T := by
    have f₀ : IntegrableOn (freeCurrentDensity m σ) T := by simpa using (free_current_moments hm hσ 0).1
    apply (f₀.mul_const ((4*m^2)⁻¹)).mono' Hmeas.aestronglyMeasurable
    filter_upwards [ae_restrict_mem (μ:=MeasureTheory.volume) (measurableSet_Ioi (a:=4*m^2))] with s hs
    rw [Real.norm_of_nonneg (Hnonneg s hs)]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity : (0:ℝ)<4*m^2)
      (hs.le.trans (le_add_of_nonneg_left (sq_nonneg ν)))) (freeCurrentDensity_pos hs).le
  have left (p : Spatial) :
      (let D := energy m p + energy m (-p)
       F (D^2) * ENNReal.ofReal (spinPairWeight u * (attenuation (σ^2) p * attenuation (σ^2) (-p))^2 * (2*D)/V))
       = ENNReal.ofReal ((2/V)*f p) := by
    let D := energy m p+energy m (-p)
    have hden : 0≤(ν^2+D^2)⁻¹ := inv_nonneg.mpr (add_nonneg (sq_nonneg _) (sq_nonneg _))
    change ENNReal.ofReal (ν^2+D^2)⁻¹ * _ = _
    rw [←ENNReal.ofReal_mul hden,unit_spin_pair_weight]
    congr 1
    dsimp [f,continuumPairLine,D]
    rw [zero_sub]
    ring
  have right (s : ℝ) (hs : s∈T) : F s * ENNReal.ofReal (freeCurrentDensity m σ s) = ENNReal.ofReal (H s) := by
    have hden : 0≤(ν^2+s)⁻¹ := inv_nonneg.mpr (add_nonneg (sq_nonneg _) ((by positivity : (0:ℝ)≤4*m^2).trans hs.le))
    dsimp only [F]
    rw [←ENNReal.ofReal_mul hden]
    exact congrArg _ (by dsimp [H]; ring)
  change (∫⁻ p : Spatial, _) = (∫⁻ s in T, F s * ENNReal.ofReal (freeCurrentDensity m σ s)) at density
  rw [lintegral_congr left,lintegral_congr_ae ((ae_restrict_mem (μ:=MeasureTheory.volume) measurableSet_Ioi).mono right)] at density
  have normal : 0<2/V := by dsimp [V]; positivity
  have pos : ∀ᵐ p ∂MeasureTheory.volume, 0≤(2/V)*f p := ae_of_all _ (fun p => mul_nonneg normal.le (by
    dsimp [f,continuumPairLine,UV.FurtherOptical.energy,UV.FurtherOptical.attenuation]
    positivity))
  have positive : 0 < (2/V)*(∫ p,f p) := mul_pos normal fi.2
  have total : (2/V)*(∫ p,f p) = ∫ s in T, H s := by
    rw [←integral_const_mul,integral_eq_lintegral_of_nonneg_ae pos (fi.1.const_mul _).aestronglyMeasurable,
      integral_eq_lintegral_of_nonneg_ae ((ae_restrict_mem measurableSet_Ioi).mono Hnonneg) IH.aestronglyMeasurable,density]
  exact ⟨IH,total ▸ positive,total⟩

/-- The zero-transfer Stieltjes law is the actual joint limit of the free
Gibbs current on allowed nonzero box modes and signed thermal carriers.
The box and inverse-temperature sequences may grow at unrelated rates. -/
theorem free_current_density_from_boxes {m κ r σ : ℝ} (hm : 0<m) (hσ : 0<σ) (width : κ*r=σ^2)
    (ν : ℝ) (s : Fin 2) (L β : ℕ→ℝ) (hL : ∀ i,0<L i) (hβ : ∀ i,0<β i)
    (large : Tendsto L atTop atTop) (cold : Tendsto β atTop atTop) :
    let d := fun i => 2*π/L i
    let hd := fun i => div_pos (show (0:ℝ)<2*π by positivity) (hL i)
    ∃ (j : ℕ→MaxwellMode) (q : ℕ→ℤ), (∀ i, (j i).1=s) ∧
      Tendsto (fun i => gridPoint (d i) (j i).2.val) atTop (𝓝 (0:Spatial)) ∧
      Tendsto (fun i => 2*π/β i*(q i:ℝ)) atTop (𝓝 ν) ∧
      Tendsto (fun i => ∫ τ in (0:ℝ)..β i, CARTrace.carrierPhase (β i) (q i) τ *
        freeCurrentTime (β i) (d i) m (L i) κ r (hd i) (j i) τ) atTop
        (𝓝 ((∫ S in Ioi (4*m^2), freeCurrentDensity m σ S/(ν^2+S):ℝ):ℂ)) := by
  intro d hd
  have mesh : Tendsto d atTop (𝓝 0) := by
    simpa only [d,div_eq_mul_inv,mul_zero] using (tendsto_inv_atTop_zero.comp large).const_mul (2*π)
  obtain ⟨j,pol,space⟩ := sample_spatial_mode d hd mesh 0 s
  let q := fun i => ⌊β i*ν/(2*π)⌋
  have freq := (sampled_carrier_limit ν).comp cold
  have uv := free_current_joint_limit hm (by rw [width]; exact sq_pos_of_pos hσ) 0 L β hL hβ large cold j q space freq
  let unit : UnitVector Spatial := ⟨EuclideanSpace.single 0 1,by simp⟩
  have eq := (bulk_zero_transfer_transform hm hσ ν unit).2.2
  dsimp only at uv
  conv at uv => rhs; rw [width,eq]
  exact ⟨j,q,pol,space,freq,uv⟩

end UV.ThermalPair.Smeared.Interaction.Cube
