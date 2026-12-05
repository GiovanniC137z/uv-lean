import UV.OpticalAngularCurrentGround
import UV.ChargedRadialBasis
import UV.ExpandedNeutralRadialOperator
import UV.NeutralTipComplexTransfer

/-! The outgoing angular character carries its actual radial Green operator.
The neutral and charged realizations each have a complete positive-energy
basis, and a unit ground eigenvector represented by the physical profile. -/

noncomputable section
namespace UV.OpticalCurrentCone
open MeasureTheory Real Set UV.CollarEigenmode UV.ChargedBridge UV.OpticalPairVolume
open UV.ContinueCollarHSIdentity (radialMeasure radial_measure_eq_open)
open UV.ExpandedNeutralRadial
open scoped InnerProductSpace Topology ENNReal
open private UV.OpticalPairVolume.outerSol from UV.NeutralTipGreen

def sectorGreen (ell : ℤ) : RealRadialL2 →L[ℝ] RealRadialL2 :=
  if hl : ell = 0 then neutralGreenOperator else greenOperator (angularScale_pos ⟨ell,hl⟩)

theorem sector_green_symmetric (ell : ℤ) : (sectorGreen ell).toLinearMap.IsSymmetric := by
  unfold sectorGreen
  split
  · exact neutralGreenOperator_symmetric
  · exact greenOperator_symmetric _

theorem sector_green_basis (ell : ℤ) :
    ∃ (ι : Type) (b : HilbertBasis ι ℝ RealRadialL2) (energy : ι → ℝ),
      (∀ i, 0 < energy i) ∧ ∀ i, sectorGreen ell (b i) = (energy i)⁻¹ • b i := by
  by_cases hz : ell=0
  · obtain ⟨ι,b,e,hp,he,_⟩ := neutralOperator_eigenbasis
    exact ⟨ι,b,fun i => (e i)⁻¹,fun i => inv_pos.mpr (hp i),fun i => by simpa [sectorGreen,hz] using he i⟩
  · let J : AngularCharge := ⟨ell,hz⟩
    let b := chargedBasis J
    refine ⟨b.index,b.basis,b.energy,fun i => ?_,fun i => by simpa [sectorGreen,hz] using b.eigen i⟩
    exact (show 0<2+((J:ℤ):ℝ)^2 by positivity).trans (b.classicalMode i).energy_floor

theorem sector_green_index_countable {ι : Type*} (ell : ℤ) (b : HilbertBasis ι ℝ RealRadialL2)
    (energy : ι → ℝ) (hp : ∀ i, 0<energy i)
    (he : ∀ i, sectorGreen ell (b i) = (energy i)⁻¹ • b i) : Countable ι := by
  have hs : Summable (fun i => ‖sectorGreen ell (b i)‖^2) := by
    unfold sectorGreen
    split
    · exact neutralGreenOperator_square_columns b
    · exact greenOperator_square_columns b _
  have supp := hs.countable_support
  have eqn : Function.support (fun i => ‖sectorGreen ell (b i)‖^2) = univ := by
    ext i
    simp only [Function.mem_support,mem_univ,iff_true,he,norm_smul,b.orthonormal.norm_eq_one,mul_one]
    exact pow_ne_zero 2 (norm_ne_zero_iff.mpr (inv_ne_zero (hp i).ne'))
  exact Set.countable_univ_iff.mp (eqn ▸ supp)

private theorem neutral_real_green_eq : neutralGreenOperator = neutralRadialGreenOperator := by
  ext f : 1
  apply Lp.ext
  have on := ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Ioc (a := (0:ℝ)) (b := 1))
  filter_upwards [neutralGreenOperator_coe f,radial_green_operator_apply f,on] with r he hF hr
  rw [he,hF]
  apply integral_congr_ae
  filter_upwards [on] with s hs
  simp only [neutralKernel,if_pos (And.intro hr hs),UV.RoughCurvature.neutralCollarGreen,neutralGreen,UV.OpticalPairVolume.outerSol]
  ring

/-- In the neutral case the physical ground is the normalized first Bessel
root. In a nonzero angular sector the strictly positive Green top eigenvector
solves the radial equation with the literal coefficient ell². -/
theorem sector_green_ground (ell : ℤ) :
    ∃ (g : RealRadialL2) (χ : ℝ → ℝ), ‖g‖ = 1 ∧ 0 < characterEnergy ell ∧
      sectorGreen ell g = (characterEnergy ell)⁻¹ • g ∧ Measurable χ ∧
      (∀ r ∈ Ioo (0:ℝ) 1, 0 < χ r) ∧
      (∀ᵐ r ∂radialMeasure, g r = r^2*χ r) ∧
      Integrable (fun r => r^4*χ r^2) interior := by
  have on : ∀ᵐ r ∂radialMeasure, r∈Ioo (0:ℝ) 1 := radial_measure_eq_open ▸ ae_restrict_mem measurableSet_Ioo
  by_cases hz : ell=0
  · subst ell
    let N := sqrt (∫ r,r^4*regularProfile r^2 ∂interior)
    let g := N⁻¹ • neutralRegularMode
    obtain ⟨hm,hp,_,hi,hn⟩ := neutral_profile_normalized
    have rep : ∀ᵐ r ∂radialMeasure, g r=r^2*neutralProfile r := by
      filter_upwards [Lp.coeFn_smul N⁻¹ neutralRegularMode,regularRadial_coe (neutralEigenfunction neutralFrequency)
        (continuous_neutral_eigenfunction _),on] with r hG hF hr
      change neutralRegularMode r = _ at hF
      change (N⁻¹ • neutralRegularMode) r = _
      rw [hG,Pi.smul_apply,smul_eq_mul,hF]
      change N⁻¹*neutralEigenfunction neutralFrequency r = r^2*((neutralEigenfunction neutralFrequency r/r^2)/N)
      field_simp [hr.1.ne']
    have sq := radial_norm g _ rep
    have hi : (∫ r, (r^2*neutralProfile r)^2 ∂radialMeasure)=1 := by
      rw [radial_measure_eq_open]
      apply Eq.trans _ hn
      apply integral_congr_ae
      exact .of_forall fun r => by ring
    have hn' : ‖g‖=1 := by change (∫ r, _ ∂radialMeasure) = ‖g‖^2 at sq; nlinarith only [hi,sq,norm_nonneg g]
    refine ⟨g,neutralProfile,hn',by simpa [characterEnergy] using sq_pos_of_pos (pi_pos.trans neutral_first_regular_mode.1.1),?_,hm,hp,rep,neutral_profile_normalized.2.2.2.1⟩
    change neutralGreenOperator (N⁻¹ • neutralRegularMode) = (neutralFrequency^2)⁻¹ • (N⁻¹ • neutralRegularMode)
    rw [neutral_real_green_eq,map_smul,neutral_radial_ground_inverse,smul_comm]
  · let J : AngularCharge := ⟨ell,hz⟩
    obtain ⟨g,u,d,hg,hG,co,cu,hu,hp⟩ := lowest_positive_green_mode (angularScale_pos J)
    let χ := fun r => u r/r^2
    have pos : 0<characterEnergy ell := by
      change 0 < dite _ _ _
      rw [dif_neg hz]
      exact (show 0 < 2+(3*angularScale J)^2 by positivity).trans hu.energy_floor
    have rep : ∀ᵐ r ∂radialMeasure, g r=r^2*χ r := by
      filter_upwards [co,on] with r h hr
      rw [h]
      dsimp [χ]; field_simp [hr.1.ne']
    have normalized : (∫ r,r^4*χ r^2 ∂interior)=1 := by
      apply Eq.trans _ hu.normalized
      change _ = ∫ r, u r^2 ∂radialMeasure
      rw [radial_measure_eq_open]
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem (μ:=(volume : Measure ℝ)) (measurableSet_Ioo (a:=(0:ℝ)) (b:=1))] with r hr
      dsimp [χ]; field_simp [hr.1.ne']
    refine ⟨g,χ,hg,pos,by simpa [sectorGreen,characterEnergy,hz] using hG,cu.measurable.div (measurable_id.pow_const _),
      fun r hr => div_pos (hp r hr) (sq_pos_of_pos hr.1),rep,?_⟩
    by_contra hn
    exact one_ne_zero (normalized.symm.trans (integral_undef hn))

end UV.OpticalCurrentCone
