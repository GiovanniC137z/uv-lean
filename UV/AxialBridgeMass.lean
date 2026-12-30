import UV.AxialBridgeOccupation
import UV.AxialHeatCusp
import UV.SelectionFinishMode

/-! Identify the bridge mass and the spectral heat sum used for the fixed-duration cusp. Both use the same Friedrichs inverse. -/

noncomputable section
open Real Set Filter MeasureTheory
open scoped ENNReal Topology InnerProductSpace
namespace UV.AxialBridge

open UV.OpticalPairVolume UV.NeutralTipCharge UV.OpticalCurrentCone UV.OpticalMoment.RadialCut
open UV.ContinueCollarHSIdentity (radialMeasure radial_measure_eq_open)
open UV.OpticalMoment (law)
open ProbabilityTheory
local notation "μ" => radialMeasure
local notation "J" => Ioo (0:ℝ) 1
local instance : IsFiniteMeasure radialMeasure := ⟨by simp [radialMeasure]⟩
attribute [local instance] lawProb
variable {r s h b t u T : ℝ}


open UV.SeamResummed UV.ChargedBridge UV.QuarticTrace UV.ExpandedRadialOperator
open private UV.SeamResummed.split_column UV.SeamResummed.heat_diff from UV.NeutralTipSlabVariation
open private UV.OpticalPairVolume.heatRow UV.OpticalPairVolume.heat_row_read from UV.NeutralTipHeatKernel
open private UV.ContinueCollarHSIdentity.radial_hilbert_basis_parseval
  UV.ContinueCollarHSIdentity.radial_l2_norm_sq_lintegral from UV.ContinueCollarHSIdentity

theorem same_evolution (ht : 0<t) (B : Channel 0) (i : B.index) :
    neutralFriedrichsHeat t (complexRadialBasis B.basis i) =
      UV.AxialGreen.psi t (B.eigenvalue i) • complexRadialBasis B.basis i := by
  let x := radialComplexLift (B.basis i)
  have he : complexNeutralGreen x=B.eigenvalue i • x := by
    rw [show x=radialComplexLift (B.basis i) from rfl,complex_neutral_green_lift,UV.SeamAngular.selection_green_eq]
    have he' : UV.ExpandedNeutralRadial.neutralGreenOperator (B.basis i)=B.eigenvalue i • B.basis i := by
      simpa only [shiftedGreen,dif_pos rfl] using B.eigenvector i
    rw [he',map_smul]
  have h := UV.SeamResummed.split_column complexNeutralGreen complex_neutral_green_isPositive.isSelfAdjoint
    (UV.SeamResummed.heat_diff t) (B.eigenvalue i) x
  rw [he,sub_self,map_zero,sub_eq_zero,inverseHeat_positive_energy (UV.AxialGreen.eigen_pos B i) ht] at h
  rw [complexRadialBasis_apply]
  change neutralFriedrichsHeat t x=UV.AxialGreen.psi t (B.eigenvalue i) • x
  simpa only [neutralFriedrichsHeat,UV.AxialGreen.psi,div_eq_mul_inv] using h

theorem spectral_mass (ht : 0<t) (B : Channel 0) :
    marginal t univ=ENNReal.ofReal (UV.AxialGreen.H t 0) := by
  letI := UV.AxialGreen.countable B
  let E := complexRadialBasis B.basis
  let V := neutralFriedrichsHeat (t/2)
  have he (i) : ‖V (E i)‖^2=UV.AxialGreen.psi t (B.eigenvalue i) := by
    have eq : V (E i)=UV.AxialGreen.psi (t/2) (B.eigenvalue i) • E i :=
      same_evolution (half_pos ht) B i
    rw [eq,norm_smul,E.orthonormal.norm_eq_one,mul_one,UV.AxialGreen.psi,
      Real.norm_of_nonneg (exp_pos _).le,sq,←exp_add,UV.AxialGreen.psi]
    ring_nf
  have hd : (∑' i, ‖V (E i)‖^2) = UV.AxialGreen.H t 0 :=
    ((UV.AxialGreen.heat_sum B ht).congr_fun he).tsum_eq
  rw [marginal_mass,←hd,ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _)
    ((UV.AxialGreen.heat_sum B ht).congr_fun he).summable]
  simp_rw [UV.ContinueCollarHSIdentity.radial_l2_norm_sq_lintegral]
  rw [←lintegral_tsum (fun i => ((Lp.aestronglyMeasurable (V (E i))).norm.aemeasurable.pow_const 2).ennreal_ofReal)]
  apply lintegral_congr_ae
  have h : ∀ᵐ r ∂μ,∀ i,V (E i) r=⟪UV.OpticalPairVolume.heatRow (t/2) r,E i⟫_ℂ :=
    ae_all_iff.mpr fun i => UV.OpticalPairVolume.heat_row_read _ _
  filter_upwards [h] with r hr
  simp_rw [hr]
  rw [UV.ContinueCollarHSIdentity.radial_hilbert_basis_parseval,diagonal_coe]

theorem loop_mass (ht : 0<t) :
    loops (half_pos ht) univ=ENNReal.ofReal (UV.AxialGreen.H t 0) := by
  have hp := half_pos ht
  have h := loop_marginal hp (left_mem_Icc.mpr (add_nonneg hp.le hp.le))
  have hm : Measurable (fun p : Duo (t/2) => path p 0) :=
    (path_m _).comp (measurable_id.prodMk measurable_const)
  rw [add_halves] at h
  have he := congrArg (fun ν => ν univ) h
  dsimp only at he
  rw [Measure.map_apply hm MeasurableSet.univ,preimage_univ] at he
  exact he.trans (spectral_mass ht (shiftBasis _))

end UV.AxialBridge
