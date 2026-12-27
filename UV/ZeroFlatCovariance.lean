import UV.ZeroIndependentBlock

/-! Physical transverse Maxwell coefficients. The free covariance
is calculated before applying harmonic extension to the interaction.
The zero mode is excluded by construction. -/

noncomputable section
open MeasureTheory Real Set Filter UV.SectorPlane UV.NextCurvatureLaw UV.HeatLinkMarks UV.HeatLinkGround
open UV.ResumeCurvatureSmooth UV.ExtendCurvaturePotential UV.FurtherCurvatureShell UV.ResumeCurvatureRawBounds
open UV.RevisionCurvatureDeterminant (latticeFrequency)
open UV.ContinueCurvatureModes UV.HeatLinkMaxwell
open scoped Topology Classical ContDiff RealInnerProductSpace
namespace UV.RelativeSoft.FlatPhoton
attribute [local instance] Measure.Subtype.measureSpace
local notation "V" => OSFourSpace
variable (D : ChordFrame)

open ProbabilityTheory UV.ContinueCurvatureGaussian

open private coord_power_integrable coord_integral baseCoord_pair_integrable
  from UV.AdvanceCurvatureWick

variable (k l : MeanZeroMode) (u v : UnitVector V)

theorem raw_meas : Measurable (raw D k u) := by
  unfold raw compressedGaussianPhoton
  fun_prop

theorem raw_centered : Integrable (raw D k u) (commonGaussian 4) ∧
    (∫ X, raw D k u X ∂commonGaussian 4) = 0 := by
  have hi (i : ModeSlot 4) : Integrable (fun X => X i) (commonGaussian 4) := by
    simpa only [pow_one] using coord_power_integrable i 1
  have hz (i : ModeSlot 4) : (∫ X, X i ∂commonGaussian 4) = 0 := by
    rw [coord_integral i (fun x => x) measurable_id,sourceGaussianBase_eq_gaussianReal,
      integral_id_gaussianReal]
  unfold raw compressedGaussianPhoton
  constructor
  · exact integrable_finset_sum _ fun i _ => (hi (slot k i)).const_mul _
  rw [integral_finset_sum _ (fun i _ => (hi (slot k i)).const_mul _)]
  simp only [integral_const_mul,hz,mul_zero,Finset.sum_const_zero]

theorem raw_pair_integrable : Integrable (fun X => raw D k u X * raw D l v X)
    (commonGaussian 4) := by
  let a := fun j => sqrt 2*compressedMaxwellWeight (fun _ => 1) (D.mom k) u j
  let b := fun j => sqrt 2*compressedMaxwellWeight (fun _ => 1) (D.mom l) v j
  let f := fun (i j : Fin 4) (X : Sample) => (a i*b j)*(X (slot k i)*X (slot l j))
  have h (X : Sample) : raw D k u X * raw D l v X = ∑ i, ∑ j, f i j X := by
    simp only [raw,compressedGaussianPhoton,Fintype.sum_mul_sum]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    dsimp only [f,a,b]; ring
  simp_rw [h]
  exact integrable_finset_sum _ fun i _ => integrable_finset_sum _ fun j _ =>
    (baseCoord_pair_integrable (slot k i) (slot l j)).const_mul _

theorem raw_mask (S : Finset MeanZeroMode) (hk : k ∈ S) (X : Sample) :
    raw D k u (mask (blocks S) X) = raw D k u X := by
  simp [raw,compressedGaussianPhoton,slot,mask,blocks,hk]

theorem raw_separate (hne : k ≠ l) :
    (∫ X, raw D k u X * raw D l v X ∂commonGaussian 4) = 0 := by
  have h (X : Sample) : raw D l v (remove {k} X) = raw D l v X := by
    simp [raw,compressedGaussianPhoton,slot,remove,mask,blocks,hne.symm]
  have he := independent_average {k} (raw_meas D k u) (raw_meas D l v)
    (raw_mask D k u _ (Finset.mem_singleton_self k)) (raw_centered D k u).2
  simpa only [h] using he

theorem raw_transverse (hu : ⟪D.mom k,u.val⟫ = 0) :
    (∫ X, raw D k u X ^ 2 ∂commonGaussian 4) = (‖D.mom k‖^2)⁻¹ := by
  have hp : u.val ∈ (ℝ ∙ D.mom k)ᗮ := Submodule.mem_orthogonal_singleton_iff_inner_right.mpr hu
  have he : wilsonTransverseEntry u u (D.mom k) = 1 := by
    rw [wilsonTransverseEntry,Submodule.starProjection_eq_self_iff.mpr hp,
      real_inner_self_eq_norm_sq,u.property]
    norm_num
  simp_rw [sq, raw,compressed_gaussian_photon_covariance (slot k)
    (fun _ _ h => congrArg (fun i : ModeSlot 4 => i.2.2) h)]
  simp [WilsonPhotonPolarizations.maxwell,wilsonPhotonDensity,he,sq]

end UV.RelativeSoft.FlatPhoton