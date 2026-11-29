import UV.HeatLinkMaxwellField

/-! Transversality and all signed-mode covariances of the same
harmonic Maxwell sample. The constant torus mode vanishes. -/

noncomputable section
open MeasureTheory Real Set UV.SectorPlane UV.NextCurvatureLaw UV.ResumeCurvatureSmooth
open UV.ExtendCurvaturePotential UV.ContinueCurvatureModes
open UV.RevisionCurvatureDeterminant (latticeFrequency)
open scoped RealInnerProductSpace
namespace UV.HeatLinkMaxwell

def boundaryVector (k : MeanZeroMode) (X : Sample) : OSFourSpace :=
  (sqrt 2/‖phaseVector k‖) • (ℝ ∙ phaseVector k)ᗮ.starProjection (WithLp.toLp 2 (fun a => X (slot k a)))

theorem transverse_mode (k : MeanZeroMode) (X : Sample) : ⟪phaseVector k,boundaryVector k X⟫=0 := by
  let L := ℝ ∙ phaseVector k
  have hp : phaseVector k∈L := Submodule.mem_span_singleton_self _
  have h := Lᗮ.starProjection_apply_mem (WithLp.toLp 2 (fun a => X (slot k a)))
  rw [boundaryVector,inner_smul_right]
  rw [show ⟪phaseVector k, Lᗮ.starProjection (WithLp.toLp 2 (fun a => X (slot k a)))⟫ = 0 from h _ hp,mul_zero]

theorem polarization_mode (k : MeanZeroMode) (u : UnitVector OSFourSpace) (X : Sample) :
    rawCoefficient k u X = ⟪u.val,boundaryVector k X⟫ := by
  rw [boundaryVector,inner_smul_right,←Submodule.inner_starProjection_left_eq_right]
  simp only [rawCoefficient,compressedGaussianPhoton,compressedMaxwellWeight,norm_one,
    PiLp.inner_apply,RCLike.inner_apply,conj_trivial,PiLp.toLp_apply,Finset.mul_sum]
  apply Finset.sum_congr rfl; intro a _
  ring

private theorem raw_different {k l : MeanZeroMode} (hne : k≠l) (u v : UnitVector OSFourSpace) :
    (∫ X, rawCoefficient k u X*rawCoefficient l v X ∂commonGaussian 4)=0 := by
  let a := fun j => sqrt 2*compressedMaxwellWeight (fun _ => 1) (phaseVector k) u j
  let b := fun j => sqrt 2*compressedMaxwellWeight (fun _ => 1) (phaseVector l) v j
  let f := fun (i j : Fin 4) (X : Sample) => (a i*b j)*(X (slot k i)*X (slot l j))
  have hi (i j) : Integrable (f i j) (commonGaussian 4) := by
    have h := (VerifyCurvaturePairings.coordinate_list_wick [slot k i,slot l j] 1 (by simp)).1
    simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one] at h
    exact h.const_mul _
  have h (X : Sample) : rawCoefficient k u X*rawCoefficient l v X=∑ i, ∑ j, f i j X := by
    simp only [rawCoefficient,compressedGaussianPhoton,Fintype.sum_mul_sum]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    dsimp only [f,a,b]; ring
  have hzero (i j) : (∫ X, f i j X ∂commonGaussian 4)=0 := by
    have hkl : slot k i≠slot l j := fun h => hne (congrArg (fun s : ModeSlot 4 => s.1) h)
    rw [show (∫ X, f i j X ∂commonGaussian 4)=(a i*b j)*∫ X, X (slot k i)*X (slot l j) ∂commonGaussian 4 from integral_const_mul ..,
      AdvanceCurvatureWick.baseCoord_pair_integral,if_neg hkl,mul_zero]
  simp_rw [h]
  rw [integral_finset_sum _ (fun i _ => integrable_finset_sum _ fun j _ => hi i j)]
  simp_rw [integral_finset_sum _ (fun j _ => hi _ j),hzero,Finset.sum_const_zero]

theorem harmonic_pair (r s : ℝ) (hr : 0<r) (hs : 0<s) (k l : MeanZeroMode) (u v : UnitVector OSFourSpace) :
    (∫ X, fourierHaarReadout k (component r u X)*fourierHaarReadout l (component s v X) ∂commonGaussian 4) =
      if k=l then exp (-(r+s)*latticeFrequency k)*(WilsonPhotonPolarizations.mk u v).maxwell (fun _ => 1) (phaseVector k)
      else 0 := by
  classical
  simp_rw [component_mode hr,component_mode hs]
  let a := exp (-r*latticeFrequency k)*exp (-s*latticeFrequency l)
  have h : (fun X => readCoefficient r k u X*readCoefficient s l v X) =ᵐ[commonGaussian 4]
      (fun X => a*(rawCoefficient k u X*rawCoefficient l v X)) := by
    filter_upwards [regular_ae] with X hX
    simp only [readCoefficient,sample,if_pos hX,a]; ring
  rw [integral_congr_ae h,integral_const_mul]
  by_cases he : k=l
  · subst l; rw [if_pos rfl,raw_covariance]
    congr 1; dsimp [a]; rw [←exp_add]; congr 1; ring
  · rw [if_neg he,raw_different he,mul_zero]

private theorem mode_mean (k : MeanZeroMode) : (∫ x, realTorusMode k x ∂normalizedTorusVolume)=0 := by
  have hi (l) : Integrable (fun x => torusCharacter l x) normalizedTorusVolume :=
    (BoundedContinuousFunction.mkOfCompact (torusCharacter l)).integrable _
  unfold realTorusMode
  split
  · simp only [ContinuousMap.smul_apply,ContinuousMap.comp_apply,ContinuousMap.coe_mk,smul_eq_mul,integral_const_mul]
    change sqrt 2*(∫ x, RCLike.re (torusCharacter k.1 x) ∂normalizedTorusVolume)=0
    rw [integral_re (hi k.1),torus_character_integral,if_neg k.property]; simp
  · simp only [ContinuousMap.smul_apply,ContinuousMap.comp_apply,ContinuousMap.coe_mk,smul_eq_mul,integral_const_mul]
    change sqrt 2*(∫ x, RCLike.im (torusCharacter (-k.1) x) ∂normalizedTorusVolume)=0
    rw [integral_im (hi (-k.1)),torus_character_integral,if_neg (neg_ne_zero.mpr k.property)]; simp

theorem component_mean_zero {r : ℝ} (hr : 0<r) (u : UnitVector OSFourSpace) (X : Sample) :
    (∫ x, component r u X x ∂normalizedTorusVolume)=0 := by
  have h (x : Torus) : component r u X x=∑' k, term r u X k x :=
    (ContinuousMap.evalCLM ℝ x).map_tsum (term_summable hr u X).of_norm
  have hi (k) : Integrable (fun x => term r u X k x) normalizedTorusVolume :=
    (BoundedContinuousFunction.mkOfCompact (term r u X k)).integrable _
  have hb : Summable (fun k => ∫ x, ‖term r u X k x‖ ∂normalizedTorusVolume) :=
    (term_summable hr u X).of_nonneg_of_le (fun _ => integral_nonneg (fun _ => norm_nonneg _)) fun k => by
      simpa only [integral_const,measureReal_univ_eq_one,one_smul] using
        integral_mono (hi k).norm (integrable_const (μ := normalizedTorusVolume) ‖term r u X k‖)
          (fun x => ContinuousMap.norm_coe_le_norm (term r u X k) x)
  simp_rw [h]
  rw [←(hasSum_integral_of_summable_integral_norm hi hb).tsum_eq]
  simp [term,integral_const_mul,mode_mean]

end UV.HeatLinkMaxwell
