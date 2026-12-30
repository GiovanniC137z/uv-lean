import UV.OpticalEndpointOrderedBasis

/-! The isonormal field is a linear isometry. This identifies the actual matrix of second moments of any finitely many signals. -/

noncomputable section
open Real Set Filter MeasureTheory
open scoped ENNReal Topology RealInnerProductSpace
namespace UV.NormalCovariance

open UV.SlabPhoton UV.SlabPhoton.Vacuum UV.OpticalMoment.SlabOrder
variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℝ K]
  {I : Type} (b : HilbertBasis I ℝ K)

def realise : K →ₗᵢ[ℝ] Lp ℝ 2 (white I) where
  toFun := fieldVar b
  map_add' x y := by simpa using field_linear b x y 1
  map_smul' a x := by simpa [field_zero] using field_linear b x 0 a
  norm_map' x := by
    have he : ‖fieldVar b x‖^2=‖x‖^2 :=
      (isonormal_sq (MeasurePreserving.id (white I)) _ (coord_sq b x).summable).trans (coord_sq b x).tsum_eq
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp he

theorem second (x y : K) :
    (∫ ω,realise b x ω * realise b y ω ∂white I)=⟪x,y⟫ := by
  rw [← (realise b).inner_map_map x y,L2.inner_def]
  apply integral_congr_ae
  exact Eventually.of_forall fun ω => by simp [RCLike.inner_apply,mul_comm]

theorem joint [Countable I] {J : Type} (s : Finset J) (u : J → K) (c : J → ℝ) (a : ℝ) :
    (∫ ω,character (a*(∑ i ∈ s,c i • realise b (u i)) ω) ∂white I)=
      Complex.exp ((-(a^2*‖∑ i ∈ s,c i • u i‖^2)/2:ℝ):ℂ) := by
  have ht := field_character b (∑ i ∈ s,c i • u i) a
  rw [field_sum] at ht
  exact ht

end UV.NormalCovariance
