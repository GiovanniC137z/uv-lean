import UV.ContinueOrderedTorusTree
import UV.GlobalConvergence
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Distribution.FourierSchwartz

/-! Integration over relative vertex positions imposes the tree momentum
balances. The identity acts on Schwartz packets, uses angular momenta,
and accounts for four coordinates per ungrounded vertex. -/

noncomputable section

open MeasureTheory Real Matrix
open scoped SchwartzMap FourierTransform RealInnerProductSpace

namespace UV.SectorPlane

abbrev RelativeVertexSpace (n : ℕ) := EuclideanSpace ℝ (Fin n × Fin 4)

/-- In each sector-plane chart the oriented incidence acts identically
on the carrier coordinate and the three spatial coordinates. -/
def relativeVertexIncidence {n : ℕ} (src dst : Fin n → Option (Fin n)) :
    RelativeVertexSpace n →L[ℝ] RelativeVertexSpace n :=
  Matrix.toEuclideanCLM (n := Fin n × Fin 4) (𝕜 := ℝ) ((UV.groundedNetworkIncidence src dst).kronecker
    (1 : Matrix (Fin 4) (Fin 4) ℝ))

theorem relative_vertex_incidence_det {n : ℕ} (src dst : Fin n → Option (Fin n))
    (h : (UV.groundedSupportGraph src dst).IsTree) : (relativeVertexIncidence src dst).det = 1 := by
  have hi := (UV.grounded_incidence_injective_iff_tree src dst (by simp [Nat.card_eq_fintype_card])).mpr h
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp (Matrix.mulVec_injective_iff_isUnit.mp hi)
  have hs := UV.grounded_incidence_det_sq src dst
  simp only [Matrix.det_transpose,pow_ne_zero _ hdet.ne_zero,false_or] at hs
  change LinearMap.det (Matrix.toEuclideanLin ((UV.groundedNetworkIncidence src dst).kronecker (1 : Matrix (Fin 4) (Fin 4) ℝ))) = (1 : ℝ)
  rw [Matrix.toEuclideanLin_eq_toLin,LinearMap.det_toLin,UV.four_dimensional_routing_det]
  calc
    _ = ((UV.groundedNetworkIncidence src dst).det ^ 2)^2 := by ring
    _ = 1 := by rw [hs,one_pow]

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- The sign is the one pairing a test function of angular momenta with
the positive external plane wave at the relative vertex positions. -/
def vertexPacketTransform (f : V → ℂ) (y : V) : ℂ :=
  ∫ k, Complex.exp ((-(⟪k,y⟫ : ℝ) : ℂ) * Complex.I) * f k

theorem vertex_packet_fourier (f : V → ℂ) (p : V) :
    𝓕 f p = vertexPacketTransform f ((2*π) • p) := by
  rw [Real.fourierIntegral_eq', vertexPacketTransform]
  congr 1
  funext k
  simp only [real_inner_smul_right,smul_eq_mul,Complex.ofReal_mul,Complex.ofReal_neg]
  congr 2
  push_cast
  ring

theorem vertex_packet_inversion (f : 𝓢(V,ℂ)) (k : V) :
    ((2*π)^Module.finrank ℝ V)⁻¹ •
      (∫ y, Complex.exp ((⟪y,k⟫ : ℝ) * Complex.I) * vertexPacketTransform f y) = f k := by
  have h := f.integrable.fourier_inversion (SchwartzMap.fourierTransformCLM ℂ f).integrable
    (f.continuous.continuousAt (x := k))
  rw [Real.fourierIntegralInv_eq'] at h
  let F := fun y : V => Complex.exp ((⟪y,k⟫ : ℝ) * Complex.I) * vertexPacketTransform f y
  have he : (fun p : V => Complex.exp ((↑(2*π*⟪p,k⟫) : ℂ) * Complex.I) • 𝓕 f p) =
      fun p => F ((2*π) • p) := by
    funext p
    simp only [F, real_inner_smul_left, smul_eq_mul, vertex_packet_fourier]
  rw [he, Measure.integral_comp_smul_of_nonneg volume F (2*π) (hR := by positivity)] at h
  exact h

private theorem vertex_incidence_preserving {L : V →L[ℝ] V} (hd : L.det = 1) :
    MeasurePreserving L volume volume := by
  refine ⟨L.continuous.measurable,?_⟩
  change Measure.map L.toLinearMap volume = volume
  rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume (by rw [show LinearMap.det L.toLinearMap = 1 from hd]; norm_num)]
  simp [show LinearMap.det L.toLinearMap = 1 from hd]

/-- After fixing the independent chord transfers, let b be the injection
remaining at the ungrounded vertices. A test packet is evaluated at the
unique tree flow. This proves the momentum delta and its Jacobian with
one spacetime origin removed. -/
theorem relative_vertex_fourier_delta {n : ℕ} (src dst : Fin n → Option (Fin n))
    (h : (UV.groundedSupportGraph src dst).IsTree) (b : RelativeVertexSpace n)
    (f : 𝓢(RelativeVertexSpace n,ℂ)) :
    ∃! k : RelativeVertexSpace n, (relativeVertexIncidence src dst).adjoint k = b ∧
      ((2*π)^(4*n))⁻¹ • (∫ y, Complex.exp ((⟪y,b⟫ : ℝ) * Complex.I) *
        vertexPacketTransform f (relativeVertexIncidence src dst y)) = f k := by
  let L := relativeVertexIncidence src dst
  have hd : L.det = 1 := relative_vertex_incidence_det src dst h
  have hn : L.det ≠ 0 := hd.trans_ne one_ne_zero
  let e := L.toContinuousLinearEquivOfDetNeZero hn
  let J := (e.symm : RelativeVertexSpace n →L[ℝ] RelativeVertexSpace n)
  have hL : L.comp J = ContinuousLinearMap.id ℝ _ := ContinuousLinearMap.ext e.apply_symm_apply
  have hJ : J.comp L = ContinuousLinearMap.id ℝ _ := ContinuousLinearMap.ext e.symm_apply_apply
  have left : J.adjoint.comp L.adjoint = ContinuousLinearMap.id ℝ _ := by
    rw [←ContinuousLinearMap.adjoint_comp, hL, ContinuousLinearMap.adjoint_id]
  have right : L.adjoint.comp J.adjoint = ContinuousLinearMap.id ℝ _ := by
    rw [←ContinuousLinearMap.adjoint_comp, hJ, ContinuousLinearMap.adjoint_id]
  let k := J.adjoint b
  have hk : L.adjoint k = b := DFunLike.congr_fun right b
  refine ⟨k, ⟨hk,?_⟩,fun k' hk' => ?_⟩
  case refine_2 => exact (DFunLike.congr_fun left k').symm.trans (congrArg J.adjoint hk'.1)
  let F := fun y : RelativeVertexSpace n => Complex.exp ((⟪y,k⟫ : ℝ) * Complex.I) * vertexPacketTransform f y
  have he (y : RelativeVertexSpace n) : ⟪y,b⟫ = ⟪L y,k⟫ := by
    rw [←hk,L.adjoint_inner_right]
  simp_rw [he]
  change ((2*π)^(4*n))⁻¹ • (∫ y, F (L y)) = f k
  rw [(vertex_incidence_preserving hd).integral_comp e.toHomeomorph.measurableEmbedding F]
  simpa only [finrank_euclideanSpace,Fintype.card_prod,Fintype.card_fin,mul_comm n 4] using vertex_packet_inversion f k

end UV.SectorPlane
