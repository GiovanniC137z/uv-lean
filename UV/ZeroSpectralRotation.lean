import UV.ZeroSpinBasis

/-! A unitary matrix at each Fourier momentum acts unitarily
on the entire physical spinor space. There is no uniform bound
on the bare linear Dirac symbol required here. -/

noncomputable section
open MeasureTheory Submodule UV.SectorPlane UV.RelativeSoft UV.HeatLinkMarks
open UV.CellSpectrum Matrix
open scoped ComplexInnerProductSpace ComplexConjugate Matrix.Norms.L2Operator
namespace UV.RelativeSpectrum

set_option maxHeartbeats 1200000

variable {H I : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  (d : HilbertBasis (Fin 4 × I) ℂ H)

def vector (k : I) (v : Fin 4 → ℂ) : H := ∑ j, v j • d (j,k)

theorem vector_pair (k : I) (v w : Fin 4 → ℂ) :
    ⟪vector d k v, vector d k w⟫ = star v ⬝ᵥ w := by
  classical
  simp [vector,sum_inner,inner_sum,inner_smul_left,inner_smul_right,
    orthonormal_iff_ite.mp d.orthonormal,dotProduct,mul_comm]

theorem vector_norm (k : I) (v : Fin 4 → ℂ) :
    ‖vector d k v‖^2 = ∑ i, ‖v i‖^2 := by
  have h : (⟪vector d k v,vector d k v⟫).re = ‖vector d k v‖^2 :=
    inner_self_eq_norm_sq (𝕜:=ℂ) _
  rw [←h,vector_pair]
  simp [dotProduct,Complex.sq_norm,Complex.normSq_apply,Complex.mul_re,Complex.re_sum]

variable (M : I → Matrix (Fin 4) (Fin 4) ℂ)
  (hM : ∀ k, (M k)ᴴ * M k = 1)

def rotated (j : Fin 4 × I) := vector d j.2 (fun i => M j.2 i j.1)

theorem rotated_column (k : I) (i j : Fin 4) :
    ⟪d (i,k),rotated d M (j,k)⟫ = M k i j := by
  classical
  simp [rotated,vector,inner_sum,inner_smul_right,orthonormal_iff_ite.mp d.orthonormal]

include hM

theorem rotated_orthonormal : Orthonormal ℂ (rotated d M) := by
  classical
  rw [orthonormal_iff_ite]
  rintro ⟨i,k⟩ ⟨j,l⟩
  by_cases h : k = l
  · subst l
    rw [rotated,rotated,vector_pair]
    simpa [Matrix.mul_apply,Matrix.one_apply,dotProduct] using
      congrArg (fun A => A i j) (hM k)
  · simp [rotated,vector,sum_inner,inner_sum,inner_smul_left,inner_smul_right,
      h,orthonormal_iff_ite.mp d.orthonormal]

theorem rotated_complete : (span ℂ (Set.range (rotated d M)))ᗮ = ⊥ := by
  classical
  rw [eq_bot_iff]
  intro v hv
  change v = 0
  apply d.repr.injective
  ext ⟨i,k⟩ : 2
  let w := fun a => ⟪d (a,k),v⟫
  have h : (M k)ᴴ *ᵥ w = 0 := by
    funext j
    have he : ⟪rotated d M (j,k),v⟫ = 0 :=
      hv _ (subset_span (Set.mem_range_self _))
    simpa [rotated,vector,sum_inner,inner_smul_left,mulVec,dotProduct,w] using he
  have hz : w = 0 := by
    have h' := congrArg (fun q => M k *ᵥ q) h
    simpa only [mulVec_mulVec,Matrix.mul_eq_one_comm.mp (hM k),one_mulVec,mulVec_zero] using h'
  rw [HilbertBasis.repr_apply_apply,HilbertBasis.repr_apply_apply,inner_zero_right]
  exact congrFun hz i

variable [CompleteSpace H]

def rotation : H ≃ₗᵢ[ℂ] H :=
  d.repr.trans (HilbertBasis.mkOfOrthogonalEqBot
    (rotated_orthonormal d M hM) (rotated_complete d M hM)).repr.symm

theorem rotation_basis (j : Fin 4 × I) :
    rotation d M hM (d j) = rotated d M j := by
  classical
  rw [rotation,LinearIsometryEquiv.trans_apply,HilbertBasis.repr_self,HilbertBasis.repr_symm_single]
  exact congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot
    (rotated_orthonormal d M hM) (rotated_complete d M hM)) j

theorem rotation_vector (k : I) (v : Fin 4 → ℂ) :
    rotation d M hM (vector d k v) = vector d k (M k *ᵥ v) := by
  rw [vector,map_sum]
  simp_rw [map_smul,rotation_basis,rotated,vector,Finset.smul_sum,smul_smul,mulVec,dotProduct,
    Finset.sum_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  exact Finset.sum_congr rfl fun j _ => by rw [mul_comm]

end UV.RelativeSpectrum