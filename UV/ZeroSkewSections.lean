import UV.ZeroHeatNuclear
import UV.WilsonChargeGalerkin

/-! An operator bound on each Galerkin inverse. It is independent
of the shape of the cutoff and it holds at every real charge. -/

noncomputable section
open UV.SectorPlane UV.HeatLinkMarks UV.WilsonCharge Matrix Filter
open scoped ComplexInnerProductSpace ComplexConjugate Matrix.Norms.L2Operator Topology
namespace UV.CellSpectrum

open private cut_adjoint from UV.WilsonChargeGalerkin

theorem shifted_matrix {K : Type} [Fintype K] [DecidableEq K] (A : Matrix K K ℂ)
    (ha : Aᴴ = -A) : IsUnit (1+A) ∧ ‖(1+A)⁻¹‖ ≤ 1 := by
  let L := toEuclideanCLM (n:=K) (𝕜:=ℂ)
  have hs : (L A).adjoint = -L A := by
    change star (L A) = -L A
    rw [← map_star]
    change L Aᴴ = _
    rw [ha,map_neg]
  let R := massiveInverse zero_lt_one hs
  have he : L (1+A) = massShift 1 (L A) := by
    rw [map_add,map_one,massShift,Complex.ofReal_one,one_smul]
    rfl
  have hr : L (1+A) * R = 1 := by
    rw [he]
    exact ContinuousLinearMap.ext (fun v => (inverse_identities zero_lt_one hs v).2)
  have hl : R * L (1+A) = 1 := by
    rw [he]
    exact ContinuousLinearMap.ext (fun v => (inverse_identities zero_lt_one hs v).1)
  let u : (Matrix K K ℂ)ˣ :=
    ⟨1+A,L.symm R,L.injective (by
        change L ((1+A)*L.symm R) = L 1
        rw [map_mul,L.apply_symm_apply,map_one,hr]),
      L.injective (by
        change L (L.symm R*(1+A)) = L 1
        rw [map_mul,L.apply_symm_apply,map_one,hl])⟩
  have hu : IsUnit (1+A) := u.isUnit
  refine ⟨hu,?_⟩
  have hinv : L (1+A)⁻¹ = R := calc
    _ = L (1+A)⁻¹ * (L (1+A) * R) := by rw [hr,mul_one]
    _ = _ := by
      rw [← mul_assoc,← map_mul,nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp hu),map_one,one_mul]
  change ‖L (1+A)⁻¹‖ ≤ 1
  rw [hinv]
  simpa only [inv_one] using inverse_bound zero_lt_one hs

variable {I H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [DecidableEq I] (b : HilbertBasis I ℂ H) (s : Finset I)

omit [CompleteSpace H] in
theorem section_shift (T : H →L[ℂ] H) :
    schurSection b s (1+T) = 1 + schurSection b s T := by
  ext i j
  change ⟪b i,(1+T : H →L[ℂ] H) (b j)⟫ = (1 : Matrix s s ℂ) i j + ⟪b i,T (b j)⟫
  rw [ContinuousLinearMap.add_apply,ContinuousLinearMap.one_apply,inner_add_right,
    Matrix.one_apply,orthonormal_iff_ite.mp b.orthonormal]
  simp only [Subtype.val_inj]

theorem skew_sections {T : H →L[ℂ] H} (ht : T.adjoint = -T) :
    IsUnit (schurSection b s (1+T)) ∧ ‖(schurSection b s (1+T))⁻¹‖ ≤ 1 := by
  rw [section_shift]
  apply shifted_matrix
  rw [← cut_adjoint,ht]
  ext i j
  change ⟪b i,(-T) (b j)⟫ = -⟪b i,T (b j)⟫
  rw [ContinuousLinearMap.neg_apply,inner_neg_right]

variable {m : ℝ} {T : H →L[ℂ] H}

theorem scaled_skew (m : ℝ) (ht : T.adjoint = -T) :
    ((m:ℂ)⁻¹ • T).adjoint = -((m:ℂ)⁻¹ • T) := by
  apply ContinuousLinearMap.ext
  intro x
  apply ext_inner_right ℂ
  intro y
  rw [ContinuousLinearMap.adjoint_inner_left,ContinuousLinearMap.smul_apply,inner_smul_right,
    ← ContinuousLinearMap.adjoint_inner_left,ht]
  simp only [ContinuousLinearMap.neg_apply,ContinuousLinearMap.smul_apply,inner_neg_left,
    inner_smul_left,map_inv₀,Complex.conj_ofReal,mul_neg]

theorem scaled_right (hm : 0 < m) (ht : T.adjoint = -T) :
    (1+(m:ℂ)⁻¹ • T) * ((m:ℂ) • massiveInverse hm ht) = 1 := by
  have hn := Complex.ofReal_ne_zero.mpr hm.ne'
  apply ContinuousLinearMap.ext
  intro x
  have h := (inverse_identities hm ht x).2
  simp only [massShift,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.id_apply] at h
  simpa only [ContinuousLinearMap.mul_apply,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.one_apply,ContinuousLinearMap.smul_apply,map_smul,
    smul_add,smul_inv_smul₀ hn] using h

end UV.CellSpectrum