import UV.ExpandedFredholmAnalyticOperator

/-! Nonvanishing of the actual ordinary nuclear Fredholm determinant from
a bounded right inverse of the actual represented operator.

The proof uses finite matrix products and a vanishing nuclear remainder.
It does not assume determinant nonvanishing, a logarithmic expansion, or
any restriction on the total nuclear norm-product sum.
-/

noncomputable section
open Filter Matrix
open scoped Topology InnerProductSpace

namespace UV.ExpandedFredholm

variable {I H : Type*} [DecidableEq I]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
/-- The finite matrix identity underlying nonvanishing. The error is a
bounded image of the omitted nuclear tail. -/
theorem nuclear_section_inverse_product (v u : I → H) (R : H →L[ℂ] H)
    (hR : Function.RightInverse R (fun x => x - nuclearOperator v u x))
    (s : Finset I) :
    nuclearSectionMatrix v u s * nuclearSectionMatrix v (fun i => -R (u i)) s =
      nuclearSectionMatrix v
        (fun i => ((nuclearCut v u s - nuclearOperator v u).comp R) (u i)) s := by
  let A : Matrix s s ℂ := fun i j => inner ℂ (v i) (u j)
  let B : Matrix s s ℂ := fun i j => inner ℂ (v i) (R (u j))
  let C : Matrix s s ℂ := fun i j => inner ℂ (v i) (nuclearCut v u s (R (u j)))
  have hAB : A * B = C := by
    ext i j
    simp only [A, B, C, Matrix.mul_apply, nuclear_cut_apply, inner_sum, inner_smul_right]
    rw [← Finset.sum_coe_sort s]
    exact Finset.sum_congr rfl (fun k _ => mul_comm _ _)
  have hM : nuclearSectionMatrix v u s = 1 - A := rfl
  have hN : nuclearSectionMatrix v (fun i => -R (u i)) s = 1 + B := by
    ext i j
    simp only [nuclearSectionMatrix, Matrix.sub_apply, Matrix.add_apply,
      Matrix.of_apply, inner_neg_right, sub_neg_eq_add, B]
  rw [hM, hN, sub_mul, one_mul, mul_add, mul_one, hAB]
  ext i j
  simp only [Matrix.sub_apply, Matrix.add_apply, nuclearSectionMatrix,
    Matrix.of_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.sub_apply,
    inner_sub_right, A, B, C]
  have h := congrArg (fun x => inner ℂ (v i) x) (hR (u j))
  simp only [inner_sub_right] at h
  rw [← h]
  ring

/-- The product of the original finite determinant and a uniformly
bounded inverse-correction determinant converges to one. -/
theorem nuclear_section_inverse_product_tendsto (v u : I → H)
    (hs : Summable (fun i => ‖v i‖ * ‖u i‖)) (R : H →L[ℂ] H)
    (hR : Function.RightInverse R (fun x => x - nuclearOperator v u x)) :
    Tendsto (fun s : Finset I =>
      (nuclearSectionMatrix v u s).det *
        (nuclearSectionMatrix v (fun i => -R (u i)) s).det) atTop (𝓝 1) := by
  let B : Finset I → H →L[ℂ] H :=
    fun s => (nuclearCut v u s - nuclearOperator v u).comp R
  have hconst : Tendsto (fun _ : Finset I => nuclearOperator v u) atTop
      (𝓝 (nuclearOperator v u)) := tendsto_const_nhds
  have hBn : Tendsto (fun s => ‖B s‖) atTop (𝓝 0) := by
    change Tendsto (fun s => ‖(nuclearCut v u s - nuclearOperator v u) * R‖)
      atTop (𝓝 0)
    simpa only [sub_self, zero_mul, norm_zero] using
      (((nuclear_cut_tendsto v u hs).sub hconst).mul_const R).norm
  have he : Tendsto
      (fun s => Real.exp (‖B s‖ * (∑' i, ‖v i‖ * ‖u i‖)) - 1) atTop (𝓝 0) := by
    simpa only [zero_mul, Real.exp_zero, sub_self] using
      ((Real.continuous_exp.tendsto _).comp
        (hBn.mul_const (∑' i, ‖v i‖ * ‖u i‖))).sub_const (1 : ℝ)
  have herr : Tendsto
      (fun s => (nuclearSectionMatrix v (fun i => B s (u i)) s).det) atTop (𝓝 1) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    exact squeeze_zero (fun _ => norm_nonneg _)
      (fun s => nuclear_section_map_sub_one_le (B s) v u hs s) he
  convert herr using 1
  ext s
  rw [← Matrix.det_mul, nuclear_section_inverse_product v u R hR s]

/-- Passing both finite determinants to their actual nuclear limits gives
an exact inverse-determinant identity. -/
theorem nuclear_det_right_inverse_product (v u : I → H)
    (hs : Summable (fun i => ‖v i‖ * ‖u i‖)) (R : H →L[ℂ] H)
    (hR : Function.RightInverse R (fun x => x - nuclearOperator v u x)) :
    SectorPlane.schurNuclearDet v u *
      SectorPlane.schurNuclearDet v (fun i => -R (u i)) = 1 := by
  have hsR : Summable (fun i => ‖v i‖ * ‖-R (u i)‖) := by
    simpa only [ContinuousLinearMap.neg_apply] using nuclear_map_summable (-R) v u hs
  exact tendsto_nhds_unique
    ((nuclear_section_tendsto v u hs).mul
      (nuclear_section_tendsto v (fun i => -R (u i)) hsR))
    (nuclear_section_inverse_product_tendsto v u hs R hR)

/-- An ordinary nuclear Fredholm determinant cannot vanish when the
represented identity-minus-operator has a bounded right inverse. -/
theorem nuclear_det_ne_zero_of_right_inverse (v u : I → H)
    (hs : Summable (fun i => ‖v i‖ * ‖u i‖)) (R : H →L[ℂ] H)
    (hR : Function.RightInverse R (fun x => x - nuclearOperator v u x)) :
    SectorPlane.schurNuclearDet v u ≠ 0 := by
  intro hzero
  have h := nuclear_det_right_inverse_product v u hs R hR
  rw [hzero, zero_mul] at h
  exact zero_ne_one h

/-- In particular, invertibility in the Banach algebra of bounded
operators implies nonvanishing of the actual ordinary determinant. -/
theorem nuclear_det_ne_zero_of_isUnit (v u : I → H)
    (hs : Summable (fun i => ‖v i‖ * ‖u i‖))
    (hInv : IsUnit (1 - nuclearOperator v u)) :
    SectorPlane.schurNuclearDet v u ≠ 0 := by
  obtain ⟨w, hw⟩ := hInv
  apply nuclear_det_ne_zero_of_right_inverse v u hs (↑(w⁻¹) : H →L[ℂ] H)
  intro x
  change ((1 - nuclearOperator v u) * (↑(w⁻¹) : H →L[ℂ] H)) x = x
  rw [← hw, w.mul_inv]
  rfl

end UV.ExpandedFredholm
