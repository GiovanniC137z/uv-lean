import UV.CirculationSum

/-! The reciprocal edge metric turns the incidence minor expansion into
the fundamental cycle polynomial. No assumption on complementary minors. -/
noncomputable section
open Matrix
open scoped Matrix
namespace UV.Circulation
variable {n : ℕ} {J : Type*} [Fintype J] [DecidableEq J]

theorem polynomial (s t : (Fin n ⊕ J) → Option (Fin n))
    (h : (groundedSupportGraph (s ∘ Sum.inl) (t ∘ Sum.inl)).IsTree)
    (w : (Fin n ⊕ J) → ℝ) (hw : ∀ i,0<w i) :
    let A := (groundedNetworkIncidence (s ∘ Sum.inl) (t ∘ Sum.inl))ᵀ
    let G := (groundedNetworkIncidence (s ∘ Sum.inr) (t ∘ Sum.inr))ᵀ
    let C := fromRows (-(A⁻¹*G)) (1 : Matrix J J ℝ)
    (Cᵀ * diagonal w * C).det=∑ T ∈ trees s t, ∏ i ∈ T.1ᶜ,w i := by
  intro A G C
  let M := diagonal (fun i => (w i)⁻¹)
  have hm : IsUnit M.det := by
    rw [show M=diagonal _ from rfl,det_diagonal]
    exact isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ => inv_ne_zero (hw i).ne')
  have hi : M⁻¹=diagonal w := by
    apply inv_eq_left_inv
    unfold M
    rw [diagonal_mul_diagonal]
    simp [fun i => (hw i).ne']
  have hb : fromCols A G=(groundedNetworkIncidence s t)ᵀ := by
    ext i j
    cases j <;> rfl
  have d : (Cᵀ*M⁻¹*C).det=(fromCols A G*M*(fromCols A G)ᵀ).det/M.det :=
    (fundamental _ _ h G M hm).2.2
  rw [hi,hb,transpose_transpose] at d
  exact d.trans (incidence_sum s t w hw)

end UV.Circulation
