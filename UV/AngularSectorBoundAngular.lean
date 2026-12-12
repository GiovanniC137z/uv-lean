import UV.AngularSectorBoundInverse

/-! Extract the operator hypotheses from the normalized angular data.
B denotes H^(-1/2), so B²J = J/h is the bounded inverse form of HJ = hJ.
The unit direction n belongs to the fixed Euclidean sector plane E. -/
noncomputable section
open ContinuousLinearMap
open scoped InnerProductSpace
namespace UV.SectorPlane.Angular
variable {H S : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup S] [InnerProductSpace ℂ S] [CompleteSpace S]
  {m h : ℝ} {B : H →L[ℂ] H}

theorem endpoint_normalization (hB : IsSelfAdjoint B) {J : S →L[ℂ] H}
    (hJ : J.adjoint.comp J = ((1:ℂ)/2) • 1)
    (hBJ : ∀ x, B (B (J x)) = ((h:ℂ)⁻¹) • J x) :
    (B.comp J).adjoint.comp (B.comp J) = (((1/(2*h):ℝ):ℂ)) • 1 := by
  have hb : B.adjoint = B := hB
  ext x
  have he : J.adjoint (J x) = ((1:ℂ)/2) • x := DFunLike.congr_fun hJ x
  simp only [adjoint_comp, comp_apply, hb, hBJ,map_smul, he,smul_apply,one_apply,smul_smul]
  push_cast
  rw [one_div,one_div,mul_inv,mul_comm]

theorem directional_data {E : Type*} [NormedAddCommGroup E]
    (V : E → H →L[ℂ] H) (hv : ∀ v, IsSelfAdjoint (V v)) (hv' : ∀ v, ‖V v‖ ≤ ‖v‖)
    (n : Metric.sphere (0:E) 1) (hB : IsSelfAdjoint B) (hb : ‖B‖^2 ≤ 1/m) :
    IsSelfAdjoint (B*V n*B) ∧ ‖B*V n*B‖ ≤ 1/m := by
  have hn : ‖V n‖ ≤ 1 := (hv' _).trans_eq (mem_sphere_zero_iff_norm.mp n.property)
  constructor
  · show star (B*V n*B) = B*V n*B
    rw [star_mul, star_mul, hB, (hv n), mul_assoc]
  calc
    _ ≤ ‖B*V n‖ * ‖B‖ := norm_mul_le _ _
    _ ≤ (‖B‖ * ‖V n‖) * ‖B‖ :=
      mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
    _ ≤ ‖B‖ ^ 2 := by
      rw [sq]
      exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (norm_nonneg _) hn)
        (norm_nonneg _)
    _ ≤ 1/m := hb

/-- Real and sector estimates for one and the same angular endpoint.
The outer factor is the actual inverse-half-Hamiltonian times J. -/
theorem angular_endpoint_bounds {E : Type*} [NormedAddCommGroup E]
    (V : E → H →L[ℂ] H) (hv : ∀ v, IsSelfAdjoint (V v)) (hv' : ∀ v, ‖V v‖ ≤ ‖v‖)
    (n : Metric.sphere (0:E) 1) (hB : IsSelfAdjoint B) (hb : ‖B‖^2 ≤ 1/m)
    (hm : 0 < m) {J : S →L[ℂ] H} (hJ : J.adjoint.comp J = ((1:ℂ)/2) • 1)
    (hBJ : ∀ x, B (B (J x)) = ((h:ℂ)⁻¹) • J x) :
    let F := compressed (B*V n*B) (directional_data V hv hv' n hB hb).1 (B.comp J)
    let A := 1/(2*h)
    (∀ (r : ℝ) (x : S), A/(1+(|r|/m)^2) * ‖x‖^2 ≤
      (inner ℂ x (F r (real_ok r) x)).re) ∧
    (∀ (z : ℂ) (hz : 0 < z.re) (x : S), A*z.re/(1+‖z‖/m)^2 * ‖x‖^2 ≤
      (z * inner ℂ x (F z (.inr hz.ne') x)).re) := by
  have hT := endpoint_normalization hB hJ hBJ
  obtain ⟨hC,hc⟩ := directional_data V hv hv' n hB hb
  exact ⟨real_bound hm hC hc hT, fun _ hz => sector_bound hm hC hc hT hz⟩

end UV.SectorPlane.Angular
