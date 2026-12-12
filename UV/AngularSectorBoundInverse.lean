import UV.AngularSectorBoundForms

/-! Quantitative invertibility of the compressed finite spinor endpoint. -/
noncomputable section
open ContinuousLinearMap
open scoped InnerProductSpace
namespace UV.SectorPlane.Angular
variable {H S : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup S] [InnerProductSpace ℂ S] [CompleteSpace S] [FiniteDimensional ℂ S]
  {m A : ℝ} {C : H →L[ℂ] H}

theorem inverse_from_form {F : S →L[ℂ] S} {a : ℝ} (ha : 0 < a)
    {z : ℂ} (hz : 0 < ‖z‖)
    (h : ∀ x, a * ‖x‖^2 ≤ (z * inner ℂ x (F x)).re) :
    IsUnit F ∧ ‖Ring.inverse F‖ ≤ ‖z‖/a := by
  have hl (x : S) : ‖x‖ ≤ ‖z‖/a * ‖F x‖ := by
    by_cases hx : x = 0
    · simp [hx]
    have hp := norm_pos_iff.mpr hx
    have hh := (h x).trans (Complex.re_le_norm _)
    rw [norm_mul] at hh
    have hh' := hh.trans (mul_le_mul_of_nonneg_left (norm_inner_le_norm x (F x)) hz.le)
    rw [div_mul_eq_mul_div,le_div_iff₀ ha]
    apply le_of_mul_le_mul_left _ hp
    nlinarith only [hh']
  have hinj : Function.Injective F := by
    intro x y he
    have hij := hl (x-y)
    rw [map_sub,he,sub_self,norm_zero,mul_zero] at hij
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hij (norm_nonneg _)))
  have hu := ContinuousLinearMap.isUnit_iff_bijective.mpr
    (show Function.Bijective F from ⟨hinj,F.toLinearMap.injective_iff_surjective.mp hinj⟩)
  refine ⟨hu,ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_⟩
  have he : F (Ring.inverse F x) = x := DFunLike.congr_fun (Ring.mul_inverse_cancel F hu) x
  exact (hl _).trans_eq (by rw [he])

theorem sector_inverse (hm : 0 < m) (hA : 0 < A) (hC : IsSelfAdjoint C) (hc : ‖C‖ ≤ 1/m)
    {T : S →L[ℂ] H} (hT : T.adjoint.comp T = (A:ℂ) • 1) {z : ℂ} {δ : ℝ}
    (hd : 0 < δ) (hz : 0 < z.re) (hz' : δ*‖z‖ ≤ z.re) :
    let F := compressed C hC T z (.inr hz.ne')
    IsUnit F ∧ ‖Ring.inverse F‖ ≤ (1+‖z‖/m)^2/(A*δ) := by
  have hn := hz.trans_le (Complex.re_le_norm z)
  have h := inverse_from_form (by positivity : 0 < A*z.re/(1+‖z‖/m)^2) hn
    (sector_bound hm hC hc hT hz)
  refine ⟨h.1,h.2.trans ?_⟩
  field_simp
  linarith only [hz']

theorem real_inverse (hm : 0 < m) (hA : 0 < A) (hC : IsSelfAdjoint C) (hc : ‖C‖ ≤ 1/m)
    {T : S →L[ℂ] H} (hT : T.adjoint.comp T = (A:ℂ) • 1) (r : ℝ) :
    let F := compressed C hC T r (real_ok r)
    IsUnit F ∧ ‖Ring.inverse F‖ ≤ (1+(|r|/m)^2)/A := by
  have h := inverse_from_form (by positivity : 0 < A/(1+(|r|/m)^2))
    (by simp : 0 < ‖(1:ℂ)‖) (F:=compressed C hC T r (real_ok r))
    (fun x => by rw [one_mul]; exact real_bound hm hC hc hT r x)
  simpa [one_div,div_eq_mul_inv] using h

end UV.SectorPlane.Angular
