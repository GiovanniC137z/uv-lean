import UV.AngularSectorBoundAngular

/-! The real Hermitian part before the endpoint compression. -/
noncomputable section
open ContinuousLinearMap
open scoped ComplexConjugate
namespace UV.SectorPlane.Angular

private theorem inverse_pair (r c : ℝ) :
    (1 + (r:ℂ)^2 * c^2) * ((1/2:ℂ)*((1+Complex.I*r*c)⁻¹ +
      conj ((1+Complex.I*r*c)⁻¹))) = 1 := by
  have hp := denominator_ne (real_ok r) c
  have hn : (1:ℂ) + -Complex.I*r*c ≠ 0 := by
    simpa using (show conj (1+Complex.I*r*c) ≠ 0 by exact map_ne_zero_iff _ (starRingEnd ℂ).injective |>.mpr hp)
  simp only [map_inv₀,map_add,map_mul,map_one,Complex.conj_I,Complex.conj_ofReal]
  have eq : (1:ℂ) + (r:ℂ)^2 * (c:ℂ)^2 =
      (1+Complex.I*r*c)*(1+-Complex.I*r*c) := by
    linear_combination ((r:ℂ)^2 * (c:ℂ)^2) * Complex.I_sq
  rw [eq]
  have cancel (a b : ℂ) (ha : a ≠ 0) (hb : b ≠ 0) (he : a+b=2) :
      a*b * ((1/2:ℂ)*(a⁻¹+b⁻¹)) = 1 := by
    field_simp
    linear_combination he
  exact cancel _ _ hp hn (by ring)

theorem middle_hermitian {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (C : H →L[ℂ] H) (hC : IsSelfAdjoint C) (r : ℝ) :
    let R := middle C hC r (real_ok r)
    (1/2:ℂ) • (R + R.adjoint) = Ring.inverse (1 + (r:ℂ)^2 • (C^2)) := by
  intro R
  let P := cfcHom (R:=ℂ) hC.isStarNormal
  let f : C(spectrum ℂ C,ℂ) := (ContinuousMap.id ℂ).restrict _
  let g := inverseSymbol C hC r (real_ok r)
  let a := 1 + (r:ℂ)^2 • f^2
  let b := (1/2:ℂ) • (g + star g)
  have hf : P f = C := cfcHom_id hC.isStarNormal
  have hab : a*b = 1 := by
    ext u
    change (1 + (r:ℂ)^2 * (u:ℂ)^2) * ((1/2:ℂ)*((1+Complex.I*r*(u:ℂ))⁻¹ +
      conj ((1+Complex.I*r*(u:ℂ))⁻¹))) = 1
    have e : ((u:ℂ).re : ℂ) = u := Complex.ext (by simp) (by
      simp [hC.im_eq_zero_of_mem_spectrum u.property])
    exact e ▸ inverse_pair r (u:ℂ).re
  have ha : P a = 1 + (r:ℂ)^2 • C^2 := by simp [a,hf,map_smul]
  have hb : P b = (1/2:ℂ) • (R + R.adjoint) := by
    change P b = (1/2:ℂ) • (P g + star (P g))
    unfold b
    rw [map_smul,map_add,map_star]
  rw [←ha,←hb]
  let U : (H →L[ℂ] H)ˣ := ⟨P a,P b,by rw [←map_mul,hab,map_one],
    by rw [←map_mul,mul_comm,hab,map_one]⟩
  exact (Ring.inverse_unit U).symm

end UV.SectorPlane.Angular
