import UV.HeatLinkSourceContact

/-! On a rest line the transverse derivative of the heat symbol is
the spatial Clifford vertex times a strictly positive scalar. The
average here is exactly the single Wilson fraction on the chord. -/

noncomputable section
open Real MeasureTheory UV.SectorPlane UV.HeatLinkMarks
open scoped ContDiff RealInnerProductSpace Matrix.Norms.L2Operator
namespace UV.RelativeSpectrum

local notation "V" => OSFourSpace
variable (σ : ℝ) (u : UnitVector V) (q p : V)

theorem perpendicular_mark (hu : ⟪q,u.val⟫ = 0) :
    mark σ (fun _ : Fin 1 => u) q =
      exp (-(σ^2*‖q‖^2)) • compressedCliffordVertex u.val := by
  let f := fun t : ℝ => q + t • u.val
  have h : HasDerivAt f u.val 0 := by
    simpa only [one_smul] using ((hasDerivAt_id (0:ℝ)).smul_const u.val).const_add q
  have h₁ := ((h.norm_sq.const_mul (σ^2)).neg.exp).smul
    (compressedCliffordVertex.hasFDerivAt.comp_hasDerivAt (0:ℝ) h)
  have h₂ := (((kinetic_smooth σ).differentiable (by simp)).differentiableAt
    (x:=f 0)).hasFDerivAt.comp_hasDerivAt (0:ℝ) h
  have hp := h₂.unique h₁
  have hr : ⟪u.val,q⟫ = 0 := (real_inner_comm _ _).trans hu
  rw [mark,iteratedFDeriv_one_apply]
  simpa [f,hu,hr] using hp

def transverseAverage := ∫ t : Fin 1 → ℝ,
  exp (-(σ^2*‖q+p + t 0 • (-p)‖^2)) ∂twoBandPathFractions 1

theorem transverse_pos : 0 < transverseAverage σ q p := by
  let f := fun t : Fin 1 → ℝ => exp (-(σ^2*‖q+p + t 0 • (-p)‖^2))
  have hi : Integrable f (twoBandPathFractions 1) := by
    apply (integrable_const 1).mono' (by exact (by unfold f; fun_prop : Continuous f).aestronglyMeasurable)
    exact ae_of_all _ fun t => by
      simp only [f,Real.norm_of_nonneg (exp_pos _).le,exp_le_one_iff]
      exact neg_nonpos.mpr (by positivity)
  apply (integral_pos_iff_support_of_nonneg (fun t => (exp_pos _).le) hi).mpr
  rw [show Function.support f = Set.univ from Set.eq_univ_of_forall fun _ => (exp_pos _).ne',
    measure_univ]
  exact zero_lt_one

theorem transverse_average (hq : ⟪q,u.val⟫ = 0) (hp : ⟪p,u.val⟫ = 0) :
    contactAverage (twoBandPathFractions 1) σ (fun _ : Fin 1 => u)
      (chordShift 0 (fun _ => -p)) (q+p) =
      transverseAverage σ q p • compressedCliffordVertex u.val := by
  unfold contactAverage transverseAverage
  rw [←integral_smul_const]
  apply integral_congr_ae
  apply ae_of_all
  intro t
  simp only [chordShift,zero_add,Fin.sum_univ_one]
  apply perpendicular_mark
  simp [inner_add_left,real_inner_smul_left,hq,hp]

end UV.RelativeSpectrum