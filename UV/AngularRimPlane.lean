import UV.AngularRimDerivative

/-! Normalized angular moments reconstructed in the prescribed real algebra. -/
noncomputable section
namespace UV.SectorPlane.AngularRim
open MeasureTheory Real Set Filter UV.Carrier

theorem directed_real_smul (r : ℝ) (z : ℂ) :
    directed (r • z) = r • directed z := by
  apply quotientCharacterEquiv.injective
  rw [←Complex.coe_smul r (directed z),map_smul]
  simp [directed,Complex.real_smul]

theorem directed_power (z : ℂ) (k : ℕ) : directed (z^k) = directed z ^ k := by
  induction k with
  | zero => simp [directed_one]
  | succ k ih => rw [pow_succ,directed_mul,ih,pow_succ]

variable {E : Type*} [NormedAddCommGroup E] (diamond : Plane E) (ε : Evolution) (t : Height)

theorem plane_moment (k : ℕ) :
    IntegrableOn (fun u => coneInvariantDensity u • diamond.poleInverse ε t u ^ k)
      (Ioo (-1:ℝ) 1) ∧
    (∫ u in Ioo (-1:ℝ) 1, coneInvariantDensity u • diamond.poleInverse ε t u ^ k) =
      directed (∫ u in Ioo (-1:ℝ) 1, moment k (side (diamond.eta ε) t) u) := by
  have hi := integrable k (z := side (diamond.eta ε) t)
    (by rw [side_im t.property (diamond.eta_sq ε)]; exact t.property)
  have he (u : ℝ) :
      coneInvariantDensity u • diamond.poleInverse ε t u ^ k =
      directed (moment k (side (diamond.eta ε) t) u) := by
    rw [moment,directed_real_smul,directed_power,diamond.pole_inverse_complex]
    rfl
  simp_rw [he]
  refine ⟨?_,directed_integral hi⟩
  exact hi.norm.mono' (directed_shell_readout_continuous.comp_aestronglyMeasurable
    hi.aestronglyMeasurable) (.of_forall fun u => by simp [quotient_character_norm,directed])

theorem plane_square :
    IntegrableOn (fun u => coneInvariantDensity u • diamond.poleInverse ε t u ^ 2)
      (Ioo (-1:ℝ) 1) ∧
    (∫ u in Ioo (-1:ℝ) 1, coneInvariantDensity u • diamond.poleInverse ε t u ^ 2) =
      directed (coefficient (diamond.eta ε) t) := by
  rw [←(square t.property (diamond.eta_sq ε)).2]
  exact plane_moment diamond ε t 2

end UV.SectorPlane.AngularRim
