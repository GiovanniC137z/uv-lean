import UV.WilsonWienerSegmentMark
import UV.ContinueWilsonVisitedMatrix

/-! Summation of the two axial Wiener factors at every internal Wilson
photon. Both ends see the same nonzero four-momentum and positive matrix. -/
noncomputable section
namespace UV.WilsonWiener
open Real Set Finset UnitAddTorus
open scoped Matrix.Norms.L2Operator ENNReal ComplexOrder

theorem markScale_neg (n : ℤ) : markScale (-n)=markScale n := by simp [markScale]

def photonEntry (D : Frequency → Matrix (Fin 4) (Fin 4) ℂ) (i j : Fin 4) (p : Frequency) : ℝ≥0∞ :=
  if p=0 then 0 else ENNReal.ofReal ‖D p i j‖

theorem paired_mark_cost {D : Frequency → Matrix (Fin 4) (Fin 4) ℂ} (pos : ∀ p,p≠0 → (D p).PosSemidef)
    (i j : Fin 4) (p : Frequency) :
    photonEntry D i j p * ENNReal.ofReal (markScale (p i)*markScale (p j)) ≤
      8 * ∑ s, wilsonPhotonAxisWeight D p s := by
  have sc (n : ℤ) : ‖(markScale n:ℂ)‖^2≤8/(1+(n:ℝ)^2) := by
    rw [Complex.norm_real,Real.norm_of_nonneg (markScale_pos _).le,markScale,inv_pow,sq_sqrt (by positivity),inv_eq_one_div]
    exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
  have bd := wilson_mixed_coefficient_bound pos p i j (sc (p i)) (sc (p j))
  by_cases z : p=0
  · simp only [photonEntry,if_pos z,zero_mul,zero_le]
  rw [photonEntry,if_neg z,←ENNReal.ofReal_mul (norm_nonneg _)]
  simpa only [if_neg z,norm_mul,Complex.norm_real,Real.norm_of_nonneg (markScale_pos _).le,
    mul_comm,mul_left_comm,mul_assoc] using bd

theorem photon_edge_sum {D : Frequency → Matrix (Fin 4) (Fin 4) ℂ} (pos : ∀ p,p≠0 → (D p).PosSemidef)
    {n : ℕ} (i j : Fin n → Fin 4) :
    (∑' p : Fin n → Frequency, (∏ a, photonEntry D (i a) (j a) (p a)) *
      ENNReal.ofReal (∏ a,markScale (p a (i a))*markScale (p a (j a)))) ≤ (8*wilsonPhotonBudget D)^n := by
  calc
    _ ≤ ∑' p : Fin n → Frequency, ∏ a,8*∑ s,wilsonPhotonAxisWeight D (p a) s := by
      apply ENNReal.tsum_le_tsum; intro p
      rw [ENNReal.ofReal_prod_of_nonneg (fun a _ => mul_nonneg (markScale_pos _).le (markScale_pos _).le),←prod_mul_distrib]
      exact prod_le_prod' (fun a _ => paired_mark_cost pos (i a) (j a) (p a))
    _ = _ := by rw [wilson_joint_visit_sum (fun p : Frequency => 8*∑ s,wilsonPhotonAxisWeight D p s) n,ENNReal.tsum_mul_left]; rfl

end UV.WilsonWiener
