import UV.LorentzCurrentTrace

/-! Agreement of observer-oriented and coordinate-oriented energy on the
actual timelike cone. No change-of-frame or covariance premise is assumed. -/
noncomputable section

namespace UV

theorem lorentz_spatial_cauchy (e P : Fin 4 → ℝ) :
    (e 1*P 1+e 2*P 2+e 3*P 3)^2 ≤
      (e 1^2+e 2^2+e 3^2)*(P 1^2+P 2^2+P 3^2) := by
  apply sub_nonneg.mp
  have h : (e 1^2+e 2^2+e 3^2)*(P 1^2+P 2^2+P 3^2)-
      (e 1*P 1+e 2*P 2+e 3*P 3)^2 =
      (e 1*P 2-e 2*P 1)^2+(e 1*P 3-e 3*P 1)^2+(e 2*P 3-e 3*P 2)^2 := by ring
  rw [h]
  positivity

theorem lorentz_future_pairing_pos {e P : Fin 4 → ℝ}
    (he : 0<feynmanLorentzSquare e) (he0 : 0<e 0)
    (hP : 0<feynmanLorentzSquare P) (hP0 : 0<P 0) :
    0<lorentzPairing e P := by
  have ha : e 1^2+e 2^2+e 3^2 < e 0^2 := by
    dsimp only [feynmanLorentzSquare] at he
    linarith
  have hb : P 1^2+P 2^2+P 3^2 < P 0^2 := by
    dsimp only [feynmanLorentzSquare] at hP
    linarith
  have hab : (e 1^2+e 2^2+e 3^2)*(P 1^2+P 2^2+P 3^2) < (e 0*P 0)^2 := by
    calc
      _ ≤ (e 1^2+e 2^2+e 3^2)*(P 0)^2 :=
        mul_le_mul_of_nonneg_left hb.le (by positivity)
      _ < e 0^2*P 0^2 := mul_lt_mul_of_pos_right ha (sq_pos_of_pos hP0)
      _ = _ := by ring
  have hc := (lorentz_spatial_cauchy e P).trans_lt hab
  have hd := abs_lt_of_sq_lt_sq hc (mul_nonneg he0.le hP0.le)
  have hupper := (abs_lt.mp hd).2
  dsimp only [lorentzPairing]
  linarith

theorem lorentzPairing_neg_right (e P : Fin 4 → ℝ) :
    lorentzPairing e (-P)=-lorentzPairing e P := by
  simp only [lorentzPairing, Pi.neg_apply]
  ring

theorem lorentz_square_neg (P : Fin 4 → ℝ) :
    feynmanLorentzSquare (-P)=feynmanLorentzSquare P := by
  simp [feynmanLorentzSquare]

theorem timelike_energy_ne_zero {P : Fin 4 → ℝ} (hP : 0<feynmanLorentzSquare P) :
    P 0 ≠ 0 := by
  intro h
  dsimp only [feynmanLorentzSquare] at hP
  rw [h] at hP
  nlinarith [sq_nonneg (P 1),sq_nonneg (P 2),sq_nonneg (P 3)]

theorem lorentz_observer_positive_iff {e P : Fin 4 → ℝ}
    (he : 0<feynmanLorentzSquare e) (he0 : 0<e 0) (hP : 0<feynmanLorentzSquare P) :
    0<lorentzPairing e P ↔ 0<P 0 := by
  constructor
  · intro h
    by_contra hn
    have hpneg : P 0<0 := lt_of_le_of_ne (le_of_not_gt hn) (timelike_energy_ne_zero hP)
    have hnP : 0<feynmanLorentzSquare (-P) := by rw [lorentz_square_neg]; exact hP
    have hp := lorentz_future_pairing_pos he he0 hnP (by simpa using neg_pos.mpr hpneg)
    rw [lorentzPairing_neg_right] at hp
    linarith
  · exact lorentz_future_pairing_pos he he0 hP

theorem lorentz_observer_sign {e P : Fin 4 → ℝ}
    (he : 0<feynmanLorentzSquare e) (he0 : 0<e 0) (hP : 0<feynmanLorentzSquare P) :
    Real.sign (lorentzPairing e P)=Real.sign (P 0) := by
  rcases lt_or_gt_of_ne (timelike_energy_ne_zero hP) with hp | hp
  · have hnP : 0<feynmanLorentzSquare (-P) := by rw [lorentz_square_neg]; exact hP
    have hneg := lorentz_future_pairing_pos he he0 hnP (by simpa using neg_pos.mpr hp)
    rw [lorentzPairing_neg_right] at hneg
    rw [Real.sign_of_neg (by linarith),Real.sign_of_neg hp]
  · rw [Real.sign_of_pos (lorentz_future_pairing_pos he he0 hP hp),Real.sign_of_pos hp]

theorem lorentz_observer_oriented_selector {e P : Fin 4 → ℝ}
    (he : 0<feynmanLorentzSquare e) (he0 : 0<e 0) (hP : 0<feynmanLorentzSquare P)
    {η : ℝ} (hη : η^2=1) :
    0<η*lorentzPairing e P ↔ 0<η*P 0 := by
  rcases sq_eq_one_iff.mp hη with hη | hη
  · subst η
    simpa using lorentz_observer_positive_iff he he0 hP
  · subst η
    have hnP : 0<feynmanLorentzSquare (-P) := by rw [lorentz_square_neg]; exact hP
    simpa only [lorentzPairing_neg_right, Pi.neg_apply, neg_one_mul] using
      lorentz_observer_positive_iff he he0 hnP

end UV
