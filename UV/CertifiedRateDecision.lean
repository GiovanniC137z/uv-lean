import UV.PoleFamily
import UV.ResponseRefinements

/-! A computable sufficient margin and two rate tests for the actual
contour root. All data are on one represented response branch. The sign
test uses the manuscript's exp(-i z t) convention for that branch. -/
noncomputable section
open Set Metric
open scoped Matrix.Norms.L2Operator
namespace UV

variable {n : Type*} [Fintype n] [DecidableEq n]

theorem approximate_contour_margin {K X Y : ℂ → Matrix n n ℂ}
    {c : ℂ} {r θ : ℝ} {E : ℂ → ℝ}
    (herr : ∀ z ∈ sphere c r, ‖X z - Y z‖ ≤ E z)
    (hbound : ∀ z ∈ sphere c r, ‖Ring.inverse (K z)‖ * (‖Y z‖ + E z) ≤ θ) :
    ∀ z ∈ sphere c r, ‖Ring.inverse (K z) * X z‖ ≤ θ := by
  intro z hz
  have hx : ‖X z‖ ≤ ‖Y z‖ + E z := by
    have h := norm_add_le (Y z) (X z - Y z)
    rw [add_sub_cancel] at h
    exact h.trans (add_le_add_left (herr z hz) _)
  exact (norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_left hx (norm_nonneg _)).trans (hbound z hz))

/-- Separate the first-order response error from the finite pole
remainder. An interval containing the decay threshold gives no verdict. -/
theorem finite_rate_decision {K X Y : ℂ → Matrix n n ℂ}
    {c : ℂ} {r θ Λ rateY : ℝ} {E : ℂ → ℝ}
    (hr : 0 < r) (hθ : 0 < θ) (hθ1 : θ < 1)
    (hK : ∀ i j, AnalyticOnNhd ℂ (fun z => K z i j) (closedBall c r))
    (hX : ∀ i j, AnalyticOnNhd ℂ (fun z => X z i j) (closedBall c r))
    (hb : ∀ z ∈ sphere c r, (K z).det ≠ 0)
    (hzero : (K c).det = 0) (hsimp : deriv (fun z => (K z).det) c ≠ 0)
    (honly : ∀ z ∈ ball c r, (K z).det = 0 → z = c)
    (herr : ∀ z ∈ sphere c r, ‖X z - Y z‖ ≤ E z)
    (hbound : ∀ z ∈ sphere c r, ‖Ring.inverse (K z)‖ * (‖Y z‖ + E z) ≤ θ)
    (hfirst : |poleShiftRate (deriv (matrixPoleRoot K X c r) 0) - rateY| ≤ 2*Λ*E c) :
    let z := matrixPoleRoot K X c r 1
    let budget := 2*Λ*E c + 2*r*θ^2/(1-θ)
    matrixPencilDet K X 1 z = 0 ∧ deriv (matrixPencilDet K X 1) z ≠ 0 ∧
    |poleShiftRate (z-c) - rateY| ≤ budget ∧
    (2*c.im < rateY - budget → z.im < 0) ∧
    (rateY + budget < 2*c.im → 0 < z.im) := by
  obtain ⟨_,_,hp,_,_,_,_,_,he⟩ := oqed_pole_taylor_remainder hr hθ hθ1 hK hX hb
    hzero hsimp honly (approximate_contour_margin herr hbound)
  have h1 : (1:ℂ) ∈ ball (0:ℂ) θ⁻¹ := by
    simpa [mem_ball] using one_lt_inv₀ hθ |>.mpr hθ1
  intro z budget
  have h : |poleShiftRate (z-c) - rateY| ≤ budget :=
    (abs_sub_le _ (poleShiftRate (deriv (matrixPoleRoot K X c r) 0)) _).trans
      ((add_le_add he hfirst).trans_eq (add_comm _ _))
  refine ⟨(hp 1 h1).2.1,(hp 1 h1).2.2.1,h,?_,?_⟩
  all_goals
    obtain ⟨hl,hu⟩ := abs_le.mp h
    simp only [poleShiftRate,Complex.sub_im] at hl hu
    intro ht
    linarith

end UV
