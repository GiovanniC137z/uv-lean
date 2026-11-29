import UV.ContinueWilsonGraphDepth

/-! The reduced single-contact trace and the routed joint upper bounds
use the very same four-axis budget, at an arbitrary Hermitian positive
photon covariance on the locked periodic carrier. -/

noncomputable section
open Real Finset MeasureTheory Set
open scoped ENNReal ComplexOrder ContDiff
open UV.FurtherCurvatureShell (TorusMode)
namespace UV

def wilsonPhotonDiagonal (D : TorusMode → Matrix (Fin 4) (Fin 4) ℂ) (j : Fin 4) (p : TorusMode) : ℝ≥0∞ :=
  if p=0 then 0 else ENNReal.ofReal (D p j j).re

theorem wilson_photon_budget_exact (D : TorusMode → Matrix (Fin 4) (Fin 4) ℂ) :
    wilsonPhotonBudget D = ∑' t : Fin 4 × TorusMode, wilsonPhotonDiagonal D t.1 t.2 *
      ENNReal.ofReal (1/(1+(t.2 t.1:ℝ)^2)) := by
  have row (j : Fin 4) (p : TorusMode) : wilsonPhotonAxisWeight D p j =
      wilsonPhotonDiagonal D j p * ENNReal.ofReal (1/(1+(p j:ℝ)^2)) := by
    by_cases hp : p=0
    · simp [wilsonPhotonAxisWeight,wilsonPhotonDiagonal,hp]
    simp only [wilsonPhotonAxisWeight,wilsonPhotonDiagonal,if_neg hp]
    rw [mul_comm,←ENNReal.ofReal_mul (by positivity),one_div,mul_comm,←div_eq_mul_inv]
  unfold wilsonPhotonBudget
  rw [ENNReal.tsum_prod']
  simp only [←row]
  simpa only [tsum_fintype] using (ENNReal.tsum_comm (f:=wilsonPhotonAxisWeight D))

/-- Includes the computed charged length law and the exclusion of the
harmonic photon. Divergence of the complete budget is already detected
by the contracted pair on one visit. -/
theorem wilson_source_photon_sewing_iff (D : TorusMode → Matrix (Fin 4) (Fin 4) ℂ) {u : ℝ → ℝ}
    (hu : Integrable u) (hu₀ : ∀ h,0≤u h) (hs : ∀ h,h∉Icc (1:ℝ) 2 → u h=0) (hM : 0<∫ h,u h) :
    (∑' t : Fin 4 × TorusMode, wilsonPhotonDiagonal D t.1 t.2 *
      ENNReal.ofReal (wilsonLengthResponse (wilsonChargedLength u) (t.2 t.1))) < ⊤ ↔ wilsonPhotonBudget D < ⊤ := by
  obtain ⟨hi,h₀,hsupp,hpos⟩ := wilson_charged_length hu hu₀ hs hM
  rw [wilson_photon_budget_exact]
  exact wilson_length_sewing_iff hi h₀ hsupp hpos (wilsonPhotonDiagonal D)

theorem WilsonCharacterRouting.finite_of_source_photon {n t o : ℕ} {r : Fin 4 → ℕ} {extra : Fin t → ℕ} {N : Fin 4 → ℕ}
    (R : WilsonCharacterRouting n t o r extra N) {D : TorusMode → Matrix (Fin 4) (Fin 4) ℂ}
    (hD : ∀ p,p≠0 → (D p).PosSemidef) {u : ℝ → ℝ}
    (hu : ContDiff ℝ ∞ u) (hs : Function.support u ⊆ Icc (1:ℝ) 2) (hu₀ : ∀ h,0≤u h)
    (hM : 0<∫ h,u h) (b : Fin 4 → ℕ)
    (ht : (∑' v : Fin 4 × TorusMode, wilsonPhotonDiagonal D v.1 v.2 *
      ENNReal.ofReal (wilsonLengthResponse (wilsonChargedLength u) (v.2 v.1))) < ⊤) :
    R.absoluteSum (fun h => (u h:ℂ)) b D < ⊤ := by
  obtain ⟨hi,hzero,hs'⟩ := WilsonCharacterRouting.smooth_length_density hu hs
  have hb := (wilson_source_photon_sewing_iff D hi hu₀ hzero hM).mp ht
  obtain ⟨C,hC,h⟩ := R.joint_budget (Complex.ofRealCLM.contDiff.comp hu) hs' b
  exact (h D hD).trans_lt (ENNReal.mul_lt_top hC (ENNReal.pow_lt_top (ENNReal.mul_lt_top (by finiteness) hb)))

end UV
