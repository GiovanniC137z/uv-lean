import UV.PairPlaneMixedCharacter
import UV.PairPlaneMixedTotal

/-! Derive the interpolated vertex from the heat evolution of the constant-subtracted modes with the original root character. No conservation delta is moved. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace RealInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.PairPlane.Rooted

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.ThermalPair.Duhamel UV.BoxLimit.Source
open UV.ChargedWord hiding degree heat cost term weight
open scoped Matrix.Norms.L2Operator
variable {j n d : ℕ}
variable {δ : Type} [Fintype δ]
    (T : Momentum →ₗᵢ[ℝ] WilsonBallSpace δ) (L m : ℝ)

theorem root_coefficient (a : Axes n) (q : Wave n) (x : Momentum)
    (t : ℝ) (u : Times j) (k : Momentum) :
    ∃ p : Poly n, (∀ z, MvPolynomial.eval z p =
        Matrix.trace (propagation (rooted T L a q x) z j (gaps t u) k)) ∧
      (-1 : ℂ)^j * (exp (-(m^2)*t) : ℂ) * MvPolynomial.coeff (order n) p =
        phase q x * ∫ θ, density T L m a q t θ u k ∂cube (Fin n) := by
  obtain ⟨p,hp,hc⟩ := exact_coefficient (rooted T L a q x) (gaps t u) k
  refine ⟨p,hp,?_⟩
  rw [hc,original_readout,relative_readout,density_coefficient,factor]
  ring

theorem conserved_coefficient (a : Axes n) (q : Wave n) (hq : ∑ i, q i = 0)
    (x : Momentum) (t : ℝ) (u : Times j) (k : Momentum)
    (p : Poly n) (hp : ∀ z, MvPolynomial.eval z p =
        Matrix.trace (propagation (rooted T L a q x) z j (gaps t u) k)) :
    (-1 : ℂ)^j * (exp (-(m^2)*t) : ℂ) * MvPolynomial.coeff (order n) p =
      ∫ θ, density T L m a q t θ u k ∂cube (Fin n) := by
  obtain ⟨r,hr,hc⟩ := root_coefficient T L m a q x t u k
  rw [MvPolynomial.funext (fun z => (hp z).trans (hr z).symm),hc,phase_closed q x hq,one_mul]

/-- A retained root character changes neither the absolute density nor its integral. -/
theorem phased_bound (hn : 2 ≤ n) (a : Axes n) (q : Wave n) {t : ℝ} (ht : 0 < t)
    (x : Momentum) :
    (∑ j ∈ Finset.range (n+1), ∫⁻ p, ‖phase q x * eval T L m a q t p‖ₑ ∂law j n t) ≤
      ENNReal.ofReal (price n * exp (-(m^2)*t) * t^(n-2) * demand T L q) := by
  have hp : ‖phase q x‖ₑ = 1 := by rw [←ofReal_norm_eq_enorm,phase_norm,ENNReal.ofReal_one]
  simp_rw [enorm_mul,hp,one_mul]
  exact paired_root_bound T L m hn a q ht

end UV.PairPlane.Rooted
