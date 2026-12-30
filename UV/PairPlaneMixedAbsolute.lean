import UV.PairPlaneMixedVolume

/-! The absolute integral is subadditive under the finite sum over ordered source words and orbital/spin splittings. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace RealInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.PairPlane.Rooted

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.ThermalPair.Duhamel UV.BoxLimit.Source
open UV.ChargedWord hiding degree heat cost term weight
open scoped Matrix.Norms.L2Operator
variable {j n d : ℕ}

abbrev Space (j : ℕ) := Times j → Momentum → ℂ

def amount (t : ℝ) (g : Space j) :=
  ∫⁻ u in simplex j t, ∫⁻ k, ‖g u k‖ₑ

theorem amount_zero (j : ℕ) (t : ℝ) :
    amount t (fun (_ : Times j) _ => 0) = 0 := by simp [amount]

theorem amount_mul (t : ℝ) (g : Space j) (c : ℂ) :
    amount t (fun u k => c * g u k) = ‖c‖ₑ * amount t g := by
  unfold amount
  simp_rw [enorm_mul,lintegral_const_mul' _ _ (enorm_ne_top : ‖c‖ₑ ≠ ⊤)]

theorem amount_sum {ι : Type} [Fintype ι] (t : ℝ) (g : ι → Space j)
    (hg : ∀ i, Continuous (Function.uncurry (g i))) :
    amount t (fun u k => ∑ i, g i u k) ≤ ∑ i, amount t (g i) := by
  have hm (i : ι) : Measurable (Function.uncurry fun (u : Times j) k => ‖g i u k‖ₑ) :=
    (hg i).measurable.enorm
  unfold amount
  apply le_trans (b:=∫⁻ u in simplex j t, ∫⁻ k, ∑ i, ‖g i u k‖ₑ)
  · exact lintegral_mono fun _ => lintegral_mono fun _ => enorm_sum_le _ _
  have h (u : Times j) : (∫⁻ k, ∑ i, ‖g i u k‖ₑ) = ∑ i, ∫⁻ k, ‖g i u k‖ₑ :=
    lintegral_finset_sum _ fun i _ => (hm i).of_uncurry_left
  simp_rw [h]
  exact le_of_eq (lintegral_finset_sum _ fun i _ => (hm i).lintegral_prod_right)

end UV.PairPlane.Rooted
