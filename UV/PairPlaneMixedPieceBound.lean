import UV.PairPlaneMixedWord
import UV.PairPlaneMixedAbsolute

/-! All spin matrices and the independent contact translations contribute one momentum per external label. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace RealInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.PairPlane.Rooted

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.ThermalPair.Duhamel UV.BoxLimit.Source
open UV.ChargedWord hiding degree heat cost term weight
open scoped Matrix.Norms.L2Operator
variable {j n d : ℕ}

def spinPrice (v : Word j n) (z : Split j) :=
  ‖Diagonal.trace‖ * 2^j * mixedPrice (profile v z) (marks v z)

theorem spinPrice_nn (v : Word j n) (z : Split j) : 0 ≤ spinPrice v z :=
  mul_nonneg (by positivity) (mixedPrice_nn _ _)

theorem spin_momenta (a : Axes n) (q : Wave n) {v : Word j n} (hv : multilinear v)
    (z : Split j) :
    ‖spinTrace a q v z‖ * (∏ i, ‖dir q v z i‖) ≤
      ‖Diagonal.trace‖ * 2^j * ∏ i, ‖q i‖ := by
  apply (mul_le_mul (spin_bound a q v z)
    (Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun i _ => dir_le q v z i)
    (by positivity) (by positivity)).trans_eq
  rw [← product_split hv z (fun i => ‖q i‖)]
  ring

theorem piece_amount (a : Axes n) (q : Wave n) {v : Word j n} (hv : multilinear v)
    (z : Split j) {t : ℝ} (ht : 0 < t) (θ : Times n) :
    amount t (piece a q v z t θ) ≤
      ENNReal.ofReal (spinPrice v z * (∏ i, ‖q i‖) * (t^n/t^2)) := by
  unfold piece
  rw [amount_mul]
  have h := marked_simplex_bound (profile v z) (profile_le v z) (mark_count v z)
    (axes a v) (offset q v z θ) (dir q v z) ht
  rw [total_count hv] at h
  unfold amount
  simp_rw [← ofReal_norm_eq_enorm,Complex.norm_real]
  simp_rw [← ofReal_norm_eq_enorm] at h
  apply (mul_le_mul_of_nonneg_left h (zero_le _)).trans
  rw [← ENNReal.ofReal_mul (norm_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  have hh := mul_le_mul_of_nonneg_right (spin_momenta a q hv z)
    (mul_nonneg (mixedPrice_nn (profile v z) (marks v z)) (by positivity : 0 ≤ t^n/t^2))
  unfold spinPrice
  convert hh using 1 <;> ring

end UV.PairPlane.Rooted
