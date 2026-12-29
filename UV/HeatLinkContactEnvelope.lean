import UV.HeatLinkContactSchur
import UV.HeatLinkContactVariations

/-! The operator estimate has the exact power σⁿ⁻¹. The Hilbert–Schmidt estimate has σⁿ⁻³, including negative exponents at the first two orders. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace RealInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.SlabPhoton.Contact

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.HeatLinkMarks UV.RelativeSoft UV.BoundedHop Periodic
open UV.HeatBulk.Variation UV.WilsonCharge
open scoped ComplexInnerProductSpace
variable {b : Frame} {σ : ℝ} (hs : 0<σ) (e : ℝ)
variable (S : List (Connection b)) (F B : Connection b)

open UV.CriticalWilson UV.CellSpectrum

def amount (σ e : ℝ) (S : List (Connection b)) := price (S.length+1)*scale e S*σ^S.length

include hs in
theorem amount_nn : 0 ≤ amount σ e S :=
  mul_nonneg (mul_nonneg (price_pos _).le (scale_nn _ _)) (by positivity)

include hs in
theorem point (x z : V) (i j : Fin 4) :
    ‖lift σ e S F x z i j‖ ≤ amount σ e S * shell σ z := by
  rw [lift,norm_mul]
  apply (mul_le_mul (factor_le e S x z) (lift_entry_le hs ..) (norm_nonneg _)
    (mul_nonneg (scale_nn _ _) (by positivity))).trans
  have t := widen hs (v:=z) (z:=z) (by simpa using hs.le) (S.length+1)
  rw [liftSize,amount]
  convert mul_le_mul_of_nonneg_left t (div_nonneg (scale_nn e S) (sq_nonneg σ)) using 1
  · ring
  · field_simp
    ring

theorem envelope (x y : SpinPoint) :
    ‖(K hs e S F).val x y‖ₑ ≤ ENNReal.ofReal (amount σ e S)*coat b σ (y.1-x.1) := by
  change ‖cell σ e S F x y‖ₑ ≤ _
  apply enorm_tsum_le_tsum_enorm.trans
  rw [coat,←ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro w
  rw [←ofReal_norm_eq_enorm,←ENNReal.ofReal_mul (amount_nn hs e S)]
  exact ENNReal.ofReal_le_ofReal (point hs e S F ..)

theorem operator_size (F : Connection b) :
    ‖op hs e S F‖ ≤ 4*amount σ e S*σ⁻¹ :=
  schur hs (amount_nn hs e S) (envelope hs e S F)

theorem matrix_size (D : ChordFrame) :
    ∃ C : ℝ, 0≤C ∧ ∀ {σ : ℝ} (hs : 0<σ), σ≤1 → ∀ e
      (S : List (Connection D.basis)) (F : Connection D.basis),
      ‖matrix hs e (blockBasis D) S F‖ ≤ C * amount σ e S / σ^3 := by
  obtain ⟨C,n,g⟩ := kernel_table D
  exact ⟨C,n,fun hs h1 e S F => g hs h1 (K hs e S F) _ (amount_nn hs e S)
    (envelope hs e S F)⟩


end UV.SlabPhoton.Contact
