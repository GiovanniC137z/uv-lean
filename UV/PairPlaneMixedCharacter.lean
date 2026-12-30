import UV.PairPlaneMixedModes
import UV.PairPlaneMixedScale

/-! A source with incoming exponent +iQ·y has column increment q = −Q. The external root character and shell readout always use that original increment. -/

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

open Diagonal in
def read (q : Wave n) (x : Momentum) : Amplitude n :=
  fun i => shell T L (q i) * character (q i) x

def rooted (a : Axes n) (q : Wave n) (x : Momentum) : Modes n :=
  scaleModes (read T L q x) (relative a q)

def phase (q : Wave n) (x : Momentum) := ∏ i, Diagonal.character (q i) x

theorem phase_norm (q : Wave n) (x : Momentum) : ‖phase q x‖ = 1 := by
  rw [phase,norm_prod]
  simp [Diagonal.character,Complex.norm_exp]

theorem phase_closed (q : Wave n) (x : Momentum) (hq : ∑ i, q i = 0) :
    phase q x = 1 := by
  unfold phase Diagonal.character
  rw [← Complex.exp_sum,← Finset.mul_sum,← Complex.ofReal_sum,← sum_inner,hq]
  simp

open Diagonal in
theorem root_action (a : Axes n) (q : Wave n) (x y k : Momentum) (i : Fin n)
    (U : DiracMatrix) :
    rooted T L a q x i (fun p => character p y • U) k =
      (shell T L (q i) * (character (q i) (x+y) - character (q i) x) * character k y) •
        (diracSlash (a i).val * U) := by
  have he : character (k+q i) y = character k y * character (q i) y := by
    rw [character,inner_add_left,Complex.ofReal_add,mul_add,Complex.exp_add]
    rfl
  change (shell T L (q i) * character (q i) x) •
    (diracSlash (a i).val * (character (k+q i) y • U) -
      diracSlash (a i).val * (character (k+0) y • U)) = _
  rw [add_zero,he,Matrix.mul_smul,Matrix.mul_smul,← sub_smul,smul_smul,source_phase]
  congr 1
  ring

theorem original_readout (a : Axes n) (q : Wave n) (x k : Momentum)
    (u : Fin (j+1) → ℝ) :
    readout k (top (rooted T L a q x) u) =
      ((∏ i, Diagonal.shell T L (q i)) * phase q x) *
        readout k (top (relative a q) u) := by
  rw [rooted,top_scale,map_smul,smul_eq_mul]
  unfold read
  rw [Finset.prod_mul_distrib]
  rfl

end UV.PairPlane.Rooted
