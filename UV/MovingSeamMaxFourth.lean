import UV.MovingSeamMaxSigned

/-! Both the drift per step and the centered difference are controlled by the fourth moment under the stationary pair law. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology InnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.MovingChargedDepth.Maximal

set_option maxHeartbeats 1300000

variable {s x y z v r R : ℝ}
open ProbabilityTheory
variable {Ω : Type} [MeasurableSpace Ω] {G : Grid Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {K : Kernel ℝ ℝ} [IsMarkovKernel K] {ρ : Measure ℝ} [IsProbabilityMeasure ρ]
    {i : ℕ} {φ σ : ℝ → ℝ}
variable {τ η F A : ℝ}

def Fourth (P : Measure (ℝ × ℝ)) (φ : ℝ → ℝ) (F : ℝ) :=
  (∫ q, (move φ q.1 q.2)^4 ∂P) ≤ F

theorem Fourth.bound (h : Fourth (ρ ⊗ₘ K) φ F) (hφ : Small φ) :
    (∫ x, ∫ y, (move φ x y)^4 ∂K x ∂ρ) ≤ F := by
  have hi := (hφ.move.pow 4).integrable (ρ ⊗ₘ K)
  exact (Measure.integral_compProd hi).symm.trans_le h

theorem Fourth.drift (h : Fourth (ρ ⊗ₘ K) φ F) (hφ : Small φ) :
    (∫ x, (offset K φ x)^4 ∂ρ) ≤ F :=
  (integral_mono (((hφ.offset K).pow 4).integrable ρ)
    (((hφ.move.pow 4).average K).integrable ρ) (fun x => offset_fourth hφ x)).trans
      (h.bound hφ)

theorem Fourth.centered (h : Fourth (ρ ⊗ₘ K) φ F) (hφ : Small φ) :
    (∫ q, (innovation K φ q.1 q.2)^4 ∂ρ ⊗ₘ K) ≤ 16 * F := by
  have hu : Small (fun q : ℝ × ℝ => (innovation K φ q.1 q.2)^4) :=
    (hφ.innovation K).pow 4
  rw [Measure.integral_compProd (hu.integrable _)]
  refine (integral_mono ((hu.average K).integrable ρ)
    ((((hφ.move.pow 4).average K).integrable ρ).const_mul 16) (fun x => innov_fourth hφ x)).trans ?_
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (h.bound hφ) (by norm_num)

end UV.MovingChargedDepth.Maximal
