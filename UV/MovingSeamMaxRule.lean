import UV.MovingSeamMaxFourth
import UV.MovingSeamMaxPredictable
import UV.MovingSeamMaxDiscrete

/-! The step bound depends on the observable alone. It stays fixed as the time mesh shrinks and as the deterministic weights vary. -/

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

structure Weights where
  w : ℕ → ℝ
  unit : ∀ k, |w k| ≤ 1

def size (hφ : Small φ) := hφ.move.bound.choose

theorem size_nn (hφ : Small φ) : 0 ≤ size hφ := hφ.move.bound.choose_spec.1

theorem size_move (hφ : Small φ) (x y : ℝ) : |move φ x y| ≤ size hφ :=
  hφ.move.bound.choose_spec.2 (x,y)

theorem size_offset (hφ : Small φ) (x : ℝ) : |offset K φ x| ≤ size hφ := by
  change |∫ y, move φ x y ∂K x| ≤ _
  rw [←Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  refine le_trans ?_ (avg_const (K x) (size hφ)).le
  exact integral_mono_of_nonneg (ae_of_all _ (fun _ => norm_nonneg _)) (integrable_const _)
    (ae_of_all _ fun y => by simpa only [Real.norm_eq_abs] using size_move hφ x y)

def rule (hφ : Small φ) (K : Kernel ℝ ℝ) [IsMarkovKernel K] (w : Weights) : Rule where
  change := innovation K φ
  m := (hφ.innovation K).m
  K := size hφ + size hφ
  pos := add_nonneg (size_nn hφ) (size_nn hφ)
  cap x y := (abs_sub _ _).trans (add_le_add (size_move hφ x y) (size_offset hφ x))
  w := w.w
  unit := w.unit

def moment (ρ : Measure ℝ) (σ : ℝ → ℝ) (s : ℝ) := ∫ x, |σ x|^s ∂ρ

theorem costs (hφ : Small φ) (hσ : Small σ) (w : Weights) (hs : 2 ≤ s)
    (h : ∀ i, i < G.N → Predicts G μ K i)
    (hm : ∀ i, i < G.N → μ.map (G.atTime i) = ρ)
    (hv : Variation ρ (ρ ⊗ₘ K) φ σ τ η) (hd : Fourth (ρ ⊗ₘ K) φ F) :
    G.Costs (rule hφ K w) μ τ η (16 * F) s (moment ρ σ s) σ where
  bounded := hσ
  centered i hi _ hg := (h i hi).centered hφ hg
  variance i hi _ m _ ha := (h i hi).variance (hm i hi) hφ hσ hv m ha
  fourth i hi := ((h i hi).stationary (hm i hi) ((hφ.innovation K).pow 4)).trans_le
    (hd.centered hφ)
  moment i hi := (hσ.rpow (by linarith : 0 ≤ s)).map_value (hm i hi)

end UV.MovingChargedDepth.Maximal
