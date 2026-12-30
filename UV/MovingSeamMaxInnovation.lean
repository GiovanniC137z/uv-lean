import UV.MovingSeamMaxJoint
import UV.MovingSeamMaxCenter

/-! Center each observable increment using only the present radius, with respect to the actual transition kernel. -/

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

def move (φ : ℝ → ℝ) (x y : ℝ) := φ y - φ x

def average (K : Kernel ℝ ℝ) (g : ℝ × ℝ → ℝ) (x : ℝ) := ∫ y, g (x,y) ∂K x

def offset (K : Kernel ℝ ℝ) (φ : ℝ → ℝ) := average K (Function.uncurry (move φ))

def innovation (K : Kernel ℝ ℝ) (φ : ℝ → ℝ) (x y : ℝ) := move φ x y - offset K φ x

theorem Small.average {g : ℝ × ℝ → ℝ} (h : Small g) (K : Kernel ℝ ℝ) [IsMarkovKernel K] :
    Small (Maximal.average K g) := by
  obtain ⟨C,hC,hb⟩ := h.bound
  refine ⟨(h.m.stronglyMeasurable.integral_kernel_prod_right' (κ:=K)).measurable,C,fun x => ?_⟩
  rw [Maximal.average,←Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  refine le_trans ?_ (avg_const (K x) C).le
  exact integral_mono_of_nonneg (ae_of_all _ (fun _ => norm_nonneg _)) (integrable_const _)
    (ae_of_all _ fun y => by simpa only [Real.norm_eq_abs] using hb (x,y))

theorem Small.move (h : Small φ) : Small (Function.uncurry (Maximal.move φ)) :=
  (h.comp measurable_snd).sub (h.comp measurable_fst)

theorem Small.offset (h : Small φ) (K : Kernel ℝ ℝ) [IsMarkovKernel K] :
    Small (Maximal.offset K φ) := h.move.average K

theorem Small.innovation (h : Small φ) (K : Kernel ℝ ℝ) [IsMarkovKernel K] :
    Small (Function.uncurry (Maximal.innovation K φ)) :=
  h.move.sub ((h.offset K).comp measurable_fst)

theorem Small.delta (h : Small φ) (x : ℝ) : Small (Maximal.move φ x) := h.sub (constant (φ x))

theorem innov_zero (h : Small φ) (x : ℝ) : (∫ y, innovation K φ x y ∂K x) = 0 := by
  unfold innovation
  rw [integral_sub ((h.delta x).integrable _) (integrable_const _),avg_const]
  exact sub_self _

theorem innov_sq (h : Small φ) (x : ℝ) :
    (∫ y, (innovation K φ x y)^2 ∂K x) ≤ ∫ y, (move φ x y)^2 ∂K x :=
  ((h.delta x).square_decomposition (K x)).trans_le (sub_le_self _ (sq_nonneg _))

theorem innov_fourth (h : Small φ) (x : ℝ) :
    (∫ y, (innovation K φ x y)^4 ∂K x) ≤ 16 * ∫ y, (move φ x y)^4 ∂K x :=
  (h.delta x).fourth_centered (K x)

theorem offset_fourth (h : Small φ) (x : ℝ) :
    (offset K φ x)^4 ≤ ∫ y, (move φ x y)^4 ∂K x :=
  (h.delta x).fourth_mean (K x)

end UV.MovingChargedDepth.Maximal
