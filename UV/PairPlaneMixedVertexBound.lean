import UV.PairPlaneMixedPieceBound

/-! Sum all square-free words and their spin branches at fixed insertion length, uniformly throughout the common cube. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace RealInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.PairPlane.Rooted

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.ThermalPair.Duhamel UV.BoxLimit.Source
open UV.ChargedWord hiding degree heat cost term weight
open scoped Matrix.Norms.L2Operator
variable {j n d : ℕ}

def wordPrice (v : Word j n) := ∑ z : Split j, spinPrice v z
def vertexPrice (j n : ℕ) := ∑ v : Word j n, wordPrice v

theorem wordPrice_nn (v : Word j n) : 0 ≤ wordPrice v :=
  Finset.sum_nonneg fun _ _ => spinPrice_nn _ _

theorem vertexPrice_nn (j n : ℕ) : 0 ≤ vertexPrice j n :=
  Finset.sum_nonneg fun _ _ => wordPrice_nn _

theorem sum_estimate {ι : Type} [Fintype ι] (t : ℝ) (g : ι → Space j)
    (hg : ∀ i, Continuous (Function.uncurry (g i))) (c : ι → ℝ)
    (hc : ∀ i, 0 ≤ c i) {B : ℝ} (hb : 0 ≤ B)
    (h : ∀ i, amount t (g i) ≤ ENNReal.ofReal (c i * B)) :
    amount t (fun u k => ∑ i, g i u k) ≤ ENNReal.ofReal ((∑ i, c i) * B) := by
  apply (amount_sum t g hg).trans
  rw [Finset.sum_mul,ENNReal.ofReal_sum_of_nonneg (fun i _ => mul_nonneg (hc i) hb)]
  exact Finset.sum_le_sum fun i _ => h i

theorem insertion_amount (a : Axes n) (q : Wave n) (v : Word j n)
    {t : ℝ} (ht : 0 < t) (θ : Times n) :
    amount t (insertion a q v t θ) ≤
      ENNReal.ofReal (wordPrice v * ((∏ i, ‖q i‖) * (t^n/t^2))) := by
  unfold insertion
  by_cases hv : multilinear v
  · simp only [if_pos hv,wordPrice]
    refine sum_estimate (B := (∏ i, ‖q i‖) * (t^n/t^2)) t (fun z => piece a q v z t θ) ?_ (spinPrice v)
      (spinPrice_nn v) (by positivity) ?_
    · intro z
      have h := (piece_continuous a q v z).comp
        (show Continuous (fun p : Times j × Momentum => (t,θ,p)) by fun_prop)
      simp only [Function.comp_def] at h
      exact h
    · intro z
      rw [←mul_assoc]
      exact piece_amount a q hv z ht θ
  · simp only [if_neg hv,amount_zero]
    exact zero_le _

theorem vertex_amount (j : ℕ) (a : Axes n) (q : Wave n) {t : ℝ} (ht : 0 < t)
    (θ : Times n) :
    amount (j:=j) t (vertex a q t θ) ≤
      ENNReal.ofReal (vertexPrice j n * ((∏ i, ‖q i‖) * (t^n/t^2))) := by
  refine sum_estimate (B := (∏ i, ‖q i‖) * (t^n/t^2)) t (fun v : Word j n => insertion a q v t θ) ?_ wordPrice
    wordPrice_nn (by positivity) (fun v => insertion_amount a q v ht θ)
  intro v
  have h := (insertion_continuous a q v).comp
    (show Continuous (fun p : Times j × Momentum => (t,θ,p)) by fun_prop)
  simp only [Function.comp_def] at h
  exact h

end UV.PairPlane.Rooted
