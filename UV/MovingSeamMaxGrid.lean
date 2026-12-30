import UV.MovingSeamMaxStop

/-! The stopped record bounds every prefix of the original transform after truncation. Adapted tests can read only the prefix supplied at the current time. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology InnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.MovingChargedDepth.Maximal

set_option maxHeartbeats 1300000

variable {s x y z v r R : ℝ}

variable {Ω : Type} [MeasurableSpace Ω]

structure Grid (Ω : Type) [MeasurableSpace Ω] where
  N : ℕ
  seq : ℕ → Ω → History
  m : ∀ i, Measurable (seq i)
  shift : ∀ i, i < N → ∀ ω, past (seq (i+1) ω) = seq i ω

namespace Grid
variable (G : Grid Ω) (D : Rule) (R : ℝ)

def atTime (i : ℕ) (ω : Ω) := G.seq i ω 0
def jump (i : ℕ) (ω : Ω) := D.change (G.atTime i ω) (G.atTime (i+1) ω)
def state (i : ℕ) (ω : Ω) := D.stop R i (G.seq i ω)
def first (i : ℕ) (ω : Ω) := (G.state D R i ω).1
def peak (i : ℕ) (ω : Ω) := (G.state D R i ω).2
def raw (i : ℕ) (ω : Ω) := ∑ k ∈ Finset.range i, D.w k * G.jump D k ω

theorem state_step {i : ℕ} (hi : i < G.N) (ω : Ω) :
    G.state D R (i+1) ω = D.step R i (G.state D R i ω) (G.atTime i ω) (G.atTime (i+1) ω) := by
  have hh : G.seq (i+1) ω 1 = G.seq i ω 0 := congrFun (G.shift i hi ω) 0
  rw [state,Rule.stop,hh,G.shift i hi ω]
  rfl

theorem first_step {i : ℕ} (hi : i < G.N) (ω : Ω) :
    G.first D R (i+1) ω = G.first D R i ω + D.gate R i (G.first D R i ω) * G.jump D i ω := by
  rw [first,G.state_step D R hi ω]
  rfl

theorem peak_step {i : ℕ} (hi : i < G.N) (ω : Ω) :
    G.peak D R (i+1) ω = max (G.peak D R i ω) |G.first D R (i+1) ω| := by
  simp only [peak,first,G.state_step D R hi ω,Rule.step]

theorem peak_mono {i j : ℕ} (hi : i ≤ j) (hj : j ≤ G.N) (ω : Ω) :
    G.peak D R i ω ≤ G.peak D R j ω := by
  induction j,hi using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih =>
    rw [G.peak_step D R hj ω]
    exact (ih (Nat.le_of_succ_le hj)).trans (le_max_left _ _)

theorem raw_eq {i : ℕ} (hi : i ≤ G.N) (ω : Ω) (hp : G.peak D R i ω < R) :
    G.raw D i ω = G.first D R i ω := by
  induction i with
  | zero => simp [raw,first,state,Rule.stop]
  | succ i ih =>
    have hl := Nat.le_of_succ_le hi
    have hc := (G.peak_mono D R (Nat.le_succ i) hi ω).trans_lt hp
    have h : |G.first D R i ω| < R := by
      rw [G.peak_step D R hi ω] at hp
      have hR : 0 ≤ R := (abs_nonneg _).trans ((le_max_right _ _).trans hp.le)
      exact (D.stop_bounds R hR i _).1.trans_lt hc
    rw [G.first_step D R hi ω,Rule.gate,if_pos h,← ih hl hc,raw,Finset.sum_range_succ]
    rfl

theorem clipped (hR : 0 ≤ R) {i : ℕ} (hi : i ≤ G.N) (ω : Ω) :
    min R |G.raw D i ω| ≤ G.peak D R G.N ω := by
  by_cases h : G.peak D R i ω < R
  · rw [G.raw_eq D R hi ω h]
    exact (min_le_right _ _).trans ((D.stop_bounds R hR i _).1.trans (G.peak_mono D R hi le_rfl ω))
  exact (min_le_left _ _).trans ((not_lt.mp h).trans (G.peak_mono D R hi le_rfl ω))

end Grid

end UV.MovingChargedDepth.Maximal
