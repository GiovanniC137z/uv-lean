import UV.ZeroCollarRank
import UV.ZeroCollarMatch

/-! Rank comparison with the sum of constant right-endpoint wells. The two extra slots per cell account for all cut points even when some are shared. -/

noncomputable section
open Real Set Filter MeasureTheory UV.CollarEigenmode
open UV.ContinueCollarHSIdentity (radialMeasure radial_measure_eq_open)
open scoped NNReal Topology InnerProductSpace
namespace UV.QuarticTrace

set_option maxHeartbeats 1200000

variable {x w : ℝ} {n : ℕ}

def price (n : ℕ) (V : ℝ) (k : ℕ) := (π*n*(k:ℝ))^2+V

def budget (n : ℕ) (w V : ℝ) := ⌊√(w-V)/(π*n)⌋₊+1

theorem budget_pos (n : ℕ) (w V : ℝ) : 0<budget n w V := Nat.succ_pos _

theorem above_budget (hn : 0<n) (w V : ℝ) : w<price n V (budget n w V) := by
  have hp : 0<π*n := by positivity
  have h : √(w-V)<π*n*(budget n w V:ℝ) := by
    rw [mul_comm]
    apply (div_lt_iff₀ hp).mp
    simp only [budget,Nat.cast_add,Nat.cast_one]
    exact Nat.lt_floor_add_one _
  have hs := pow_lt_pow_left₀ h (sqrt_nonneg _) (by decide : (2:ℕ)≠0)
  unfold price
  by_cases h₀ : 0≤w-V
  · rw [Real.sq_sqrt h₀] at hs
    linarith
  linarith [sq_nonneg (π*n*(budget n w V:ℝ))]

theorem below_budget (hn : 0<n) {V : ℝ} {k : ℕ} (hk : k+1<budget n w V) :
    price n V (k+1)≤w := by
  have hp : 0<π*n := by positivity
  have h : k+1≤⌊√(w-V)/(π*n)⌋₊ := Nat.le_of_lt_succ hk
  have h₁ : π*n*((k+1:ℕ):ℝ)≤√(w-V) := by
    rw [mul_comm]
    exact (le_div_iff₀ hp).mp ((Nat.cast_le.mpr h).trans (Nat.floor_le (by positivity)))
  have h₂ : 0<w-V := Real.sqrt_pos.mp (lt_of_lt_of_le (by positivity) h₁)
  have hs := pow_le_pow_left₀ (by positivity) h₁ 2
  rw [Real.sq_sqrt h₂.le] at hs
  exact (le_sub_iff_add_le.mp hs)

def cheap (n : ℕ) (V : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => 0
  | k+2 => price n V (k+1)

def right_cost (x : ℝ) (n : ℕ) (p : Fin n × ℕ) :=
  cheap n (wall x (edge n (p.1.val+1))) p.2

theorem counting (B : Tower x) (hx : 0≤x) (hn : 0<n) : Ranks B.rate (right_cost x n) := by
  classical
  intro s w hw hs
  let V := fun i : Fin n => wall x (edge n (i.val+1))
  let k := fun i => budget n w (V i)
  have h := rank_upper B hx hn k (fun i => budget_pos _ _ _) s hs (fun i =>
    above_budget hn _ (V i))
  let p : Nodes k ↪ Fin n × ℕ := ⟨fun a => (a.1,a.2.val),by
    rintro ⟨i,j⟩ ⟨l,m⟩ he
    obtain ⟨e,h'⟩ := Prod.mk.inj he
    change i=l at e
    subst l
    change j.val=m.val at h'
    rw [Fin.ext h']⟩
  refine ⟨Finset.univ.map p,by simpa only [Finset.card_map,Finset.card_univ] using h,?_⟩
  intro a ha
  obtain ⟨⟨i,j⟩,_,rfl⟩ := Finset.mem_map.mp ha
  change cheap n (V i) j.val≤w
  have hj := j.isLt
  match h₂ : j.val with
  | 0 => exact hw
  | 1 => exact hw
  | d+2 =>
    apply below_budget hn
    change d+1<k i
    omega

end UV.QuarticTrace