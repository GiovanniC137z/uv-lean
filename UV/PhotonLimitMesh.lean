import UV.PhotonLimitInterval

/-! Rational time meshes and the two neighbors of an arbitrary positive time. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology RealInnerProductSpace ComplexConjugate ENNReal
namespace UV.PhotonLimit

set_option maxHeartbeats 1300000

open ProbabilityTheory
namespace Spectral


def gap (n:ℕ):ℝ:=1/((n+1:ℕ):ℝ)
theorem gap_pos (n:ℕ):0<gap n:=by unfold gap;positivity
theorem gaps:Tendsto gap atTop (𝓝 0):=by
  exact tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))

def slot (t:ℝ) (n:ℕ):=⌊t/gap n⌋₊
theorem lo {t:ℝ} (p:0≤t) (n:ℕ):(slot t n:ℝ)*gap n≤t:=
  (le_div_iff₀ (gap_pos n)).mp (Nat.floor_le (div_nonneg p (gap_pos n).le))
theorem hi (t:ℝ) (n:ℕ):t≤((slot t n+1:ℕ):ℝ)*gap n:=by
  rw [Nat.cast_succ]
  exact (div_lt_iff₀ (gap_pos n)).mp (Nat.lt_floor_add_one _)|>.le

theorem bracket {t:ℝ} (p:0≤t):
    Tendsto (fun n=>(slot t n:ℝ)*gap n) atTop (𝓝 t) ∧
    Tendsto (fun n=>((slot t n+1:ℕ):ℝ)*gap n) atTop (𝓝 t):=by
  have l:=gaps.const_sub t
  have u:=gaps.const_add t
  rw [sub_zero] at l
  rw [add_zero] at u
  constructor
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le l tendsto_const_nhds ?_ (lo p)
    intro n
    have q:=hi t n
    rw [Nat.cast_succ] at q
    change t-gap n≤_
    linarith
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds u (hi t) ?_
  intro n
  change ((slot t n+1:ℕ):ℝ)*gap n ≤ t+gap n
  rw [Nat.cast_succ,add_mul,one_mul]
  exact add_le_add_right (lo p n) _

end Spectral
end UV.PhotonLimit
