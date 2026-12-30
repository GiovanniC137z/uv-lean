import UV.MovingSeamMaxSmall

/-! The running maximum, stopped transform and coefficients in the pathwise estimate are bounded and measurable before taking expectations. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology InnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.MovingChargedDepth.Maximal

set_option maxHeartbeats 1300000

variable {s x y z v r R : ℝ}
variable {Ω : Type} [MeasurableSpace Ω]
namespace Grid
variable (G : Grid Ω) (D : Rule) (R : ℝ)

theorem at_m (i : ℕ) : Measurable (G.atTime i) :=
  (measurable_pi_apply _).comp (G.m i)

theorem jump_small (i : ℕ) : Small (G.jump D i) :=
  ⟨D.m.comp ((G.at_m i).prodMk (G.at_m (i+1))),D.K,fun _ => D.cap _ _⟩

theorem first_small (hR : 0 ≤ R) (i : ℕ) : Small (G.first D R i) :=
  ⟨((D.stop_m R i).comp (G.m i)).fst,R + D.K,fun _ =>
    (D.stop_bounds R hR i _).1.trans (D.stop_bounds R hR i _).2⟩

theorem peak_nonneg (hR : 0 ≤ R) (i : ℕ) (ω : Ω) : 0 ≤ G.peak D R i ω :=
  D.stop_nonneg R hR i _

theorem peak_small (hR : 0 ≤ R) (i : ℕ) : Small (G.peak D R i) := by
  refine ⟨((D.stop_m R i).comp (G.m i)).snd,R+D.K,fun ω => ?_⟩
  rw [abs_of_nonneg (G.peak_nonneg D R hR i ω)]
  exact (D.stop_bounds R hR i _).2

def account (s : ℝ) (i : ℕ) (ω : Ω) :=
  reserve s (G.first D R i ω) (G.peak D R i ω)

theorem account_small (hR : 0 ≤ R) (hs : 2 ≤ s) (i : ℕ) :
    Small (G.account D R s i) := by
  have x := G.first_small D R hR i
  have y := G.peak_small D R hR i
  have p := G.peak_nonneg D R hR i
  have z : 0 ≤ s := by linarith
  unfold account reserve
  simp only [div_eq_mul_inv]
  exact (((y.rpow_nn z p).mul (constant 2⁻¹)).sub
    (x.abs.mul (y.rpow_nn (by linarith : 0 ≤ s-1) p))).add ((constant (factor s)).mul (x.rpow z))

end Grid

namespace Rule
variable (D : Rule) (R : ℝ)

def price (s : ℝ) (i : ℕ) (h : History) :=
  linear s (D.stop R i h).1 (D.stop R i h).2 * D.gate R i (D.stop R i h).1

theorem price_small (hR : 0 ≤ R) (hs : 2 ≤ s) (i : ℕ) :
    Small (D.price R s i) := by
  have x : Small (fun h => (D.stop R i h).1) :=
    ⟨(D.stop_m R i).fst,R+D.K,fun h => (D.stop_bounds R hR i h).1.trans (D.stop_bounds R hR i h).2⟩
  have y : Small (fun h => (D.stop R i h).2) := by
    refine ⟨(D.stop_m R i).snd,R+D.K,fun h => ?_⟩
    rw [abs_of_nonneg (D.stop_nonneg R hR i h)]
    exact (D.stop_bounds R hR i h).2
  have z : Small (D.gate R i) := ⟨D.gate_m R i,1,D.gate_unit R i⟩
  have hp : 0 ≤ s-1 := by linarith
  exact (((constant (factor s*s)).mul (x.side.mul (x.rpow hp))).sub
    (x.side.mul (y.rpow_nn hp (D.stop_nonneg R hR i)))).mul (z.comp x.m)

def charge (s ε : ℝ) (i : ℕ) (h : History) :=
  largest s ε (D.stop R i h).2

theorem charge_m (s ε : ℝ) (i : ℕ) : Measurable (D.charge R s ε i) :=
  (measurable_const.max (D.stop_m R i).snd).pow_const _

theorem charge_cap (hR : 0 ≤ R) (hs : 2 ≤ s) {ε : ℝ} (he : 0 < ε) (i : ℕ) (h : History) :
    D.charge R s ε i h ∈ Icc 0 (largest s ε (R+D.K)) :=
  ⟨largest_nn s he _,largest_mono hs he (D.stop_bounds R hR i h).2⟩

end Rule

end UV.MovingChargedDepth.Maximal
