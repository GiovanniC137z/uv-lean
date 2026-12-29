import UV.OpticalEndpointFormPenalty
import UV.OpticalEndpointFormExponential

/-! Splitting the radial interval pays for the regularized exponential independently of the small parameter. The near-tip constant comes from the strict angular inequality. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.WilsonForm

set_option maxHeartbeats 1300000

namespace Decay
open Band
variable {c ε:ℝ}

def signal (c ε θ r:ℝ):=θ/r^8*ag c ε r^2
theorem signal_m (c ε θ:ℝ):Measurable (signal c ε θ):=by unfold signal ag;fun_prop

theorem lower_bound {L:ℝ→ℝ} {B J E:ℝ} (a:0≤c) (n:0≤B)
    (near:Tendsto (fun r=> (L r-E)*r^8) (𝓝[>] (0:ℝ)) (𝓝 J)) (z:9*c^2<J)
    (floor:∀ r∈interval,-B≤(L r-E)*r^8):
    ∃ θ D:ℝ,0<θ ∧ ∀ ε:ℝ,∀ h:0<ε,∀ r∈interval,
      signal c ε θ r≤price (exponential a h) L E D r:=by
  obtain ⟨K,k,u⟩:=exists_between z
  have v:0≤K:=(by positivity:0≤9*c^2).trans k.le
  obtain ⟨δ,l,good⟩:=mem_nhdsGT_iff_exists_Ioo_subset.mp (near.eventually (lt_mem_nhds u))
  change 0<δ at l
  let D:=(B+K)/δ^8*exp (c/δ^3)^2
  have dn:0≤D:=by unfold D;positivity
  refine ⟨K-9*c^2,D,sub_pos.mpr k,fun ε h r hr=>?_⟩
  have w:=derivative_cost c h hr.1
  change (K-9*c^2)/r^8*ag c ε r^2≤(L r-E)*ag c ε r^2-deriv (ag c ε) r^2+D
  have m:0<r:=hr.1
  have g:K/r^8*ag c ε r^2≤(L r-E)*ag c ε r^2+D:=by
    by_cases t:r<δ
    · have j:K<(L r-E)*r^8:=good ⟨m,t⟩
      exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_right
        ((div_lt_iff₀ (by positivity)).mpr j).le (sq_nonneg _)) dn
    have rδ:=le_of_not_gt t
    have d₁:=div_le_div_of_nonneg_left (show 0≤B+K by positivity) (pow_pos l 8)
      (pow_le_pow_left₀ l.le rδ 8)
    have d₂:=(ag_cap a l (rδ.trans (le_add_of_nonneg_right h.le)) (ε:=ε))
    have d₃:K/r^8-(L r-E)≤(B+K)/δ^8:=by
      have o: -B/r^8≤L r-E:=(div_le_iff₀ (by positivity)).mpr (floor r hr)
      apply le_trans _ d₁
      rw [add_div];rw [neg_div] at o
      linarith
    apply sub_le_iff_le_add'.mp
    rw [←sub_mul]
    exact mul_le_mul d₃ (pow_le_pow_left₀ (exp_pos _).le d₂ 2) (sq_nonneg _) (by positivity)
  rw [sub_div]
  linarith only [g,w]

end Decay

end UV.WilsonForm
