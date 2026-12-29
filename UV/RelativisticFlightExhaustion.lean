import UV.RelativisticFlightTruncate
import UV.RelativisticFlightNoiseLimit

/-! Mean-square convergence of finite Poisson trajectories to the marked flight. The position in each phase changes with the truncation, so this is stronger than convergence of a single series with its limiting positions frozen. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.Flight

set_option maxHeartbeats 1300000

open UV.SectorPlane ProbabilityTheory
open scoped NNReal RealInnerProductSpace Classical
local notation "S" => Spatial

variable {p e:S} {W:Visit→ℂ} {m T:ℝ}
def errorMark (p e:S) (W:Visit→ℂ) (n:ℕ) (j:Slot) (w:Track):=
  prefixMark p e W n j w-horizontal p e W j w

theorem error_sum (hm:0<m) (T:ℝ) (h:‖e‖≤1) (o:⟪p,e⟫=0)
    (a:Measurable W) (b:∀ x,‖W x‖≤1) (n:ℕ):
    ∀ᵐ w ∂law m T,(Summable fun s=>segment (errorMark p e W n) s w) ∧
      packet (errorMark p e W n) w=packet (prefixMark p e W n) w-current p e W w:=by
  filter_upwards [current_sum hm T h o a b] with w j
  have d (s):segment (errorMark p e W n) s w=
      segment (prefixMark p e W n) s w-segment (horizontal p e W) s w:=by
    simp [segment,errorMark,Finset.sum_sub_distrib]
  simp only [packet,current,d]
  exact ⟨(prefix_sum _ _ _ n w).sub j,(prefix_sum _ _ _ n w).tsum_sub j⟩

theorem error_bound (h:‖e‖≤1) (b:∀ x,‖W x‖≤1) (n:ℕ) (j:Slot) (w:Track):
    ‖errorMark p e W n j w‖≤2*‖jump j w‖:=by
  have u:‖ray p e (jump j w)‖≤‖jump j w‖:=
    (mul_le_mul_iff_right₀ (L_pos _)).mp (raised_le h ..)
  rw [two_mul]
  refine (norm_sub_le ..).trans (add_le_add ?_ ?_)
  · unfold prefixMark
    split
    · rw [norm_mul,norm_mul,cis_norm,mul_one]
      exact (mul_le_of_le_one_left (norm_nonneg _) (b _)).trans u
    rw [norm_zero];positivity
  rw [marked_size]
  exact (mul_le_of_le_one_right (norm_nonneg _) (b _)).trans u

theorem current_exhaustion (hm:0<m) (T:ℝ) (h:‖e‖≤1) (o:⟪p,e⟫=0)
    (a:Measurable W) (b:∀ x,‖W x‖≤1):
    Tendsto (fun n=>∫⁻ w,‖packet (prefixMark p e W n) w-current p e W w‖ₑ^2 ∂law m T)
      atTop (𝓝 0):=by
  have gm (n j):Measurable (errorMark p e W n j):=(prefix_m a _ _ _ _).sub (horizontal_m a _ _ _)
  have go (n):OddAt (change p) (errorMark p e W n):=by
    intro i j w
    simp only [errorMark,prefix_odd o W n i j w,horizontal_odd o W i j w]
    split <;> ring
  have l:∀ᵐ w ∂law m T,∀ j,Tendsto (fun n=>errorMark p e W n j w) atTop (𝓝 0):=by
    filter_upwards [prefix_limit hm T p e W] with w hw
    intro j
    simpa [errorMark] using (hw j).sub_const (horizontal p e W j w)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (active_limit hm gm (error_bound h b) l) (fun _=>bot_le) fun n=>?_
  have s:=error_sum hm T h o a b n
  refine le_trans (le_of_eq (lintegral_congr_ae ?_)) (active_estimate (gm n) (go n)
    (s.mono fun _ y=>y.1))
  filter_upwards [s] with w hw
  rw [hw.2,ENNReal.ofReal_pow (norm_nonneg _),ofReal_norm_eq_enorm]


end UV.Flight
