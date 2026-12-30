import UV.NeighborBridge
import Mathlib.Analysis.Complex.LocallyUniformLimit

/-! At each isolated pole the deleted series is holomorphic. The Laurent coefficient comes from exactly one level. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace UV.LateFinish.Neighbor
variable {μ b : ℝ}


theorem deleted (hm : 0<μ) (hb : 0<b) (k : ℕ) :
    let z : ℂ := -(S μ b k:ℂ)
    let F := fun w => ∑' n,restrict μ b (fun n => n≠k) n w
    DifferentiableAt ℂ F z ∧
    ∀ᶠ w in 𝓝 z,(∑' n,piece μ b n w) = piece μ b k w+F w := by
  intro z F
  have hA (n) (hn : n≠k) : z+S μ b n≠0 := by
    unfold z
    rw [neg_add_eq_sub,sub_ne_zero]
    exact fun h => hn ((higher hm hb).injective (Complex.ofReal_injective h))
  obtain ⟨h,d,hd,g,hg,hg'⟩ := local_series hm hb (A:=fun n => n≠k) hA
  refine ⟨h,?_⟩
  filter_upwards [Metric.ball_mem_nhds z hd] with w hw
  have hs : Summable (fun n => restrict μ b (fun n => n≠k) n w) :=
    hg.of_norm_bounded (fun n => hg' n w hw)
  refine HasSum.tsum_eq (((hasSum_ite_eq k (piece μ b k w)).add hs.hasSum).congr_fun ?_)
  intro n
  by_cases hnk : n=k <;> simp [restrict,hnk]

theorem double_pole (hm : 0<μ) (hb : 0<b) (k : ℕ) (C r : ℝ) :
    let z : ℂ := -(S μ b k:ℂ)
    Tendsto (fun w => (w-z)^2 * response μ b C r w)
      (𝓝[≠] z) (𝓝 ((4*C*r*b^2*(k+1)*(a μ b k+a μ b (k+1))/
        ((a μ b k)^2*(a μ b (k+1))^2) : ℝ):ℂ)) := by
  intro z
  let F := fun w => ∑' n,restrict μ b (fun n => n≠k) n w
  let G := fun w => ((C*r:ℝ):ℂ) * ((P μ b k:ℂ)*(w-z)+(Q μ b k:ℂ)+(w-z)^2*F w)
  obtain ⟨hd,he⟩ := deleted hm hb k
  have hc : ContinuousAt F z := hd.continuousAt
  have cg : ContinuousAt G z := by unfold G; fun_prop
  have hg : G z = ((4*C*r*b^2*(k+1)*(a μ b k+a μ b (k+1))/
        ((a μ b k)^2*(a μ b (k+1))^2) : ℝ):ℂ) := by
    simp only [G,sub_self,zero_pow (by decide : 2≠0),zero_mul,mul_zero,zero_add,add_zero,
      ←Complex.ofReal_mul]
    congr 1
    unfold Q MagneticTail.double
    ring
  rw [←hg]
  apply cg.continuousWithinAt.congr'
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds he] with w hw hw'
  have hne := sub_ne_zero.mpr (show w≠z from hw)
  unfold response
  rw [hw']
  symm
  change (w-z)^2 * (((C*r:ℝ):ℂ) * (piece μ b k w + F w))=G w
  unfold piece G
  rw [show w+(S μ b k:ℂ)=w-z by simp [z]]
  field_simp

theorem no_simple {C r : ℝ} (hm : 0<μ) (hb : 0<b) (hC : 0<C) (hr : 0<r) (k : ℕ)
    (H : ℂ → ℂ) (hc : ContinuousAt H (-(S μ b k:ℂ))) :
    let z := -(S μ b k:ℂ)
    ¬∃ L : ℂ, Tendsto (fun w => (w-z) * (response μ b C r w + H w)) (𝓝[≠] z) (𝓝 L) := by
  intro z
  rintro ⟨L,h⟩
  have hz : Tendsto (fun w : ℂ => w-z) (𝓝[≠] z) (𝓝 0) := by
    have hi : Tendsto (fun w : ℂ => w) (𝓝[≠] z) (𝓝 z) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    simpa using hi.sub_const z
  have hc' : Tendsto H (𝓝[≠] z) (𝓝 (H z)) := hc.continuousWithinAt
  have hh : Tendsto (fun w => (w-z)^2 * response μ b C r w) (𝓝[≠] z) (𝓝 0) := by
    have h' := (hz.mul h).sub ((hz.pow 2).mul hc')
    rw [zero_mul,zero_pow (by decide : 2≠0),zero_mul,sub_zero] at h'
    exact h'.congr (fun w => by ring)
  have he := tendsto_nhds_unique (double_pole hm hb k C r) hh
  have ha := pos hm hb k
  have hh' := pos hm hb (k+1)
  exact Complex.ofReal_ne_zero.mpr (by positivity) he

end UV.LateFinish.Neighbor
