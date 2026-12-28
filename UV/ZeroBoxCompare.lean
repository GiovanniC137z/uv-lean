import UV.ZeroBoxMotion
import UV.CTPhotonEnvelope

/-! A spatial cell comparison at a moving external transfer. The smallest nonzero lattice momentum controls the relative error in the singular factor. This gives an integrable comparison at the original continuous chord with the same external transfer. -/

noncomputable section
open MeasureTheory Filter Set UV.SectorPlane UV.CommonSink
open scoped Topology
namespace UV.BoxLimit

set_option maxHeartbeats 1200000

local notation "V" => OSFourSpace

open Real
variable {d a C : ℝ} (hd : 0<d) (hd' : d≤1) (ha : 0<a) (hc : 0≤C)

def factor (C a : ℝ) := exp (a*C)*(1+C)^2

include hd hc in
theorem near_inverse {x y : Spatial} (hx : Grid d x) (hy : y≠0)
    (h : ‖x-y‖ ≤ C*d) : ‖x‖⁻¹ ≤ (1+C)*‖y‖⁻¹ := by
  by_cases hz : x=0
  · rw [hz,norm_zero,inv_zero];positivity
  have he : ‖y‖≤‖x‖+C*d := by
    rw [norm_sub_rev] at h
    have hh := norm_sub_norm_le y x
    linarith
  rw [←div_eq_mul_inv,le_div_iff₀ (norm_pos_iff.mpr hy),←div_eq_inv_mul,
    div_le_iff₀ (norm_pos_iff.mpr hz)]
  nlinarith [mul_le_mul_of_nonneg_left (hx.gap hd hz) hc]

include hd hd' ha hc in
theorem near_weight {x y : Spatial} (hx : Grid d x) (hy : y≠0)
    (h : ‖x-y‖ ≤ C*d) (t : ℝ) :
    ctEnvelopeAt 2 a t ‖x‖ ≤ factor C a * ctEnvelopeAt 2 a t ‖y‖ := by
  have he : exp (-(a*‖x‖)) ≤ exp (a*C)*exp (-(a*‖y‖)) := by
    rw [←exp_add,exp_le_exp]
    have hh := norm_sub_norm_le y x
    rw [norm_sub_rev] at hh
    nlinarith [mul_le_mul_of_nonneg_left (show ‖y‖-‖x‖≤C from
      hh.trans (h.trans (mul_le_of_le_one_right hc hd'))) ha.le]
  have hi : 1+(‖x‖⁻¹)^2 ≤ (1+C)^2*(1+(‖y‖⁻¹)^2) := by
    have hh := pow_le_pow_left₀ (by positivity) (near_inverse hd hc hx hy h) 2
    rw [mul_pow] at hh
    nlinarith [sq_nonneg C]
  refine (mul_le_mul (div_le_div_of_nonneg_right he (by positivity)) hi
    (by positivity) (by positivity)).trans_eq ?_
  unfold factor ctEnvelopeAt
  ring

open UV.SectorPlane.CTPacketGraph
variable {E : Type} {n : ℕ} [Fintype E] [DecidableEq E]
  (G : CTPacketGraph E n) (R : WilsonIncidenceBasis G.Row)

include hd hd' ha in
theorem sample_weight {b : Fin n → V} (hb : ∀ i,Grid d (point (b i))) (z : Chart R)
    (i : E) (hi : point (R.flow b z i) ≠ 0) :
    ctEnvelope 2 a (R.flow b (sample d ∘ z) i) ≤
      factor (budget R) a*ctEnvelope 2 a (R.flow b z i) := by
  have hgrid := flow_grid G R hb (z:=sample d ∘ z) (fun _ => grid_sample _ _) i
  simp only [ctEnvelope,ordered_photon_chart_time,time_same]
  exact near_weight hd hd' ha (budget_nn R) hgrid hi (row_shift R hd b z i) _

end UV.BoxLimit