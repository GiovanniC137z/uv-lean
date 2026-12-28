import UV.OpticalEndpointEndpoints
import UV.ClosedFinishKernel

/-! At both ends of the exact quartic interval the Green function controls its own ground-state weight. The second Green application recovers the regular tip power and the Dirichlet zero. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.SectorPlane UV.NeutralTipPair UV.MovingChargedDepth

namespace Gap
open ProbabilityTheory UV.NeutralTipCharge UV.OpticalCurrentCone

open private UV.OpticalPairVolume.outerSol from UV.NeutralTipGreen

def wall (r : ℝ) := r^2*(1-r)

theorem wall_pos {r : ℝ} (hr : r ∈ Ioo (0:ℝ) 1) : 0<wall r :=
  mul_pos (sq_pos_of_pos hr.1) (sub_pos.mpr hr.2)

theorem outer_bounds {x : ℝ} (hx : x∈Ioo (0:ℝ) 1) :
    (1-x)/3≤UV.OpticalPairVolume.outerSol x ∧ UV.OpticalPairVolume.outerSol x≤(1-x)*x⁻¹ := by
  have p:=hx.1
  have q:=hx.2
  unfold UV.OpticalPairVolume.outerSol
  constructor
  · have a:=one_lt_inv₀ p
    nlinarith [a.mpr q]
  · have z:=(mul_nonneg (sq_nonneg (1-x)) (show 0≤x+2 by positivity))
    field_simp
    nlinarith only [z]

theorem green_both {r s : ℝ} (hr : r∈Ioo (0:ℝ) 1) (hs : s∈Ioo (0:ℝ) 1) :
    wall r*wall s/3≤neutralGreen r s ∧ ‖neutralGreen r s‖≤wall r*s⁻¹ := by
  have a:=hr.1
  have b:=hs.1
  have h : max r s∈Ioo (0:ℝ) 1:=⟨lt_max_of_lt_left a,max_lt hr.2 hs.2⟩
  have z : 0<min r s:=lt_min a b
  have o:=outer_bounds h
  constructor
  · have q : r*s≤min r s := le_min
      (mul_le_of_le_one_right a.le hs.2.le) (mul_le_of_le_one_left b.le hr.2.le)
    have u : (1-r)*(1-s)≤1-max r s:= by
      rcases le_total r s with l|l
      · rw [max_eq_right l]
        exact mul_le_of_le_one_left (sub_nonneg.mpr hs.2.le) (sub_le_self _ a.le)
      rw [max_eq_left l]
      exact mul_le_of_le_one_right (sub_nonneg.mpr hr.2.le) (sub_le_self _ b.le)
    calc
      _ = (r*s)^2*((1-r)*(1-s)/3) := by unfold wall; ring
      _ ≤ _ := mul_le_mul (pow_le_pow_left₀ (by positivity) q 2)
        ((div_le_div_of_nonneg_right u (by norm_num : (0:ℝ)≤3)).trans o.1)
        (div_nonneg (mul_nonneg (sub_nonneg.mpr hr.2.le) (sub_nonneg.mpr hs.2.le)) (by norm_num))
        (sq_nonneg _)
  rw [Real.norm_of_nonneg (neutral_green_positive hr hs).1.le]
  calc
    _ ≤ r^2*((1-r)*s⁻¹) :=
      mul_le_mul (pow_le_pow_left₀ z.le (min_le_left ..) 2) (o.2.trans
        (mul_le_mul (sub_le_sub_left (le_max_left r s) 1) (inv_anti₀ b (le_max_right r s))
          (inv_pos.mpr h.1).le (sub_nonneg.mpr hr.2.le)))
        ((div_nonneg (sub_nonneg.mpr h.2.le) (by norm_num : (0:ℝ)≤3)).trans o.1) (sq_nonneg _)
    _ = wall r*s⁻¹ := by rw [wall,mul_assoc]

end Gap

end UV.OpticalMoment
