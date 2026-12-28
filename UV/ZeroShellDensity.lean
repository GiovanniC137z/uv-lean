import UV.ZeroShellRadial
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-! Exact image of the two-body rest measure in squared mass. The radial Jacobian contributes r²/(8r) and the three-dimensional surface normalization is retained. -/

noncomputable section
open MeasureTheory Filter Set UV.SectorPlane
open scoped Topology ComplexConjugate RealInnerProductSpace
namespace UV.MassShell

set_option maxHeartbeats 900000

open UV.InvariantMass Real

def twoMass (m r : ℝ) := 4*(m^2+r^2)

theorem two_range (m : ℝ) : twoMass m '' Ioi 0 = Ioi (4*m^2) := by
  ext s
  constructor
  · rintro ⟨r,hr,rfl⟩
    change 4*m^2 < 4*(m^2+r^2)
    nlinarith [sq_pos_of_pos (show 0<r from hr)]
  · intro hs
    have h : 0<s/4-m^2 := by change 4*m^2<s at hs;linarith
    exact ⟨radius m s,sqrt_pos.mpr h,by rw [twoMass,radius,sq_sqrt h.le];ring⟩

theorem two_substitute (m : ℝ) (G : ℝ → ℝ) :
    (∫ s in Ioi (4*m^2),G s) = ∫ r in Ioi 0,8*r * G (twoMass m r) := by
  have hd (r : ℝ) : HasDerivAt (twoMass m) (8*r) r := by
    have h := (((hasDerivAt_id' r).pow 2).const_add (m^2)).const_mul 4
    convert h using 1
    simp
    <;> ring
  have hm : MonotoneOn (twoMass m) (Ioi 0) := by
    intro r hr s _ h
    exact mul_le_mul_of_nonneg_left (add_le_add_left
      (pow_le_pow_left₀ (le_of_lt hr) h 2) _) (by norm_num)
  rw [←two_range,integral_image_eq_integral_deriv_smul_of_monotoneOn
    measurableSet_Ioi (f':=fun x => 8*x) (fun r _ => (hd r).hasDerivWithinAt) hm]
  rfl

theorem two_density (L m w : ℝ) (F : ℝ → ℝ) :
    (∫ k : Spatial,w * singleWave L k^2 * F (twoMass m ‖k‖)) =
    ∫ s,massDensity L m w s * F s := by
  have he : (fun k : Spatial => w * singleWave L k^2 * F (twoMass m ‖k‖)) =
      fun k => w * waveRad L ‖k‖^2 * F (twoMass m ‖k‖) := rfl
  rw [he,integral_fun_norm_addHaar (E:=Spatial) volume
    (fun r => w * waveRad L r^2 * F (twoMass m r))]
  have hq : (∫ s,massDensity L m w s * F s) =
      ∫ s in Ioi (4*m^2),massDensity L m w s * F s := by
    rw [←integral_indicator measurableSet_Ioi]
    apply integral_congr_ae
    filter_upwards with s
    by_cases h : 4*m^2<s
    · rw [indicator_of_mem (show s∈Ioi (4*m^2) from h)]
    · rw [indicator_of_notMem (show s∉Ioi (4*m^2) from h),density_zero (le_of_not_gt h),zero_mul]
  rw [hq,two_substitute]
  simp only [finrank_euclideanSpace,Fintype.card_fin,Nat.reduceSub,nsmul_eq_mul,smul_eq_mul]
  rw [←integral_const_mul,←integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro r hr
  have hi : radius m (twoMass m r)=r := by
    rw [radius,twoMass,show 4*(m^2+r^2)/4-m^2=r^2 by ring,sqrt_sq (le_of_lt hr)]
  simp only [massDensity,hi,surface]
  ring

end UV.MassShell