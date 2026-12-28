import UV.OpticalEndpointInfiniteCaps
import UV.OpticalEndpointInfiniteSplit

/-! An auxiliary positive integrable factor permits the incidence-tree estimate on the four-coordinate chart. It will be divided out before adding the physical independent frequencies. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.SectorPlane UV.NeutralTipPair

namespace ContinuousLoop

def aux (x : ℝ) := (1+x^2)⁻¹
def under (h : ℝ) (q : OSFourSpace) := aux (q 0)*cap h ‖space q‖
def through {E : Type} (h : ℝ) (_ : E) (s d : Bool) (q : OSFourSpace) :=
  aux (q 0)*price h s d ‖space q‖

theorem aux_pos (x : ℝ) : 0<aux x := by unfold aux;positivity
theorem aux_le (x : ℝ) : aux x≤1 := inv_le_one_of_one_le₀ (le_add_of_nonneg_right (sq_nonneg _))
theorem aux_m : Measurable aux := by unfold aux;fun_prop
theorem space_m : Measurable space := measurable_snd.comp orderedPhotonChart.measurable

theorem under_integrable {h : ℝ} (hh : 0<h) : Integrable (under h) :=
  ordered_photon_chart_preserving.integrable_comp_of_integrable
    (integrable_inv_one_add_sq.mul_prod (cap_integrable hh))

theorem through_input (E : Type) {h : ℝ} (hh : 0<h) : CTPacketInput (through (E:=E) h) := by
  have m : Measurable (fun q:OSFourSpace => aux (q 0)) := aux_m.comp (measurable_fst.comp orderedPhotonChart.measurable)
  refine ⟨fun _ s d=>m.mul ((price_m h s d).comp space_m.norm),fun δ hd=>
    ⟨under h,limit δ,m.mul ((cap_m h).comp space_m.norm),under_integrable hh,
    fun q=>mul_nonneg (aux_pos _).le (cap_nn _ (norm_nonneg _)),zero_le_one.trans (limit_one δ),?_⟩⟩
  intro e s d q i j a b
  have u (k : Bool) : aux (q 0)*(if k then limit δ else cap h ‖space q‖) ≤
      if k then limit δ else under h q := by
    split
    · exact mul_le_of_le_one_left (zero_le_one.trans (limit_one δ)) (aux_le _)
    · exact le_rfl
  rw [through,sq_abs,mul_pow]
  refine (mul_le_mul_of_nonneg_left
    (spatial_caps hh (norm_nonneg (space q)) hd s d i j a b) (sq_nonneg _)).trans ?_
  rw [sq,mul_mul_mul_comm]
  have t := zero_le_one.trans (limit_one δ)
  have p := cap_nn h (norm_nonneg (space q))
  have y:0≤aux (q 0):=(aux_pos _).le
  exact mul_le_mul (u i) (u j) (mul_nonneg y (by split <;> assumption))
    ((mul_nonneg y (by split <;> assumption)).trans (u i))

end ContinuousLoop

end UV.OpticalMoment
