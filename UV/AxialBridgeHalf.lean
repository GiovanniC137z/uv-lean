import UV.AxialBridgeGrid
import UV.AxialBridgeDiagonal

/-! A half-bridge with the complementary return weight. Fixed dyadic observations have the exact heat diagonal law. -/

noncomputable section
open Real Set Filter MeasureTheory
open scoped ENNReal Topology InnerProductSpace
namespace UV.AxialBridge

open UV.OpticalPairVolume UV.NeutralTipCharge UV.OpticalCurrentCone UV.OpticalMoment.RadialCut
open UV.ContinueCollarHSIdentity (radialMeasure radial_measure_eq_open)
open UV.OpticalMoment (law)
open ProbabilityTheory
local notation "μ" => radialMeasure
local notation "J" => Ioo (0:ℝ) 1
local instance : IsFiniteMeasure radialMeasure := ⟨by simp [radialMeasure]⟩
attribute [local instance] lawProb
variable {r s h b t u T : ℝ}


def tilt (h : ℝ) (p : RadialHistory h) := remove (h+h)*D h (p.val 0) (p.val h)
def half (hh : 0<h) := (neutralContinuousRadialLaw hh).withDensity (tilt h)

theorem at_m (h t : ℝ) : Measurable (fun p : RadialHistory h => p.val t) :=
  ((continuous_eval_const _).comp continuous_subtype_val).measurable

theorem tilt_m (h : ℝ) : Measurable (tilt h) :=
  measurable_const.mul ((D_m h).comp ((at_m h 0).prodMk (at_m h h)))

theorem grid_law (hh : 0<h) (n i : ℕ) :
    (half hh).map (fun p => forward h n p i) = marginal (h+h) := by
  apply Measure.ext_of_lintegral
  intro f hf
  have m : Measurable (fun p => forward h n p i) := at_m _ _
  rw [lintegral_map hf m,half,lintegral_withDensity_eq_lintegral_mul _ (tilt_m h)
    (show Measurable (fun p => f (forward h n p i)) from hf.comp m),←marginal_read _ hf]
  have md : Measurable (fun p : RadialHistory h => D h (p.val 0) (p.val h)) :=
    (D_m h).comp ((at_m h 0).prodMk (at_m h h))
  have mk : Measurable (fun r => D (h+h) r r) :=
    (D_m _).comp (measurable_id.prodMk measurable_id)
  simp only [Pi.mul_apply,tilt,mul_assoc]
  rw [lintegral_const_mul _ (show Measurable (fun p => D h (p.val 0) (p.val h)*f (forward h n p i)) from
      md.mul (hf.comp m)),forward_read hh n i h hh f hf,lintegral_const_mul _ (mk.mul hf)]

instance half_finite (hh : 0<h) : IsFiniteMeasure (half hh) := by
  have m : Measurable (fun p => forward h 0 p 0) := at_m _ _
  have he := congrArg (fun ν => ν univ) (grid_law hh 0 0)
  dsimp only at he
  rw [Measure.map_apply m MeasurableSet.univ,preimage_univ] at he
  exact ⟨he.trans_lt (measure_lt_top _ _)⟩

end UV.AxialBridge
