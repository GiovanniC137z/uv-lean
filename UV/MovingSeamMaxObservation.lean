import UV.MovingSeamMaxSupremum
import UV.MovingSeamMaxOrientation

/-! Path measurability of continuous-time suprema, including an arbitrary pair of endpoints. No preselected time grid restricts the supremum. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology InnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.MovingChargedDepth.Maximal

set_option maxHeartbeats 1300000

variable {s x y z v r R : ℝ}
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.ExpandedNeutralRadial
open scoped ComplexInnerProductSpace
open UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed UV.OpticalMoment
open UV.SectorPlane UV.NeutralTipPair UV.NeutralTipCharge UV.OpticalCurrentCone
open UV.OpticalMoment.Hopping
open ProbabilityTheory RadialCut
attribute [local instance] RadialCut.lawProb
variable {j : Gap.Sector} {a : Hopping.Free j} (f : Hopping.Profile a)
    (M : Model false) {T : ℝ}
variable {φ σ : ℝ → ℝ} {ε F η τ : ℝ}
variable {t : ℝ}
variable {E : Type} [NormedAddCommGroup E] {u : ℝ → E}

variable {Ω : Type} [TopologicalSpace Ω] [MeasurableSpace Ω] [OpensMeasurableSpace Ω]
    {U : Ω → ℝ → E}

theorem height_m (ht : 0 < T) (hu : ∀ p, Continuous (U p)) (hc : ∀ t, Continuous (fun p => U p t)) :
    Measurable (fun p => height T (U p)) := by
  apply LowerSemicontinuous.measurable
  intro p b hb
  obtain ⟨t,ht,he⟩ := height_at ht (hu p)
  have h : b < ‖U p t‖ := hb.trans_eq he
  filter_upwards [(hc t).norm.continuousAt.eventually (lt_mem_nhds h)] with q hq
  exact lt_of_lt_of_le hq (height_ge (hu q) ht)

theorem width_m (ht : 0 < T) (hu : ∀ p, Continuous (U p)) (hc : ∀ t, Continuous (fun p => U p t)) :
    Measurable (fun p => width T (U p)) := by
  apply LowerSemicontinuous.measurable
  intro p b hb
  obtain ⟨x,hx,y,hy,_,he⟩ := width_at ht (hu p)
  have h : b < ‖U p y-U p x‖ := hb.trans_eq he
  filter_upwards [((hc y).sub (hc x)).norm.continuousAt.eventually (lt_mem_nhds h)] with q hq
  exact lt_of_lt_of_le hq (width_ge (hu q) hx hy)

theorem joint_value (hc : Continuous φ) :
    Continuous (Function.uncurry (pathValue M φ)) := by
  exact hc.comp ((continuous_subtype_val.comp continuous_fst).eval continuous_snd)

theorem path_continuous (hc : Continuous φ) (p : M.Path) : Continuous (pathValue M φ p) :=
  hc.comp p.val.continuous

theorem path_at (hc : Continuous φ) (t : ℝ) :
    Continuous (fun p => pathValue M φ p t) :=
  hc.comp ((continuous_eval_const _).comp continuous_subtype_val)

theorem primitive_at (h : Weight M.T) (hc : Continuous φ) (t : ℝ) :
    Continuous (fun p => h.primitive (pathValue M φ p) t) := by
  have hi : Continuous (Function.uncurry (fun (p : M.Path) r => h.d r * pathValue M φ p r)) :=
    (h.smooth.comp continuous_snd).mul (joint_value M hc)
  exact ((continuous_const.mul (path_at M hc _)).sub (continuous_const.mul (path_at M hc _))).sub
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hi _ _)

end UV.MovingChargedDepth.Maximal
