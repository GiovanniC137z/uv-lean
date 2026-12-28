import UV.OpticalEndpointRotorIncrements

/-! Continuous lifts, constructed from the same isonormal process for every time. Variance is recorded before the factors of e, L and the inverse volume. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.SectorPlane UV.NeutralTipPair UV.MovingChargedDepth

namespace Rotor
open CircleClock ProbabilityTheory

variable {T : ℝ}

def feature (T : ℝ) (i : Fin 3) (t : ℝ) := sqrt (1/2) • intervalMode T i t

def motion (T : ℝ) (z : Noise) (i : Fin 3) (t : ℝ) :=
  sqrt (1/2)*(stretch (3*T) z (stamp (3*T) (start T i+t))-
    stretch (3*T) z (stamp (3*T) (start T i)))

theorem motion_c (T : ℝ) (z : Noise) (i : Fin 3) : Continuous (motion T z i) :=
  continuous_const.mul (((stretch (3*T) z).continuous.comp
    ((stamp_c _).comp (continuous_const.add continuous_id))).sub continuous_const)

theorem motion_m (T : ℝ) (i : Fin 3) :
    Measurable (fun q : Noise × ℝ=>motion T q.1 i q.2) := by
  have m (f : Noise × ℝ→ℝ) (h : Measurable f) :
      Measurable (fun q=>stretch (3*T) q.1 (stamp (3*T) (f q))) :=
    continuous_eval.measurable.comp
      ((stretch_m.comp (f:=fun q : Noise × ℝ=>(3*T,q.1)) (measurable_const.prodMk measurable_fst)).prodMk
        ((stamp_c _).measurable.comp h))
  exact measurable_const.mul ((m _ (measurable_const.add measurable_snd)).sub (m _ measurable_const))

theorem starts_at_zero (T : ℝ) (z : Noise) (i : Fin 3) : motion T z i 0=0 := by simp [motion]

theorem observe_motion (T : ℝ) (i : Fin 3) (t : ℝ) :
    ∀ᵐ z ∂noise,motion T z i t=z (feature T i t) := by
  have mult (v : CircleClock.V) : ∀ᵐ z ∂noise,z (sqrt (1/2) • v)=sqrt (1/2)*z v := by
    filter_upwards [linear_two (sqrt (1/2)) 0 v v] with z hz
    simpa using hz
  filter_upwards [mult (intervalMode T i t),sub_eval (spot (3*T) (start T i+t)) (spot (3*T) (start T i)),
    stretch_read (3*T) (stamp (3*T) (start T i+t)),stretch_read (3*T) (stamp (3*T) (start T i))]
    with z a b c d
  rw [motion,feature,a,intervalMode,b,c,d]
  rfl

theorem feature_pair (hT : 0<T) (i j : Fin 3) {s t : ℝ}
    (hs : s∈Icc (0:ℝ) T) (ht : t∈Icc (0:ℝ) T) :
    inner ℝ (feature T i s) (feature T j t)=if i=j then min s t else 0 := by
  rw [feature,feature,real_inner_smul_left,real_inner_smul_right,←mul_assoc,←sq,
    sq_sqrt (by norm_num),interval_pair hT i j hs ht]
  split <;> ring

end Rotor

end UV.OpticalMoment
