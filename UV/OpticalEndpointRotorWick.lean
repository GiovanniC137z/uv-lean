import UV.OpticalEndpointRotorLift
import UV.OpticalEndpointRotorMark

/-! Full Wick recurrence for the free-end process at all finite lists of observation times. Its two-point function is the line used by the optical graph integral. -/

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

variable {T V₀ : ℝ}

def scaled (V₀ : ℝ) (q : Event T) (z : Noise) :=
  (sqrt V₀)⁻¹*motion T z q.1 q.2

def pointMode (V₀ : ℝ) (q : Event T) :=
  (sqrt V₀)⁻¹ • feature T q.1 q.2.val

def covariance (V₀ : ℝ) (q r : Event T) : ℝ :=
  if q.1=r.1 then min q.2.val r.2.val/V₀ else 0

theorem read_feature (V₀ : ℝ) (q : Event T) :
    scaled V₀ q=ᵐ[noise] fun z=>z (pointMode V₀ q) := by
  let v:=feature T q.1 q.2
  filter_upwards [linear_two (sqrt V₀)⁻¹ 0 v v,observe_motion T q.1 q.2] with z h a
  rw [scaled,a]
  simpa only [zero_smul,add_zero,zero_mul] using h.symm

theorem point_inner (hT : 0<T) (hV : 0<V₀) (q r : Event T) :
    Q.entry (pointMode V₀ q) (pointMode V₀ r)=covariance V₀ q r := by
  change inner ℝ _ _=_
  rw [pointMode,pointMode,real_inner_smul_left,real_inner_smul_right,←mul_assoc,←sq,
    inv_pow,sq_sqrt hV.le,feature_pair hT q.1 r.1 q.2.property r.2.property,covariance]
  split <;> ring

theorem full_wick (hT : 0<T) (hV : 0<V₀) :
    OSWickMoments noise (scaled (T:=T) V₀) (covariance V₀) := by
  have w := (osPositiveProcess_wick Q noise cylindrical).reindex (pointMode (T:=T) V₀)
  let F : Event T→Noise→ℝ := fun i z=>z (pointMode V₀ i)
  have k : (fun i j : Event T=>Q.entry (pointMode V₀ i) (pointMode V₀ j))=covariance V₀ :=
    funext fun i=>funext fun j=>point_inner hT hV i j
  rw [k] at w
  have eq (l : List (Event T)) : osMonomial (scaled V₀) l =ᵐ[noise] osMonomial F l := by
    induction l with
    | nil=>exact EventuallyEq.rfl
    | cons i l ih=>exact (read_feature V₀ i).mul ih
  exact ⟨fun l=>(w.integrable l).congr (eq l).symm,
    fun n l h=>(integral_congr_ae (eq l)).trans (w.moment n l h)⟩

theorem spectral_covariance (V₀ : ℝ) (q r : Event T) :
    (∫ ν,omegaRotorLine q.1 r.1 V₀ q.2 r.2 ν)=(covariance V₀ q r:ℂ) :=
  omega_rotor_line_covariance _ _ q.2.property.1 r.2.property.1

end Rotor

end UV.OpticalMoment
