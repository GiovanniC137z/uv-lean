import UV.OpticalEndpointKernel
import Mathlib.Analysis.Complex.RealDeriv

/-! The two columns away from the jump solve the same pointwise carrier equation. Integrate the one-sided onsite evolution before any absolute estimates. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open Real

set_option maxHeartbeats 1600000

namespace Flow

variable {V : ℝ→ℂ} {m T : ℝ}

def link (V : ℝ→ℂ) (i : Bool) (s : ℝ) := if i then conj (V s) else V s
def rate (m : ℝ) (i : Bool) := if i then m else -m

theorem d_in (m : ℝ) (v : Continuous V) (i : Bool) (t : ℝ) :
    HasDerivAt (incoming m V i)
      ((rate m i:ℂ)*incoming m V i t+link V i t*incoming m V (!i) t) t := by
  cases i
  · simpa [incoming,rate,link] using dx m v t
  · simpa [incoming,rate,link,add_comm] using dy m v t

theorem d_out (m T : ℝ) (v : Continuous V) (i : Bool) (t : ℝ) :
    HasDerivAt (outgoing m T V i)
      ((rate m i:ℂ)*outgoing m T V i t+link V i t*outgoing m T V (!i) t) t := by
  cases i
  · convert db m T v t using 1
    simp [rate,outgoing,link]
    ring
  · convert (da m T v t).neg using 1
    simp [rate,outgoing,link]
    ring

theorem past_d (m T : ℝ) (v : Continuous V) (i j : Bool) (s t : ℝ) :
    HasDerivAt (fun u=>past m T V i j u s)
      ((rate m i:ℂ)*past m T V i j t s+link V i t*past m T V (!i) j t s) t := by
  convert (((d_in m v i t).neg.mul_const (outgoingDual m T V j s)).div_const (y m V T)) using 1
  unfold past
  ring

theorem future_d (m T : ℝ) (v : Continuous V) (i j : Bool) (s t : ℝ) :
    HasDerivAt (fun u=>future m T V i j u s)
      ((rate m i:ℂ)*future m T V i j t s+link V i t*future m T V (!i) j t s) t := by
  convert ((d_out m T v i t).mul_const (incomingDual m V j s)).div_const (y m V T) using 1
  unfold future
  ring

theorem link_ct (v : Continuous V) (i : Bool) : Continuous (link V i) := by
  cases i
  · exact v
  · exact continuous_star.comp v

def decay (r s t : ℝ) : ℂ := exp (r*(s-t))

theorem decay_d (r s t : ℝ) :
    HasDerivAt (decay r s) (-(r:ℂ)*decay r s t) t := by
  convert ((((hasDerivAt_id' t).const_sub s).const_mul r).exp).ofReal_comp using 1
  simp [decay,mul_comm]

theorem incoming_step {F G : ℝ→ℂ} (r u v s : ℝ)
    (hf : ∀ t,HasDerivAt F ((r:ℂ)*F t+G t) t) (hg : Continuous G) :
    (∫ t in u..v,decay r s t*G t)=decay r s v*F v-decay r s u*F u := by
  have d (t : ℝ) : HasDerivAt (fun t=>decay r s t*F t) (decay r s t*G t) t := by
    convert (decay_d r s t).mul (hf t) using 1
    ring
  have c : Continuous (decay r s) := continuous_iff_continuousAt.mpr fun t=>(decay_d r s t).continuousAt
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _=>d t)
    ((c.mul hg).intervalIntegrable _ _)

theorem decay_same (r s : ℝ) : decay r s s=1 := by simp [decay]

end Flow

end UV.OpticalMoment
