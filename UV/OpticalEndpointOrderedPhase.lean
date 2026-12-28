import UV.OpticalEndpointOrderedImages

/-! A measurable lifted phase on a spatial chord including the difference of the temporal primitives. Reversal conjugates the sum over all actual windings. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.SectorPlane UV.NeutralTipPair UV.MovingChargedDepth

open Product
namespace Model
variable {cal : Bool} (M : Model cal)
open CircleClock RadialCut ProbabilityTheory
attribute [local instance] RadialCut.lawProb radial_stationary


abbrev Address := ℝ × Spatial × Spatial
structure Flux where
  dose : Address→LiftIndex→ℝ
  m : ∀ n, Measurable (fun a=>dose a n)
  rev : ∀ t x y n, dose (t,y,x) (-n)= -dose (t,x,y) n

variable (p:M.Path) (A:Flux) (e:ℝ)
def lapseAt (t:ℝ) := M.spread (p.val (M.clip t))
theorem lapseAt_pos (t:ℝ) : 0<M.lapseAt p t :=
  M.spread_pos (p.property _ (M.clip_in _))
def oneImage (a:Address) (k:LiftIndex) : ℂ :=
  ((M.g*M.liftedDensity (M.lapseAt p a.1) a.2.1 a.2.2 k:ℝ):ℂ)*
    Complex.exp (Complex.I*((e*A.dose a k:ℝ):ℂ))

def allImages (a:Address) := ∑' k,M.oneImage p A e a k

theorem oneImage_abs (a:Address) (k:LiftIndex) :
    ‖M.oneImage p A e a k‖=|M.g| * M.liftedDensity (M.lapseAt p a.1) a.2.1 a.2.2 k := by
  rw [oneImage,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_mul,
    abs_of_nonneg (M.lifted_nn ..),Complex.norm_exp]
  simp

theorem oneImage_sum (a:Address) :
    Summable (fun n=>‖M.oneImage p A e a n‖) := by
  simp_rw [M.oneImage_abs]
  exact (M.lifted_sum (M.lapseAt_pos p _) _ _).mul_left _

theorem images_abs (t:ℝ) (x y:Spatial) :
    ‖M.allImages p A e (t,x,y)‖≤|M.g| * M.images (M.lapseAt p t) x y := by
  refine (norm_tsum_le_tsum_norm (M.oneImage_sum p A e (t,x,y))).trans_eq ?_
  simp only [M.oneImage_abs,tsum_mul_left]
  rfl

theorem oneImage_rev (t:ℝ) (x y:Spatial) (k:LiftIndex) :
    M.oneImage p A e (t,y,x) (-k)=conj (M.oneImage p A e (t,x,y) k) := by
  have h:x-y+M.cover (-k)= -(y-x+M.cover k):=by rw [M.cover_neg];abel
  simp only [oneImage,liftedDensity,twoBandDisplacementDensity,h,norm_neg,A.rev,
    map_mul,Complex.conj_ofReal,←Complex.exp_conj,Complex.conj_I,mul_neg,Complex.ofReal_neg,neg_mul]

theorem images_rev (t:ℝ) (x y:Spatial) :
    M.allImages p A e (t,y,x)=conj (M.allImages p A e (t,x,y)) := by
  rw [allImages,allImages,←(Equiv.neg LiftIndex).tsum_eq (M.oneImage p A e (t,y,x)),Complex.conj_tsum]
  exact tsum_congr (fun _=>M.oneImage_rev ..)

end Model

end UV.OpticalMoment
