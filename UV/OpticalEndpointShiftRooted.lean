import UV.OpticalEndpointShiftLog
import UV.OpticalEndpointShiftAlternating

/-! The two choices of the rooted hop are the off-diagonal responses. The free term vanishes for both orientations. -/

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
variable (M : Model false)
open CircleClock RadialCut ProbabilityTheory
attribute [local instance] RadialCut.lawProb radial_stationary


open Flow
variable {V:ℝ→ℂ}

theorem flip_scale (i:Bool) (r:ℝ) (w:ℂ) :
    flipEntry i ((r:ℂ)*w)=r*flipEntry i w := by
  cases i <;> simp [flipEntry]

theorem hop_scale (V:ℝ→ℂ) (r:ℝ) (j:Bool) (s:ℝ) (n:ℕ) (x:Fin n→ℝ) (i:Bool) (t:ℝ) :
    M.rawString (vary V r) j s n x i t=(r:ℂ)^n*M.rawString V j s n x i t := by
  induction n generalizing i t with
  | zero=>simp [rawString]
  | succ n ih=>
    rw [rawString,rawString,ih,pow_succ,show vary V r (x 0)=(r:ℂ)*V (x 0) from rfl,flip_scale]
    ring

theorem jet_scale (V:ℝ→ℂ) (r:ℝ) (j:Bool) (s:ℝ) (n:ℕ) (i:Bool) (t:ℝ) :
    M.jet (vary V r) j s n i t=(r:ℂ)^n*M.jet V j s n i t := by
  simp_rw [jet,M.hop_scale,integral_const_mul]

def rooted (V:ℝ→ℂ) (n:ℕ) (t:ℝ) :=
  -(V t*M.jet V false t (n+1) true t+conj (V t)*M.jet V true t (n+1) false t)

theorem shifted_green (v:Continuous V) (b:∀ t,‖V t‖≤|M.g|) (small:2*|M.g|<M.m)
    (j:Bool) {r t:ℝ} (hr:r∈Icc (0:ℝ) 1) (ht:t∈Icc (0:ℝ) M.T) :
    HasSum (fun n=>(r:ℂ)^(n+1)*M.jet V j t (n+1) (!j) t)
      (green M.m M.T (vary V r) (!j) j t t) := by
  have g (s:ℝ) : ‖vary V r s‖≤|M.g|:=by
    rw [vary,norm_mul,Complex.norm_real,Real.norm_of_nonneg hr.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) hr.2).trans (b s)
  have h:=M.neumann_exact (vary_ct v r) g small j ht (!j) ht (.inr (.inl (by cases j <;> decide)))
  have a:=(hasSum_nat_add_iff' 1).mpr h
  simpa only [Finset.sum_range_one,M.jet_zero,Bool.not_eq_self,if_false,mul_zero,sub_zero,
    M.jet_scale,exactColumn] using a

theorem root_series (v:Continuous V) (b:∀ t,‖V t‖≤|M.g|) (small:2*|M.g|<M.m)
    {r t:ℝ} (hr:r∈Icc (0:ℝ) 1) (ht:t∈Icc (0:ℝ) M.T) :
    HasSum (fun n=>(r:ℂ)^(n+1)*M.rooted V n t) (response M.m M.T V r t) := by
  have u:=((M.shifted_green v b small false hr ht).mul_left (V t)).add
    ((M.shifted_green v b small true hr ht).mul_left (conj (V t)))
  apply u.neg.congr
  intro n
  simp only [rooted,Bool.not_false,Bool.not_true]
  ring_nf

end Model

end UV.OpticalMoment
