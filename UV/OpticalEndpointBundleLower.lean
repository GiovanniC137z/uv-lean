import UV.OpticalEndpointBundleNonempty
import UV.OpticalEndpointBundleMinor

/-! The mixed determinant minus its vacuum term is reflection positive for every measurable Hilbert–Schmidt family. The bound on nonempty sums is used only with truncated tests. -/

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


open Magnetic
variable {H:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {J:Type} [DecidableEq J] [Countable J] (d:HilbertBasis J ℂ H)
  (U:M.half.History→H→L[ℂ]H) (a:Action U)

variable (h:∀ x,Summable (fun i=>‖U x (d i)‖^2))

def gramExcess (q:M.History) := mixed d (U (M.segment false q)) (U (M.segment true q))-1

include a h
theorem excess_good : M.reflGood (M.gramExcess d U) := by
  let c:=fun x=>gramPrice d (U x)
  have m:Measurable c:=by
    unfold c gramPrice
    apply Measurable.exp
    apply measurable_of_tendsto_metrizable' (atTop:Filter (Finset J))
      (fun s=>Finset.measurable_sum s (fun i _=>(a (d i)).norm.measurable.pow_const 2))
    exact tendsto_pi_nhds.mpr fun x=>(h x).hasSum
  let E (s:Finset (Finset J)) (q:M.History):=
    nonemptySum d (U (M.segment false q)) (U (M.segment true q)) s
  apply M.refl_limit (A:=c) E
  · exact fun s=>M.refl_sum (s.erase ∅) (M.minorPath d U)
      (fun i x=>expense d (U x) i) (fun i _=>M.minor_good d U a i) (fun i _=>M.minor_price d U a i)
  · exact fun s=>⟨m,fun x=>exp_nonneg _,fun q=>nonempty_bound d _ _ (h _) (h _) s⟩
  exact fun q=>nonempty_limit d _ _ (h _) (h _)

theorem gram_comparison {f:M.half.History→ℂ} (m:Measurable f)
    (i:Integrable (M.reflected f) M.geometry)
    {F:M.History→ℂ} (j:Integrable F M.geometry)
    (e:∀ᵐ q ∂M.geometry,F q=M.reflected f q*
      mixed d (U (M.segment false q)) (U (M.segment true q))) :
    (∫ q,M.reflected f q ∂M.geometry).re≤(∫ q,F q ∂M.geometry).re ∧
    (∫ q,F q ∂M.geometry).im=0 := by
  have c:(fun q=>F q-M.reflected f q)=ᵐ[M.geometry]M.tested f (M.gramExcess d U):=by
    filter_upwards [e] with q z
    rw [z,tested,gramExcess,mul_sub,mul_one]
  have p:=(M.excess_good d U a h).2 f m ((j.sub i).congr c)
  rw [positive,←integral_congr_ae c,integral_sub j i,Complex.sub_re,Complex.sub_im,
    (M.reflected_positive m i).2,sub_zero,sub_nonneg] at p
  exact p

end Model

end UV.OpticalMoment
