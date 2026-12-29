import UV.RelativisticFlightSeaCone

/-! Cauchy–Binet expands each mixed spatial Gram determinant into a vacuum term and a kernel preserving positivity even with other independent charged modes at the same normal path. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.OpticalMoment

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.NeutralTipPair UV.MovingChargedDepth
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed
open scoped NNReal RealInnerProductSpace Classical
open UV.Flight
open Product
namespace Model
variable (M:Model)
open CircleClock RadialCut ProbabilityTheory
attribute [local instance] RadialCut.lawProb radial_stationary
open Hopping Hopping.Window Gap Magnetic
local notation "S" => Spatial
open AllStrength
variable {n:ℕ}
open SlabKernel
variable {d:ℕ}
variable {H:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {J:Type} [DecidableEq J] [Countable J] (b:HilbertBasis J ℂ H)
  (U:M.half.History→H→L[ℂ]H) (a:Action U)
  (h:∀ x,Summable (fun i=>‖U x (b i)‖^2))

include a
omit [Countable J] in
theorem step_preserves (s t:Finset J):
    M.preserves (fun q=>gramStep b (U (M.segment false q)) (U (M.segment true q)) s t):=by
  have m:=M.rowTest_m b U a s t
  simp only [gram_matrix,gram_rows]
  intro G B v w
  exact M.preserves_sum Finset.univ (fun i=>M.reflected (M.rowTest b U s t i))
    (fun i x=>‖M.rowTest b U s t i x‖)
    (fun i _=>M.pure_preserves (m i)) (fun i _=>M.pure_price (m i)) v w

theorem minor_preserves (s:Finset J):M.preserves (M.minorPath b U s):=by
  apply M.preserves_limit (A:=fun x=>expense b (U x) s) _ (M.step_preserves b U a s)
  · exact fun _=>⟨M.expense_m b U a s,fun _=>Finset.prod_nonneg fun _ _=>norm_nonneg _,
      fun _=>gram_step_bound ..⟩
  exact fun _=>gram_step_limit ..

include h
theorem extra_preserves:M.preserves (M.gramExcess b U) ∧
    M.halfPrice (M.gramExcess b U) (fun x=>gramPrice b (U x)):=by
  let c:=fun x=>gramPrice b (U x)
  have m:Measurable c:=by
    unfold c gramPrice
    apply Measurable.exp
    apply measurable_of_tendsto_metrizable' (atTop:Filter (Finset J))
      (fun s=>Finset.measurable_sum s (fun i _=>(a (b i)).norm.measurable.pow_const 2))
    exact tendsto_pi_nhds.mpr fun x=>(h x).hasSum
  let E (s:Finset (Finset J)) (q:M.History):=
    nonemptySum b (U (M.segment false q)) (U (M.segment true q)) s
  have p:∀ s,M.halfPrice (E s) c:=fun s=>⟨m,fun _=>exp_nonneg _,
    fun _=>nonempty_bound b _ _ (h _) (h _) s⟩
  have l (q:M.History):Tendsto (fun s=>E s q) atTop (𝓝 (M.gramExcess b U q)):=
    nonempty_limit b _ _ (h _) (h _)
  refine ⟨M.preserves_limit E ?_ p l,m,fun _=>exp_nonneg _,fun q=>
    le_of_tendsto' (l q).norm (fun s=>(p s).2.2 q)⟩
  exact fun s=>M.preserves_sum (s.erase ∅) (M.minorPath b U) (fun i x=>expense b (U x) i)
    (fun i _=>M.minor_preserves b U a i) (fun i _=>M.minor_price b U a i)

end Model

end UV.OpticalMoment
