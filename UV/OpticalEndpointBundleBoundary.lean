import UV.OpticalEndpointBundleOutgoing

/-! The boundary readouts are representatives of the same inverse used in the determinant. This includes a charged line with all scalar marks on its endpoints. -/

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



open SlabKernel AllStrength Magnetic
variable {X:Type} [MeasurableSpace X] (K:Entry X) (μ:Measure X) [IsFiniteMeasure μ]

variable {I:Type} [DecidableEq I] (b:HilbertBasis I ℂ (Lp ℂ 2 (M.spaceTime μ)))
open UV.ExpandedFredholm

def sliced (u:Lp ℂ 2 (M.spaceTime μ)) (a:ℝ→Lp ℂ 2 μ) :=
  ∀ᵐ t ∂M.slab,∀ᵐ x ∂μ,u (t,x)=a t x

theorem sliced_sub {u v:Lp ℂ 2 (M.spaceTime μ)} {a c:ℝ→Lp ℂ 2 μ}
    (h:M.sliced μ u a) (g:M.sliced μ v c) :
    M.sliced μ (u-v) (fun t=>a t-c t) := by
  filter_upwards [h,g,Measure.ae_ae_of_ae_prod (Lp.coeFn_sub u v)] with t x y z
  filter_upwards [x,y,z,Lp.coeFn_sub (a t) (c t)] with q r s k l
  rw [k,l,Pi.sub_apply,Pi.sub_apply,r,s]

theorem end_sliced (i:Bool) (u:Lp ℂ 2 (M.spaceTime μ)) :
    M.sliced μ (M.fullOp K μ i u) (fun t=>M.endRead K μ i t u) := by
  let f:=M.timeRead K μ i u
  have a:=f.rep (M.spaceTime μ)
  rw [show f.vec (M.spaceTime μ)=_ from M.read_vec K μ i u] at a
  filter_upwards [Measure.ae_ae_of_ae_prod a] with t h
  filter_upwards [h,(f.atX t).rep μ] with q g b'
  exact g.trans b'.symm

theorem sliced_direct {u:Lp ℂ 2 (M.spaceTime μ)} {a:ℝ→Lp ℂ 2 μ} (h:M.sliced μ u a)
    (i j:Bool) :
    M.sliced μ (if i=j then u else 0) (fun t=>if i=j then a t else 0) := by
  by_cases e:i=j
  · simp only [e,if_true];exact h
  simp only [if_neg e,sliced]
  filter_upwards [Measure.ae_ae_of_ae_prod (Lp.coeFn_zero ℂ 2 (M.spaceTime μ))] with t ht
  filter_upwards [ht,Lp.coeFn_zero ℂ 2 μ] with x hx k
  exact hx.trans k.symm

theorem terminal_sliced (i j:Bool) (L:Entry X) (v:Lp ℂ 2 (M.spaceTime μ)) :
    M.sliced μ (M.dressedSlot K μ b i j j L v) (fun t=>M.terminalRow K μ b i j t L v) := by
  rw [dressedSlot,ContinuousLinearMap.mul_apply,M.split_entry]
  have h:=M.sliced_sub μ (M.sliced_direct μ (M.end_sliced L μ j v) i j)
    (M.end_sliced (which K i) μ i (M.dressedSlot K μ b (!i) j j L v))
  by_cases e:i=j <;> simpa [e,terminalRow,dressedSlot] using h

def boundaryPair (i j:Bool) (t s:ℝ) (v:Lp ℂ 2 μ) :=
  (if i=j then M.directSlot j t s • v else 0)-
    M.endRead (which K i) μ i t (M.incomingLine K μ b (!i) j s v)

theorem boundary_pair (i j:Bool) (s:ℝ) (v:Lp ℂ 2 μ) :
    M.sliced μ (M.incomingLine K μ b i j s v) (fun t=>M.boundaryPair K μ b i j t s v) := by
  have a:M.sliced μ (M.startSlot μ j s v) (fun t=>M.directSlot j t s • v):=by
    filter_upwards [Measure.ae_ae_of_ae_prod (M.raw_mem μ j s v).coeFn_toLp] with t h
    filter_upwards [h,Lp.coeFn_smul (M.directSlot j t s) v] with x u k
    exact u.trans k.symm
  rw [incomingLine,M.split_entry]
  exact M.sliced_sub μ (M.sliced_direct μ a i j)
    (M.end_sliced (which K i) μ i (M.incomingLine K μ b (!i) j s v))

theorem pair_cap (i j:Bool) (t s:ℝ) (v:Lp ℂ 2 μ) :
    ‖M.boundaryPair K μ b i j t s v‖≤‖v‖+
      sqrt (M.chargeCost K μ)*(M.blockRate K μ*(sqrt (M.slab.real univ)*‖v‖)) := by
  apply (norm_sub_le _ _).trans
  apply add_le_add
  · split
    · rw [norm_smul]
      exact mul_le_of_le_one_left (norm_nonneg _) (M.slot_one ..)
    · exact (norm_zero).le.trans (norm_nonneg _)
  · have e:=M.endRead_norm (which K i) μ i t
    rw [M.which_cost] at e
    exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul e
      (M.incoming_bound K μ b _ _ _ _) (norm_nonneg _) (sqrt_nonneg _))

end Model

end UV.OpticalMoment
