import UV.OpticalEndpointBundleMass

/-! The free retarded or advanced slot sends a space-time vector through the hop to a spatial vector uniformly at every output time. -/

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

def timeRead (i:Bool) (f:Lp ℂ 2 (M.spaceTime μ)) := output (M.spaceTime μ) (M.fullEdge K i) f

theorem read_vec (i:Bool) (f:Lp ℂ 2 (M.spaceTime μ)) :
    (M.timeRead K μ i f).vec (M.spaceTime μ)=M.fullOp K μ i f :=output_vec ..

theorem space_mass (f:AllStrength.Sample (ℝ × X)) :
    ‖f.vec (M.spaceTime μ)‖^2=∫ s,‖(f.atX s).vec μ‖^2 ∂M.slab := by
  have h:=congrArg RCLike.re (f.inner_space M.slab μ f)
  have u:Integrable (fun s=>⟪(f.atX s).vec μ,(f.atX s).vec μ⟫) M.slab := by
    simp_rw [AllStrength.Sample.pair]
    exact (f.pair_int (M.spaceTime μ) f).integral_prod_left
  rw [←integral_re u] at h
  simpa only [←norm_sq_eq_re_inner] using h

theorem row_integrable :
    Integrable (fun x=>∫ z:ℝ × X,‖K.hop z.1 x z.2‖^2 ∂M.spaceTime μ) μ := by
  have m:Measurable (fun p:X × ℝ × X=>K.hop p.2.1 p.1 p.2.2):=
    K.m.comp (measurable_snd.fst.prodMk (measurable_fst.prodMk measurable_snd.snd))
  exact (Integrable.of_bound (μ:=μ.prod (M.spaceTime μ)) (m.norm.pow_const 2).aestronglyMeasurable
    (K.C^2) (ae_of_all _ fun p=>by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (K.b _ _ _) 2)).integral_prod_left

theorem slice_control (i:Bool) (f:Lp ℂ 2 (M.spaceTime μ)) (t:ℝ) :
    ‖((M.timeRead K μ i f).atX t).vec μ‖^2≤M.chargeCost K μ*‖f‖^2 := by
  let a:=(M.timeRead K μ i f).atX t
  rw [Magnetic.norm_mass,←M.cost_swap,←integral_mul_const]
  refine integral_mono_of_nonneg (ae_of_all _ fun _=>sq_nonneg _)
    ((M.row_integrable K μ).mul_const _) ?_
  filter_upwards [a.rep μ] with x hx
  rw [hx]
  refine (read_sq (M.spaceTime μ) (M.fullEdge K i) (t,x) f).trans ?_
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  apply integral_mono_of_nonneg (ae_of_all _ fun _=>sq_nonneg _) (M.integral_slice K μ x)
  refine ae_of_all _ fun z=>pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  change ‖M.directSlot i t z.1*K.hop z.1 x z.2‖≤_
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (M.slot_one ..)

theorem second_control (i:Bool) (f:Lp ℂ 2 (M.spaceTime μ)) :
    ‖(K.applySpace μ (M.timeRead K.dagger μ i f)).vec (M.spaceTime μ)‖≤M.chargeCost K μ*‖f‖ := by
  have c:=M.chargeCost_nn K μ
  apply le_of_sq_le_sq _ (by positivity)
  rw [M.space_mass,mul_pow,sq (M.chargeCost K μ),mul_assoc]
  change _≤ (∫ t,blockBill K μ t ∂M.slab)*(M.chargeCost K μ*‖f‖^2)
  rw [←integral_mul_const]
  refine integral_mono_of_nonneg (ae_of_all _ fun _=>sq_nonneg _)
    ((M.blockBill_int K μ).mul_const _) (ae_of_all _ fun t=>?_)
  dsimp only
  rw [space_action]
  have e:=M.slice_control K.dagger μ i f t
  rw [M.cost_flip] at e
  exact (Magnetic.square_op _ _ _).trans (mul_le_mul_of_nonneg_left e (blockCost_nn K μ t))

end Model

end UV.OpticalMoment
