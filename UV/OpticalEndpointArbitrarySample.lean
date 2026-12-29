import UV.OpticalEndpointArbitraryPairing

/-! A pointwise bounded representative for the output of a Hilbert–Schmidt kernel. Only bounded outputs are used when the eigenvalue equation is sliced in time. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.SectorPlane UV.NeutralTipPair

namespace AllStrength


open SlabKernel
variable {X : Type} [MeasurableSpace X]

structure Sample (X:Type) [MeasurableSpace X] where
  val:X→ℂ
  m:Measurable val
  C:ℝ
  nn:0≤C
  b:∀ x, ‖val x‖≤C

variable (μ:Measure X) [IsFiniteMeasure μ]

theorem Sample.mem (f:Sample X) : MemLp f.val 2 μ :=
  MemLp.of_bound f.m.aestronglyMeasurable f.C (ae_of_all _ f.b)

def Sample.vec (f:Sample X) := (f.mem μ).toLp _
theorem Sample.rep (f:Sample X) : ∀ᵐ x ∂μ,f.vec μ x=f.val x := (f.mem μ).coeFn_toLp

theorem Sample.uniq (f:Sample X) (u:Lp ℂ 2 μ) (h:∀ᵐ x ∂μ,u x=f.val x) :
    u=f.vec μ := by
  apply Lp.ext
  filter_upwards [h,f.rep μ] with x a b using a.trans b.symm

def Sample.scaled (f:Sample X) (z:ℂ) : Sample X where
  val x:=z*f.val x
  m:=measurable_const.mul f.m
  C:=‖z‖*f.C
  nn:=mul_nonneg (norm_nonneg _) f.nn
  b x:=(norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (f.b x) (norm_nonneg _))

theorem Sample.scaled_vec (f:Sample X) (z:ℂ) : (f.scaled z).vec μ=z • f.vec μ := by
  symm
  apply Sample.uniq
  filter_upwards [Lp.coeFn_smul z (f.vec μ),f.rep μ] with t a b
  rw [a,Pi.smul_apply,b];rfl

def output (K:Bounded X) (f:Lp ℂ 2 μ) : Sample X where
  val x:= ∫ y,K.val x y*f y ∂μ
  m:=(K.measurable.mul ((Lp.stronglyMeasurable f).measurable.comp
    measurable_snd)).stronglyMeasurable.integral_prod_right'.measurable
  C:=∫ y,K.bound*‖f y‖ ∂μ
  nn:=integral_nonneg fun _=>mul_nonneg K.nonneg (norm_nonneg _)
  b x:=norm_integral_le_of_norm_le (((Lp.memLp f).integrable (by norm_num)).norm.const_mul _)
    (ae_of_all _ fun y=>(norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_right (K.bounded x y) (norm_nonneg _)))

theorem output_vec (K:Bounded X) (f:Lp ℂ 2 μ) :
    (output μ K f).vec μ=operator μ K f := ((output μ K f).uniq μ _ (operator_coe μ K f)).symm

theorem Sample.pair (f g:Sample X) :
    ⟪f.vec μ,g.vec μ⟫=∫ t,conj (f.val t)*g.val t ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [f.rep μ,g.rep μ] with t a b
  rw [RCLike.inner_apply,a,b,mul_comm]

theorem Sample.pair_int (f g:Sample X) :
    Integrable (fun t=>conj (f.val t)*g.val t) μ := by
  apply (L2.integrable_inner (𝕜:=ℂ) (f.vec μ) (g.vec μ)).congr
  filter_upwards [f.rep μ,g.rep μ] with t a b
  rw [RCLike.inner_apply,a,b,mul_comm]


end AllStrength

end UV.OpticalMoment
