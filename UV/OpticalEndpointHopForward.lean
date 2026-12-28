import UV.OpticalEndpointHopProfile

/-! Time reflection at finite mesh and continuous-path quadrature with the full singular potential. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.SectorPlane UV.NeutralTipPair UV.MovingChargedDepth

namespace Hopping
open ProbabilityTheory UV.NeutralTipCharge UV.OpticalCurrentCone
open RadialCut
attribute [local instance] RadialCut.lawProb
variable {T:ℝ} (ht:0<T) {j:Gap.Sector} {a:Free j}

theorem run_law (h:ℝ) (n:ℕ) : run h n ∘ₘ law = neutralGridLaw h n := by
  induction n with
  | zero=>rw [run,Measure.deterministic_comp_eq_map];rfl
  | succ n ih=>rw [run,←Measure.comp_assoc,ih,neutralGridLaw]

theorem forward_law (n:ℕ) : (neutralContinuousRadialLaw ht).map (forward T n)=
    neutralGridLaw (tick T n) (2^n) := by
  letI := run_prob (tick_pos ht n) (2^n)
  rw [←run_law,←Measure.snd_compProd]
  have e : law ⊗ₘ run (tick T n) (2^n) =
      (neutralContinuousRadialLaw ht).map (fun p=>(p.val T,forward T n p)) :=
    (joint_grid_law ht n).symm
  rw [e,Measure.snd,Measure.map_map measurable_snd ((observe T).prodMk (forward_m _ _))]
  rfl

def amount (j:Gap.Sector) {T:ℝ} (n:ℕ) (p:RadialHistory T) :=
  ∑ i∈Finset.range (2^n),tick T n*centrifugal j (forward T n p i)

theorem amount_eq (j:Gap.Sector) (n:ℕ) (p:RadialHistory T) :
    amount j n p=evaluate T (fun t=>centrifugal j (p.val t)) n := by
  rw [amount,←Finset.sum_range_reflect,evaluate]
  apply Finset.sum_congr rfl
  intro i hi
  have t:=Finset.mem_range.mp hi
  have u : 2^n-1-i=2^n-(i+1) := by omega
  have e : T*↑(min (2^n-1-i) (2^n) : ℕ)/2^n=instant T n (i+1) := by
    rw [u,min_eq_left (Nat.sub_le _ _),Nat.cast_sub t,instant,Nat.cast_pow,Nat.cast_ofNat]
    field_simp
  unfold forward
  rw [e]

theorem amount_m (j:Gap.Sector) (n:ℕ) : Measurable (@amount j T n) :=
  Finset.measurable_fun_sum _ fun i _=>measurable_const.mul ((centrifugal_m j).comp
    ((measurable_pi_apply i).comp (forward_m T n)))

include ht in
theorem amount_nn (j:Gap.Sector) (n:ℕ) (p:RadialHistory T) :
    0≤amount j n p :=
  Finset.sum_nonneg fun _ _=>mul_nonneg (tick_pos ht n).le (centrifugal_nn j _)

def penalty (j:Gap.Sector) (p:RadialHistory T) := (j.val:ℝ)^2*∫ t in (0:ℝ)..T,(p.val t)⁻¹^8

include ht in
theorem amount_limit (j:Gap.Sector) (p:RadialHistory T) :
    Tendsto (fun n=>amount j n p) atTop (𝓝 (penalty j p)) := by
  have c : ContinuousOn (fun t=>centrifugal j (p.val t)) (Icc (0:ℝ) T) :=
    continuousOn_const.div (p.val.continuous.continuousOn.pow 8)
      (fun t h=>pow_ne_zero _ (p.property _ h).ne')
  have e : penalty j p=∫ t in (0:ℝ)..T,centrifugal j (p.val t) := by
    rw [penalty,←intervalIntegral.integral_const_mul]
    simp only [centrifugal,div_eq_mul_inv,inv_pow]
  simp_rw [amount_eq,e]
  exact quad_limit ht c

end Hopping

end UV.OpticalMoment
