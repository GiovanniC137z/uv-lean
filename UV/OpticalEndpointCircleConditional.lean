import UV.OpticalEndpointCircleFork
import UV.OpticalEndpointSample
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-! Condition the actual continuous radial trajectory on its final radius. Its entire dyadic marginal is the outward kernel from that radius. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open ProbabilityTheory UV.NeutralTipCharge
namespace RadialCut
attribute [local instance] lawProb
variable {T : ℝ}

scoped instance pol (T : ℝ) : PolishSpace (RadialHistory T) :=
  (ContinuousMap.isOpen_setOf_mapsTo (X:=ℝ) (Y:=ℝ) (K:=Icc 0 T) isCompact_Icc
    (U:=Ioi 0) isOpen_Ioi).polishSpace
scoped instance ne (T : ℝ) : Nonempty (RadialHistory T) :=
  ⟨⟨ContinuousMap.const ℝ 1,fun _ _=>zero_lt_one⟩⟩

def branch (hT : 0<T) : Kernel ℝ (RadialHistory T) :=
  letI := neutral_continuous_radial_probability hT
  condDistrib id (fun p : RadialHistory T=>p.val T) (neutralContinuousRadialLaw hT)

instance branch_markov (hT : 0<T) : IsMarkovKernel (branch hT) := by
  letI := neutral_continuous_radial_probability hT
  unfold branch
  infer_instance

theorem disintegration (hT : 0<T) :
    law ⊗ₘ branch hT=(neutralContinuousRadialLaw hT).map (fun p=>(p.val T,p)) := by
  letI := neutral_continuous_radial_probability hT
  unfold law
  rw [←neutral_continuous_radial_marginal hT T]
  exact compProd_map_condDistrib measurable_id.aemeasurable

theorem branch_marginal (hT : 0<T) :
    branch hT ∘ₘ law=neutralContinuousRadialLaw hT := by
  rw [←Measure.snd_compProd,disintegration,Measure.snd,
    Measure.map_map measurable_snd (show Measurable (fun p : RadialHistory T=>(p.val T,p)) from (observe _).prodMk measurable_id)]
  exact Measure.map_id

def forward (T : ℝ) (n : ℕ) (p : RadialHistory T) : NeutralGrid :=
  fun i=>p.val (T*(min i (2^n):ℕ)/2^n)

theorem forward_m (T : ℝ) (n : ℕ) : Measurable (forward T n) :=
  measurable_pi_lambda _ fun _=>observe _

theorem joint_grid_law (hT : 0<T) (n : ℕ) :
    (neutralContinuousRadialLaw hT).map (fun p=>(p.val T,forward T n p)) =
      law ⊗ₘ run (T/2^n) (2^n) := by
  let f (p : Fin (2^n+1)→ℝ) :=
    (p 0,fun i : ℕ=>p ⟨2^n-i,Nat.lt_succ_of_le (Nat.sub_le _ _)⟩)
  have m : Measurable f := (measurable_pi_apply 0).prodMk (measurable_pi_lambda _ fun _=>measurable_pi_apply _)
  have e := congrArg (fun μ=>Measure.map f μ) (neutral_continuous_radial_grid hT n)
  dsimp only at e
  rw [Measure.map_map m (measurable_pi_lambda _ fun _=>observe _),
    Measure.map_map m (measurable_pi_lambda _ fun _=>measurable_pi_apply _)] at e
  rw [←joint (div_pos hT (by positivity : (0:ℝ)<2^n)) (2^n)]
  refine Eq.trans ?_ e
  apply congrArg (Measure.map · (neutralContinuousRadialLaw hT))
  funext p
  apply Prod.ext
  · simp [f]
  · funext i
    change p.val (T*(min i (2^n):ℕ)/2^n)=p.val (T-T*((2^n-i:ℕ):ℝ)/2^n)
    congr 1
    rw [show 2^n-i=2^n-min i (2^n) by omega,Nat.cast_sub (min_le_right _ _),
      Nat.cast_pow,Nat.cast_ofNat]
    field_simp
    ring

theorem recover_kernel (k l : Kernel ℝ NeutralGrid) [IsMarkovKernel k] [IsMarkovKernel l]
    (e : law ⊗ₘ k=law ⊗ₘ l) : k =ᵐ[law] l := by
  have key {p q : Measure (ℝ × NeutralGrid)} [IsFiniteMeasure p] [IsFiniteMeasure q]
      (a : p=q) : p.condKernel=q.condKernel := by subst q;rfl
  have b := condKernel_compProd law k
  rw [key e] at b
  exact b.symm.trans (condKernel_compProd law _)

theorem conditional_grid (hT : 0<T) (n : ℕ) :
    (branch hT).map (forward T n) =ᵐ[law] run (T/2^n) (2^n) := by
  haveI := run_prob (div_pos hT (by positivity : (0:ℝ)<2^n)) (2^n)
  haveI := Kernel.IsMarkovKernel.map (branch hT) (forward_m T n)
  have e : law ⊗ₘ (branch hT).map (forward T n)=law ⊗ₘ run (T/2^n) (2^n) := by
    rw [Measure.compProd_map (forward_m T n),disintegration,
      Measure.map_map (measurable_id.prodMap (forward_m T n)) (show Measurable (fun p : RadialHistory T=>(p.val T,p)) from (observe _).prodMk measurable_id)]
    exact joint_grid_law hT n
  exact recover_kernel _ _ e

end RadialCut

end UV.OpticalMoment
