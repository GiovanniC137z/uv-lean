import UV.OpticalEndpointChain

/-! Repeated integration against the ground transition, with every factor depending on the actual path. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open ProbabilityTheory
open private UV.OpticalPairVolume.step UV.OpticalPairVolume.start UV.OpticalPairVolume.push
  UV.OpticalPairVolume.step_integral UV.OpticalPairVolume.mstart from UV.NeutralTipRadialGrid
variable {t K : ℝ} (P : Cost) {N : ℕ}

theorem step_pay (N : ℕ) (ht : 0<t) (G F : Test) (n : ℕ) (p : NeutralGrid) :
    (∫⁻ q,gridPay P N t G F (n+1) q ∂UV.OpticalPairVolume.step t p) =
      gridPay P N t G (tilted P N ht F) n p := by
  rw [UV.OpticalPairVolume.step_integral ht p _ (gridPay_meas ..)]
  letI := (neutral_ground_kernel_markov ht).isProbabilityMeasure (p 0)
  let A := G.f (p n) * exp (bill P N t p n) * node P N t (p 0)
  have a : 0≤A := mul_nonneg (mul_nonneg (G.nn _) (exp_nonneg _)) (exp_nonneg _)
  calc
    _ = ∫⁻ x, ENNReal.ofReal (A*F.f x) ∂neutralGroundKernel t (p 0) := by
      apply lintegral_congr
      intro x
      rw [gridPay,bill_push,exp_add]
      change ENNReal.ofReal (G.f (p n)*(node P N t (p 0)*exp (bill P N t p n))*F.f x)=_
      congr 1
      unfold A
      ring
    _ = _ := by
      rw [←ofReal_integral_eq_lintegral_ofReal
        ((test_integrable F (neutralGroundKernel t (p 0))).const_mul A)
        (.of_forall fun x=>mul_nonneg a (F.nn x)),integral_const_mul]
      change ENNReal.ofReal (A*evolve t F (p 0)) =
        ENNReal.ofReal (G.f (p n)*exp (bill P N t p n)*(node P N t (p 0)*evolve t F (p 0)))
      rw [show A=G.f (p n)*exp (bill P N t p n)*node P N t (p 0) by rfl,mul_assoc]

theorem joint_grid (N : ℕ) (ht : 0<t) (G F : Test) (n : ℕ) :
    (∫⁻ p,gridPay P N t G F n p ∂neutralGridLaw t n)=
      ∫⁻ x,pairTerm G (chain P N ht F n) x ∂law := by
  induction n generalizing F with
  | zero =>
    rw [neutralGridLaw,lintegral_map (gridPay_meas ..) UV.OpticalPairVolume.mstart]
    apply lintegral_congr
    intro x
    simp [gridPay,bill,chain,pairTerm,UV.OpticalPairVolume.start]
  | succ n ih =>
    rw [chain,←ih,neutralGridLaw,Measure.lintegral_bind
      (UV.OpticalPairVolume.step t).aemeasurable (gridPay_meas P N t G F (n+1)).aemeasurable]
    exact lintegral_congr (step_pay P N ht G F n)

theorem paid_grid (hK : 0≤K) (cut : 4*exp 1*(∫ r,tail P K r ∂radialMeasure) ≤ 1)
    (ht : 0<t) (h : 2*t*N≤1) (G F : Test) (n : ℕ) :
    (∫⁻ p,gridPay P N t G F n p ∂neutralGridLaw t n) ≤
      ENNReal.ofReal (‖vec G‖*(exp (n*t*rate K)*‖vec F‖)) := by
  rw [joint_grid P N ht]
  exact (UV.OpticalMoment.pair_le G (chain P N ht F n)).trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_left (chain_norm P hK cut ht h F n) (norm_nonneg _)))

end UV.OpticalMoment
