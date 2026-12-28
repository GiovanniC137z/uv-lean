import UV.OpticalEndpointChainRule
import UV.OpticalEndpointClock

/-! Put both endpoint vectors on the same finite radial grid. Equality of pushforwards suffices, including for the exponential functional. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.NeutralTipPair
variable {T : ℝ} (P : Cost)

theorem observe (v : ℝ) : Measurable (fun p : RadialHistory T => p.val v) :=
  ((continuous_eval_const _).comp continuous_subtype_val).measurable

def approxPay (N : ℕ) (G F : Test) (n : ℕ) (p : RadialHistory T) :=
  ENNReal.ofReal (G.f (p.val 0) * exp (evaluate T (fun t=>clipped P N (p.val t)) n) * F.f (p.val T))

theorem approx_meas (N : ℕ) (G F : Test) (n : ℕ) :
    Measurable (approxPay P N G F n (T:=T)) := by
  have m : Measurable (fun p : RadialHistory T =>
      evaluate T (fun t=>clipped P N (p.val t)) n) :=
    Finset.measurable_fun_sum _ fun i _ => measurable_const.mul ((clip_m P N).comp (observe _))
  exact (((G.m.comp (observe 0)).mul m.exp).mul (F.m.comp (observe T))).ennreal_ofReal

theorem sample_grid (ht : 0<T) (N : ℕ) (G F : Test) (n : ℕ) :
    (∫⁻ p,approxPay P N G F n p ∂neutralContinuousRadialLaw ht) =
    ∫⁻ p,gridPay P N (tick T n) G F (2^n) p ∂neutralDyadicGrid T n := by
  let d := (2:ℕ)^n
  let Ψ (x : Fin (d+1)→ℝ) :=
    ENNReal.ofReal (G.f (x (Fin.last d)) * exp (∑ i : Fin d,tick T n * clipped P N (x i.succ)) *
      F.f (x 0))
  have mΨ : Measurable Ψ := by
    have m : Measurable (fun x : Fin (d+1)→ℝ =>
        ∑ i : Fin d,tick T n * clipped P N (x i.succ)) :=
      Finset.measurable_fun_sum _ fun i _ => measurable_const.mul
        ((clip_m P N).comp (measurable_pi_apply _))
    exact (((G.m.comp (measurable_pi_apply _)).mul m.exp).mul
      (F.m.comp (measurable_pi_apply _))).ennreal_ofReal
  let sample (p : NeutralGrid) (i : Fin (d+1)) := p i.val
  let read (p : RadialHistory T) (i : Fin (d+1)) := p.val (instant T n i.val)
  have mr : Measurable read := measurable_pi_lambda _ fun _=>observe _
  have ms : Measurable sample := measurable_pi_lambda _ fun _=>measurable_pi_apply _
  have u : (neutralContinuousRadialLaw ht).map read=(neutralDyadicGrid T n).map sample :=
    neutral_continuous_radial_grid ht n
  have e := congrArg (fun μ=>∫⁻ x,Ψ x ∂μ) u
  dsimp only at e
  rw [lintegral_map mΨ mr,lintegral_map mΨ ms] at e
  have h (p : ℕ→ℝ) := Fin.sum_univ_eq_sum_range (fun i=>tick T n * clipped P N (p (i+1))) d
  have l (p : RadialHistory T) : Ψ (read p)=approxPay P N G F n p := by
    change ENNReal.ofReal (G.f (p.val (instant T n (2^n))) * exp (∑ i:Fin d,tick T n *
      clipped P N (p.val (instant T n (i.val+1)))) * F.f (p.val (instant T n 0)))=_
    rw [(edge T n).1,(edge T n).2]
    exact congrArg (fun a=>ENNReal.ofReal (G.f (p.val 0)*exp a*F.f (p.val T)))
      (h (fun i=>p.val (instant T n i)))
  have r (p : NeutralGrid) : Ψ (sample p)=gridPay P N (tick T n) G F (2^n) p :=
    congrArg (fun a=>ENNReal.ofReal (G.f (p d)*exp a*F.f (p 0))) (h p)
  simpa only [l,r] using e

end UV.OpticalMoment
