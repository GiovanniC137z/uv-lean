import UV.OpticalEndpointRotorWilson

/-! Derivatives along the lifted Wilson chord at arbitrary finite electric order. Each Cartesian component is observed on the same free-end path. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.SectorPlane UV.NeutralTipPair UV.MovingChargedDepth

namespace Rotor
open CircleClock ProbabilityTheory

theorem exp_jet (x a : ℂ) (n : ℕ) :
    iteratedDeriv n (fun e : ℝ=>x*Complex.exp ((e:ℂ)*a))=
      fun e : ℝ=>x*Complex.exp ((e:ℂ)*a)*a^n := by
  induction n with
  | zero=>simp
  | succ n ih=>
    rw [iteratedDeriv_succ,ih]
    funext e
    have d:=((((Complex.ofRealCLM.hasDerivAt (x:=e)).mul_const a).cexp).const_mul x).mul_const (a^n)
    erw [d.deriv]
    simp [pow_succ,mul_assoc,mul_comm,mul_left_comm]

theorem wilson_jet (T V₀ t : ℝ) {L : ℝ} (hL : 0<L) (x : Cell) (z : Noise) (d : Spatial) (n : ℕ) :
    iteratedDeriv n (fun e=>omegaWilsonTwist (lifted T L V₀ e x z t) d L) 0=
      omegaWilsonTwist (angleAt x) d L*((displacementMark T V₀ z t d:ℂ)*Complex.I)^n := by
  simp_rw [twist_factor T V₀ _ t hL]
  rw [exp_jet]
  simp

theorem cartesian {T : ℝ} (V₀ : ℝ) (t : Tick T) (z : Noise) (d : Spatial) :
    displacementMark T V₀ z t d=∑ i,d i*scaled V₀ (i,t) z := by
  have h : inner ℝ (WithLp.toLp 2 (fun i=>motion T z i t) : Spatial) d=
      ∑ i,d i*motion T z i t := by simp [PiLp.inner_apply,RCLike.inner_apply]
  rw [displacementMark,h,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  rw [scaled]
  ring

theorem word_integrable {T V₀ : ℝ} (hT : 0<T) (hV : 0<V₀) (l : List (Tick T × Spatial)) :
    Integrable (fun z=>(l.map (fun j=>displacementMark T V₀ z j.1 j.2)).prod) noise := by
  suffices ∀ I : List (Event T),Integrable (fun z=>
      osMonomial (scaled V₀) I z*(l.map (fun j=>displacementMark T V₀ z j.1 j.2)).prod) noise by
    simpa [osMonomial] using this []
  induction l with
  | nil=>
    intro I
    simpa using (full_wick hT hV).integrable I
  | cons b l ih=>
    intro I
    let F (i : Fin 3) (z : Noise):=b.2 i*(osMonomial (scaled V₀) ((i,b.1)::I) z*
      (l.map (fun j=>displacementMark T V₀ z j.1 j.2)).prod)
    have k (i : Fin 3) (_ : i∈(Finset.univ : Finset (Fin 3))) : Integrable (F i) noise :=
      (ih ((i,b.1)::I)).const_mul _
    refine (integrable_finset_sum _ k).congr (ae_of_all _ fun z=>?_)
    dsimp only
    rw [List.map_cons,List.prod_cons,cartesian,Finset.sum_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [F,osMonomial,List.map_cons,List.prod_cons]
    ring

theorem neutral_projection (q : ℤ) :
    (∫ x in Ioc (0:ℝ) 1,omegaPhase (2*π*(q:ℝ)*x))=if q=0 then 1 else 0 := by
  by_cases h : q=0
  · simp [h,omegaPhase]
  let c:ℂ:=(q:ℂ)*2*(π:ℂ)*Complex.I
  have z : c≠0:=by
    unfold c
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (Int.cast_ne_zero.mpr h)
      (by norm_num)) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
  have e (x : ℝ) : omegaPhase (2*π*(q:ℝ)*x)=Complex.exp (c*(x:ℂ)) := by
    unfold c omegaPhase
    push_cast
    ring_nf
  simp_rw [e]
  have w : Complex.exp c=1:=by
    convert Complex.exp_int_mul_two_pi_mul_I q using 2
    unfold c
    ring
  rw [←intervalIntegral.integral_of_le zero_le_one,integral_exp_mul_complex z]
  simp [h,w]

end Rotor

end UV.OpticalMoment
