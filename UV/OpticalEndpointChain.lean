import UV.OpticalEndpointTilt

/-! Exact endpoint recursion for the newest-first Markov grid, with one earlier-endpoint cost per increment. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open ProbabilityTheory UV.NeutralTipCharge
open private UV.OpticalPairVolume.step UV.OpticalPairVolume.start UV.OpticalPairVolume.push
  UV.OpticalPairVolume.step_integral UV.OpticalPairVolume.mstart from UV.NeutralTipRadialGrid
open private UV.OpticalPairVolume.real_pair_read from UV.NeutralTipHeatIncrement

variable {t K : ℝ} (P : Cost) {N : ℕ}

def chain (N : ℕ) (ht : 0<t) : Test → ℕ → Test
  | F, 0 => F
  | F, n+1 => chain N ht (tilted P N ht F) n

theorem chain_norm (hK : 0≤K) (cut : 4*exp 1*(∫ r,tail P K r ∂radialMeasure) ≤ 1)
    (ht : 0<t) (h : 2*t*N≤1) (F : Test) (n : ℕ) :
    ‖vec (chain P N ht F n)‖ ≤ exp (n*t*rate K)*‖vec F‖ := by
  induction n generalizing F with
  | zero => simp [chain]
  | succ n ih =>
    rw [chain]
    refine (ih _).trans ((mul_le_mul_of_nonneg_left (tilted_norm P hK cut ht h F)
      (exp_nonneg _)).trans_eq ?_)
    rw [←mul_assoc,←exp_add]
    push_cast
    ring_nf

def pairTerm (G F : Test) (x : ℝ) := ENNReal.ofReal (G.f x*F.f x)

theorem pair_le (G F : Test) :
    (∫⁻ x,pairTerm G F x ∂law) ≤ ENNReal.ofReal (‖vec G‖*‖vec F‖) := by
  letI : IsProbabilityMeasure law := neutral_density_data.1
  have i : Integrable (fun x=>G.f x*F.f x) law := by
    obtain ⟨C,b⟩ := G.bound
    obtain ⟨D,d⟩ := F.bound
    apply Integrable.of_bound (G.m.mul F.m).aestronglyMeasurable (C*D)
    exact ae_of_all _ fun x => (Real.norm_of_nonneg (mul_nonneg (G.nn x) (F.nn x))).trans_le
      (mul_le_mul (b x) (d x) (F.nn x) ((G.nn x).trans (b x)))
  unfold pairTerm
  rw [←ofReal_integral_eq_lintegral_ofReal i (.of_forall fun x=>mul_nonneg (G.nn x) (F.nn x)),
    wave_integral]
  apply ENNReal.ofReal_le_ofReal
  refine le_trans ?_ ((Complex.re_le_norm _).trans (norm_inner_le_norm (𝕜:=ℂ) (vec G) (vec F)))
  rw [UV.OpticalPairVolume.real_pair_read (x:=vec G) (y:=vec F)
    (a:=fun r=>unitWave r*G.f r) (b:=fun r=>unitWave r*F.f r) (vec_coe G) (vec_coe F)]
  exact le_of_eq (integral_congr_ae (.of_forall fun _ => by ring))

def bill (N : ℕ) (t : ℝ) (p : NeutralGrid) (n : ℕ) :=
  ∑ i ∈ Finset.range n, t*clipped P N (p (i+1))

def gridPay (N : ℕ) (t : ℝ) (G F : Test) (n : ℕ) (p : NeutralGrid) :=
  ENNReal.ofReal (G.f (p n) * exp (bill P N t p n) * F.f (p 0))

theorem gridPay_meas (N : ℕ) (t : ℝ) (G F : Test) (n : ℕ) :
    Measurable (gridPay P N t G F n) := by
  have m : Measurable (fun p => bill P N t p n) :=
    Finset.measurable_fun_sum _ fun i _ => measurable_const.mul
      ((clip_m P N).comp (measurable_pi_apply _))
  exact (((G.m.comp (measurable_pi_apply n)).mul m.exp).mul
    (F.m.comp (measurable_pi_apply 0))).ennreal_ofReal

theorem bill_push (N : ℕ) (t : ℝ) (p : NeutralGrid) (x : ℝ) (n : ℕ) :
    bill P N t (UV.OpticalPairVolume.push (p,x)) (n+1)=
      t*clipped P N (p 0)+bill P N t p n := by
  rw [bill,Finset.sum_range_succ',add_comm]
  rfl

end UV.OpticalMoment
