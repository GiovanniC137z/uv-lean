import UV.OpticalEndpointHopFold

/-! Stationary one-time laws at arbitrary positions in the finite slab. The dyadic recursion always uses the actual clock accumulated along the same radial history. -/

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
variable (M : Model false)
open Hopping
open ProbabilityTheory RadialCut
variable {j:Gap.Sector} {a:Free j} (f:Hopping.Profile a)

def observed (t:ℝ) := (f.charged M.ht).map (fun p=>p.val t)

theorem cut_observed (b:Bool) {t:ℝ} (h:t∈Icc (0:ℝ) M.half.T) :
    M.observed f (if b then M.T-t else t)=M.half.observed f t := by
  rw [observed,observed,←M.charge_cut f b,Measure.map_map (observe _) (M.cut_m b)]
  apply congrArg (fun g=>Measure.map g (f.charged M.ht))
  funext p
  exact (M.cut_val b p h).symm

theorem at_zero : M.observed f 0=f.marginalLaw := by
  have h : (0:ℝ)∈Icc (0:ℝ) M.half.T:=left_mem_Icc.mpr M.half.ht.le
  have x : M.observed f M.T=f.marginalLaw:=f.terminal_law M.ht
  have b:=M.cut_observed f true h
  simp only [if_true,sub_zero] at b
  exact (M.cut_observed f false h).trans (b.symm.trans x)

theorem dyadic_law (n i:ℕ) (h:i≤2^n) :
    M.observed f (M.T*i/2^n)=f.marginalLaw := by
  induction n generalizing M i with
  | zero=>
    norm_num at h
    interval_cases i
    · simpa using M.at_zero f
    · simpa using (show M.observed f M.T=f.marginalLaw from f.terminal_law M.ht)
  | succ n ih=>
    have u (k:ℕ) (l:k≤2^n) : M.half.T*k/2^n ∈ Icc (0:ℝ) M.half.T := by
      have a:=M.half.ht
      refine ⟨by positivity,(div_le_iff₀ (by positivity : (0:ℝ)<2^n)).mpr ?_⟩
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast l) a.le
    by_cases p:i≤2^n
    · refine Eq.trans ?_ ((M.cut_observed f false (u i p)).trans (ih M.half i p))
      congr 1
      change _=M.T/2*i/2^n
      rw [pow_succ]
      field_simp
    · have k : 2^(n+1)-i≤2^n := by rw [pow_succ] at *;omega
      refine Eq.trans ?_ ((M.cut_observed f true (u _ k)).trans (ih M.half _ k))
      congr 1
      change _=M.T-M.T/2*↑(2^(n+1)-i:ℕ)/2^n
      rw [Nat.cast_sub h,Nat.cast_pow,Nat.cast_ofNat,pow_succ]
      field_simp
      ring

theorem stationary_marginal {t:ℝ} (ht:t∈Icc (0:ℝ) M.T) :
    M.observed f t=f.marginalLaw := by
  let d:=fun _:ℕ=>t
  let g (n:ℕ) (p:M.Path) := forward M.T n p (pick M.ht d n 0)
  have m (n:ℕ) : Measurable (g n) := observe _
  have e (n:ℕ) : (f.charged M.ht).map (g n)=f.marginalLaw :=
    M.dyadic_law f n _ (min_le_right _ _)
  haveI : IsFiniteMeasure (M.observed f t) := by unfold observed;infer_instance
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro F
  have a : Tendsto (fun n=>∫ p,F (g n p) ∂f.charged M.ht)
      atTop (𝓝 (∫ p,F (p.val t) ∂f.charged M.ht)) := by
    apply tendsto_integral_of_dominated_convergence (fun _=>‖F‖)
    · exact fun n=>(F.continuous.measurable.comp (m n)).aestronglyMeasurable
    · exact integrable_const _
    · exact fun _=>ae_of_all _ fun _=>F.norm_coe_le_norm _
    exact ae_of_all _ fun p=>(F.continuous.tendsto _).comp
      (time_limit M.ht d 0 p (congrArg p.val (cap_val ht)))
  have b (n:ℕ) : (∫ p,F (g n p) ∂f.charged M.ht)=∫ r,F r ∂f.marginalLaw := by
    rw [←e n,integral_map (m n).aemeasurable F.continuous.aestronglyMeasurable]
  rw [observed,integral_map (observe _).aemeasurable F.continuous.aestronglyMeasurable]
  exact tendsto_nhds_unique a (tendsto_const_nhds.congr (fun n=>(b n).symm))

end Model

end UV.OpticalMoment
