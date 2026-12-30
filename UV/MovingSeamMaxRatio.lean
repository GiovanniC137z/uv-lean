import UV.MovingSeamMaxReference

/-! The squared change of the charged-to-neutral ground ratio tends to zero in the stationary neutral pair law. Only interior continuity is needed. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology InnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.MovingChargedDepth.Maximal

set_option maxHeartbeats 1300000

variable {s x y z v r R : ℝ}
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.ExpandedNeutralRadial
open scoped ComplexInnerProductSpace
open UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed UV.OpticalMoment
open UV.SectorPlane UV.NeutralTipPair UV.NeutralTipCharge UV.OpticalCurrentCone
open UV.OpticalMoment.Hopping
open ProbabilityTheory RadialCut
attribute [local instance] RadialCut.lawProb
variable {j : Gap.Sector} {a : Hopping.Free j} (f : Hopping.Profile a)
    (M : Model false) {T : ℝ}
variable {φ σ : ℝ → ℝ} {ε F η τ : ℝ}
variable {t : ℝ}

def spread (t : ℝ) := ∫ q, (move f.f q.1 q.2)^2 ∂neutralGroundPairLaw t

theorem spread_zero (ht : 0 < T) :
    Tendsto (fun m => spread f (tick T m)) atTop (𝓝 0) := by
  letI := neutral_continuous_radial_probability ht
  let F (m : ℕ) (p : RadialHistory T) := (move f.f (p.val (tick T m)) (p.val 0))^2
  have he (m : ℕ) :
      spread f (tick T m) = ∫ p, F m p ∂neutralContinuousRadialLaw ht := by
    have hm : Measurable (fun q : ℝ × ℝ => (move f.f q.1 q.2)^2) := ((ratio_small f).move.pow 2).m
    rw [spread,←first_edge ht m,integral_map ((observe _).prodMk (observe _)).aemeasurable
      hm.aestronglyMeasurable]
  simp_rw [he]
  obtain ⟨C,hC⟩ := ((ratio_small f).move.pow 2).cap
  have hm (m) : Measurable (F m) :=
    ((ratio_small f).move.pow 2).m.comp ((observe _).prodMk (observe _))
  have h := tendsto_integral_of_dominated_convergence (μ:=neutralContinuousRadialLaw ht)
    (F:=F) (f:=fun _ => 0) (fun _ => C) (fun m => (hm m).aestronglyMeasurable)
    (integrable_const _) (fun m => ae_of_all _ fun p => by
      rw [Real.norm_eq_abs]; exact hC (p.val (tick T m),p.val 0)) (by
        filter_upwards [interior ht 0] with p hp
        have h := (ratio_continuous f hp).tendsto.comp
          (p.val.continuous.continuousAt.tendsto.comp (tick_zero T))
        simpa only [F,move,Function.comp_def,sub_self,zero_pow (by decide : (2:ℕ) ≠ 0)]
          using (h.const_sub (f.f (p.val 0))).pow 2)
  simpa only [integral_zero] using h

theorem cauchy {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {g h : Ω → ℝ} (hg : Small g) (hh : Small h) (gn : ∀ x, 0 ≤ g x) (hn : ∀ x, 0 ≤ h x) :
    (∫ x, g x * h x ∂μ) ≤ √(∫ x, g x ^ 2 ∂μ) * √(∫ x, h x ^ 2 ∂μ) := by
  have hs {u : Ω → ℝ} (hu : Small u) : MemLp u 2 μ := by
    rw [memLp_two_iff_integrable_sq_norm hu.m.aestronglyMeasurable]
    simpa only [Real.norm_eq_abs,sq_abs] using (hu.pow 2).integrable μ
  have hcs := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (ae_of_all μ gn) (ae_of_all μ hn) (by simpa using hs hg) (by simpa using hs hh)
  simpa only [rpow_two,←sqrt_eq_rpow] using hcs

end UV.MovingChargedDepth.Maximal
