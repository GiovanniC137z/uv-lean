import UV.SpinGapProjection
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-! The completed graph has no vertical ambiguity.
The derivative coordinate on the core is skew-symmetric by compact
support. The multiplication coordinate is symmetric. Both identities
are tested against the original dense space and pass to the closure. -/

noncomputable section
open Real Set Filter MeasureTheory
open UV.CollarEigenmode UV.ExpandedRadialOperator
open UV.ContinueCollarHSIdentity (radialMeasure radial_measure_eq_open)
open scoped ContDiff Topology

namespace UV.SpinGap
open scoped InnerProductSpace
namespace Potential

variable (p : Potential)

theorem test_inner (u v : RealRadialL2) (f g : ℝ → ℝ)
    (hf : ∀ᵐ r ∂radialMeasure, u r = f r)
    (hg : ∀ᵐ r ∂radialMeasure, v r = g r) :
    ⟪u,v⟫_ℝ = ∫ r, f r * g r ∂radialMeasure := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf,hg] with r h₁ h₂
  simp [h₁,h₂,mul_comm]

theorem derivPart_skew (u v : radialTests) :
    ⟪radialTestEmbedding u,derivPart v⟫_ℝ = -⟪derivPart u,radialTestEmbedding v⟫_ℝ := by
  unfold derivPart
  rw [test_inner _ _ _ _ (radialTestEmbedding_coe u) (regularRadial_coe _ _),
    test_inner _ _ _ _ (regularRadial_coe _ _) (radialTestEmbedding_coe v)]
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (a := (0 : ℝ)) (b := 1) (u := u.val) (v := v.val)
    (u' := deriv u.val) (v' := deriv v.val)
    (fun _ _ => (u.property.1.differentiable (by simp)).differentiableAt.hasDerivAt)
    (fun _ _ => (v.property.1.differentiable (by simp)).differentiableAt.hasDerivAt)
    ((u.property.1.continuous_deriv (by simp)).intervalIntegrable 0 1)
    ((v.property.1.continuous_deriv (by simp)).intervalIntegrable 0 1)
  have h0 : u.val 0 = 0 := image_eq_zero_of_notMem_tsupport (fun h => lt_irrefl _ (u.property.2 h).1)
  have h1 : u.val 1 = 0 := image_eq_zero_of_notMem_tsupport (fun h => lt_irrefl _ (u.property.2 h).2)
  simpa [h0,h1,intervalIntegral.integral_of_le zero_le_one,radialMeasure] using h

theorem weightPart_symmetric (u v : radialTests) :
    ⟪radialTestEmbedding u,p.weightPart v⟫_ℝ = ⟪p.weightPart u,radialTestEmbedding v⟫_ℝ := by
  unfold weightPart
  rw [test_inner _ _ _ _ (radialTestEmbedding_coe u) (regularRadial_coe _ _),
    test_inner _ _ _ _ (regularRadial_coe _ _) (radialTestEmbedding_coe v)]
  apply integral_congr_ae
  exact Eventually.of_forall fun r => by ring

theorem no_vertical {x : State} (hx : x ∈ p.graph) (hz : x.fst = 0) : x.snd = 0 := by
  obtain ⟨u,hu⟩ := p.approx hx
  have h₁ : Tendsto (fun n => radialTestEmbedding (u n)) atTop (𝓝 x.fst) :=
    first.continuous.continuousAt.tendsto.comp hu
  rw [hz] at h₁
  have h₂ := (WithLp.prod_continuous_ofLp 2 RealRadialL2 RealRadialL2).continuousAt.tendsto.comp
    (second.continuous.continuousAt.tendsto.comp hu)
  have hd : Tendsto (fun n => derivPart (u n)) atTop (𝓝 x.snd.fst) :=
    continuous_fst.continuousAt.tendsto.comp h₂
  have hw : Tendsto (fun n => p.weightPart (u n)) atTop (𝓝 x.snd.snd) :=
    continuous_snd.continuousAt.tendsto.comp h₂
  apply (WithLp.equiv 2 _).injective
  apply Prod.ext
  · change x.snd.fst ∈ (⊥ : Submodule ℝ RealRadialL2)
    rw [←radialTestRange_orthogonal_eq_bot]
    rintro _ ⟨v,rfl⟩
    have h := (tendsto_const_nhds (x:=derivPart v)).inner (𝕜:=ℝ) h₁
    have h' := (tendsto_const_nhds (x:=radialTestEmbedding v)).inner (𝕜:=ℝ) hd
    have eq := tendsto_nhds_unique h' (h.neg.congr (fun n => (derivPart_skew v (u n)).symm))
    simpa using eq
  · change x.snd.snd ∈ (⊥ : Submodule ℝ RealRadialL2)
    rw [←radialTestRange_orthogonal_eq_bot]
    rintro _ ⟨v,rfl⟩
    have h := (tendsto_const_nhds (x:=p.weightPart v)).inner (𝕜:=ℝ) h₁
    have h' := (tendsto_const_nhds (x:=radialTestEmbedding v)).inner (𝕜:=ℝ) hw
    have eq := tendsto_nhds_unique h' (h.congr (fun n => (p.weightPart_symmetric v (u n)).symm))
    simpa using eq

theorem graph_single_valued {x y : State} (hx : x ∈ p.graph) (hy : y ∈ p.graph)
    (h : x.fst = y.fst) : x.snd = y.snd :=
  sub_eq_zero.mp (p.no_vertical (p.graph.sub_mem hx hy) (sub_eq_zero.mpr h))

end Potential
end UV.SpinGap
