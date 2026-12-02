import UV.FixedTransfer
import Mathlib.Topology.UniformSpace.UniformApproximation

/-! Necessity of the full leading angular contact cancellation, derived
from absolute integrability and the stated continuous uniform angular limit. -/
noncomputable section
open MeasureTheory Filter Set
open scoped Topology InnerProductSpace

namespace UV

theorem angular_uniform_limit_gives_joint_limit
    {F g : DiracMomentum → ℂ}
    (hu : TendstoUniformlyOn (fun r : ℝ => fun n : DiracMomentum => F (r • n))
      g atTop (Metric.sphere 0 1))
    (hg : ContinuousOn g (Metric.sphere 0 1))
    {n : DiracMomentum} (hn : ‖n‖ = 1) :
    Tendsto (fun q : ℝ × DiracMomentum => F (q.1 • q.2))
      (atTop ×ˢ 𝓝 n) (𝓝 (g n)) := by
  let L : Filter (ℝ × DiracMomentum) := atTop ×ˢ 𝓝 n
  have hnorm : Tendsto (fun q : ℝ × DiracMomentum => ‖q.2‖) L (𝓝 1) := by
    simpa only [hn] using (continuous_norm.tendsto n).comp
      (tendsto_snd : Tendsto (fun q : ℝ × DiracMomentum => q.2) L (𝓝 n))
  have hscale : Tendsto (fun q : ℝ × DiracMomentum => q.1 * ‖q.2‖) L atTop :=
    (tendsto_fst : Tendsto (fun q : ℝ × DiracMomentum => q.1) L atTop).atTop_mul_pos
      (by norm_num : (0 : ℝ) < 1) hnorm
  have hu' : TendstoUniformlyOn
      (fun q : ℝ × DiracMomentum => fun v => F ((q.1 * ‖q.2‖) • v))
        g L (Metric.sphere 0 1) := fun u hu0 => hscale.eventually (hu u hu0)
  have hnormpos : ∀ᶠ q : ℝ × DiracMomentum in L, 0 < ‖q.2‖ :=
    hnorm.eventually (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1))
  have hdir : Tendsto (fun q : ℝ × DiracMomentum => ‖q.2‖⁻¹ • q.2) L (𝓝 n) := by
    simpa only [inv_one, one_smul] using
      (hnorm.inv₀ (by norm_num : (1 : ℝ) ≠ 0)).smul
        (tendsto_snd : Tendsto (fun q : ℝ × DiracMomentum => q.2) L (𝓝 n))
  have hdirS : Tendsto (fun q : ℝ × DiracMomentum => ‖q.2‖⁻¹ • q.2)
      L (𝓝[Metric.sphere 0 1] n) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨hdir, ?_⟩
    filter_upwards [hnormpos] with q hq
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv,
      abs_of_pos hq, inv_mul_cancel₀ hq.ne']
  have hnS : n ∈ Metric.sphere (0 : DiracMomentum) 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using hn
  have ht := hu'.tendsto_comp (hg n hnS) hdirS
  apply ht.congr'
  filter_upwards [hnormpos] with q hq
  rw [smul_smul, mul_assoc, mul_inv_cancel₀ hq.ne', mul_one]

theorem integrable_complex_scaled_limit_zero {f : DiracMomentum → ℂ}
    (hi : Integrable f) {n : DiracMomentum} {c : ℂ}
    (ht : Tendsto (fun q : ℝ × DiracMomentum => f (q.1 • q.2))
      (atTop ×ˢ 𝓝 n) (𝓝 c)) : c = 0 := by
  by_contra hc
  exact scaled_joint_nonzero_limit_not_integrable (norm_ne_zero_iff.mpr hc) ht.norm hi.norm

/-- Under the source uniform angular-limit assumption, every direction
must have the stated contact value if the combined graph is absolutely
integrable. The real and imaginary parts are both constrained. -/
theorem contact_necessary_angular_cancellation
    (G : DiracMomentum → DiracMomentum → Fin 4 → DiracMatrix)
    (a M e : ℝ) {m : ℝ} (hm : 0 < m) (hw : DressedWardCompatible a M m G)
    {P : DiracMomentum} (hP : P ≠ 0) (C g : DiracMomentum → ℂ)
    (hu : TendstoUniformlyOn (fun r : ℝ => fun n : DiracMomentum => C (r • n))
      g atTop (Metric.sphere 0 1))
    (hg : ContinuousOn g (Metric.sphere 0 1))
    (hi : Integrable (fun k => doubleWardBubble G a M m e P k + C k))
    {n : DiracMomentum} (hn : ‖n‖ = 1) :
    g n = ((8 * e^2 * (Real.cosh (a * ⟪n, P⟫_ℝ) - 1) : ℝ) : ℂ) := by
  have hn0 : n ≠ 0 := by intro hh; simp [hh] at hn
  have hreal := fixedTransferScalar_joint_limit a M e hm hP n hn0
  have hb : Tendsto (fun q : ℝ × DiracMomentum => doubleWardBubble G a M m e P (q.1 • q.2))
      (atTop ×ˢ 𝓝 n) (𝓝 (((-8 * e^2 * (Real.cosh (a * ⟪n, P⟫_ℝ) - 1)) : ℝ) : ℂ)) := by
    have hh := (Complex.continuous_ofReal.tendsto _).comp hreal
    simpa only [Function.comp_def, doubleWardBubble_scalar G a M e hm hw, hn, div_one] using hh
  have hc := integrable_complex_scaled_limit_zero hi
    (hb.add (angular_uniform_limit_gives_joint_limit hu hg hn))
  push_cast at hc ⊢
  linear_combination hc

end UV
