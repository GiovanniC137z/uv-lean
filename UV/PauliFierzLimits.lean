import UV.PauliFierzHeat

/-! Strong dominated convergence of real continuous multipliers acting on a fixed column, using its scalar spectral law. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.PauliFierz.Spectral

set_option maxHeartbeats 1300000

open ContinuousLinearMap
variable {X:Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
variable {A:X →L[ℂ] X} (a:IsSelfAdjoint A) (u:X)

theorem square_apply {f:ℝ→ℝ} (c:Continuous f):
    ‖cfc f A u‖^2=∫ q,f q.val^2 ∂law a u:=by
  rw [int_law a u (c.pow 2).continuousOn,cfc_pow f 2 A c.continuousOn a,sq (cfc f A),
    mul_apply,←swap (A:=cfc f A) IsSelfAdjoint.cfc]
  exact (inner_self_eq_norm_sq (𝕜:=ℂ) _).symm

include a
theorem multiplier_lim {ι:Type} {l:Filter ι} [l.IsCountablyGenerated]
    {f:ι→ℝ→ℝ} (c:∀ i,Continuous (f i)) (hd:DenseRange A)
    {C:ℝ} (h:∀ᶠ i in l,∀ q:ℝ,q∈spectrum ℝ A→q≠0→‖f i q‖≤C)
    (d:∀ q:ℝ,q∈spectrum ℝ A→q≠0→Tendsto (fun i=>f i q) l (𝓝 0)):
    Tendsto (fun i=>‖cfc (f i) A u‖) l (𝓝 0):=by
  have k:Tendsto (fun i=>∫ q,f i q.val^2 ∂law a u) l (𝓝 (∫ _ :↥(spectrum ℝ A),(0:ℝ) ∂law a u)):=by
    refine tendsto_integral_filter_of_dominated_convergence (fun _=>C^2)
      (.of_forall fun i=>(((c i).comp continuous_subtype_val).pow 2).aestronglyMeasurable)
      ?_ (integrable_const _) ?_
    · filter_upwards [h] with i hi
      filter_upwards [law_away a u hd] with q hq
      rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (hi _ q.property hq) _
    filter_upwards [law_away a u hd] with q hq
    simpa using (d _ q.property hq).pow 2
  rw [integral_zero] at k
  have m:=k.sqrt
  simp_rw [←square_apply a u (c _),Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] at m
  exact m

end UV.PauliFierz.Spectral
