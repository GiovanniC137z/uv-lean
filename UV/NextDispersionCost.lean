import UV.NextDispersionContinuous
import UV.RemainingRadialIntegral

/-! The radial shell gives a quadratic lower bound for the actual Euclidean
four-ball. Extended nonnegative integrals retain any infrared divergence.
The integration radius is a diagnostic variable and never enters F or D. -/
noncomputable section
open MeasureTheory Set Polynomial Filter
open scoped Topology ENNReal
namespace UV.DispersionNodes

/-- Absolute scalar contraction of the transverse Hessian with its photon line. -/
def sewnCost (F D : ℝ → ℝ) (q : EuclideanSpace ℝ (Fin 4)) : ℝ≥0∞ :=
  ENNReal.ofReal |D (‖q‖^2) * (‖q‖^2 * F (‖q‖^2))|

/-- The angular integral contributes exactly π² for squared Euclidean momentum.
Only a pointwise lower bound on the photon line on the shell is needed. -/
theorem radial_sewing_lower {F D : ℝ → ℝ} (hf : ContinuousOn F (Ioi 0))
    {Z Y Λ : ℝ} (hZ : 0 < Z) (hY : 0 < Y) (hΛ : 0 ≤ Λ)
    (hD : ∀ X ∈ Icc Y (Λ^2), Z/X ≤ D X) :
    ENNReal.ofReal (Real.pi^2 * (Z * ∫ x in Icc Y (Λ^2), |x * F x|)) ≤
      ∫⁻ q in {k : EuclideanSpace ℝ (Fin 4) | ‖k‖ ≤ Λ}, sewnCost F D q := by
  classical
  let S := Icc Y (Λ^2)
  let g := S.piecewise (fun x => ENNReal.ofReal (Z/x * |x * F x|)) (fun _ => 0)
  have hs : S ⊆ Ioi 0 := fun _ hx => hY.trans_le hx.1
  have hc : ContinuousOn (fun x => |x * F x|) S :=
    (continuousOn_id.mul (hf.mono hs)).abs
  have hg : Measurable g := by
    have ht := (continuousOn_const (c:=Z)).div continuousOn_id
      (s:=S) (fun _ hx => (hY.trans_le hx.1).ne')
    have hm : ContinuousOn (fun x => ENNReal.ofReal (Z/x * |x * F x|)) S :=
      ENNReal.continuous_ofReal.comp_continuousOn (ht.mul hc)
    exact hm.measurable_piecewise (continuousOn_const (c:=(0:ℝ≥0∞))) measurableSet_Icc
  have hrad : ENNReal.ofReal (Z * ∫ x in S, |x * F x|) ≤
      ∫⁻ x in Ioi (0:ℝ), ENNReal.ofReal x * g x := by
    rw [← integral_const_mul,ofReal_integral_eq_lintegral_ofReal
      (hc.integrableOn_Icc.const_mul Z) (.of_forall fun x => mul_nonneg hZ.le (abs_nonneg _))]
    refine le_trans ?_ (lintegral_mono_set hs)
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem (show MeasurableSet S from measurableSet_Icc)] with x hx
    have hx' := hY.trans_le hx.1
    unfold g
    rw [piecewise_eq_of_mem _ _ _ hx,← ENNReal.ofReal_mul hx'.le, ← mul_assoc, mul_div_cancel₀ _ hx'.ne']
  rw [ENNReal.ofReal_mul (by positivity : 0 ≤ Real.pi^2)]
  refine (mul_le_mul_left' hrad _).trans ?_
  rw [← nonnegative_radial_norm_sq_four g hg,
    ← lintegral_indicator (measurableSet_le measurable_norm measurable_const)]
  apply lintegral_mono
  intro q
  dsimp only
  by_cases hq : ‖q‖^2 ∈ S
  · have hx := hY.trans_le hq.1
    have hq' : q ∈ {k : EuclideanSpace ℝ (Fin 4) | ‖k‖ ≤ Λ} :=
      (sq_le_sq₀ (norm_nonneg q) hΛ).mp hq.2
    have hd := hD _ hq
    unfold g
    rw [piecewise_eq_of_mem _ _ _ hq,indicator_of_mem hq']
    unfold sewnCost
    rw [abs_mul (D _),abs_of_pos ((div_pos hZ hx).trans_le hd)]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hd (abs_nonneg _))
  · unfold g
    rw [piecewise_eq_of_notMem _ _ _ hq]
    exact zero_le _

/-- A single gapped positive band forces at least quadratic growth through
four-dimensional Euclidean radius Λ. This holds after arbitrary finite
polynomial additions to the transverse scalar, and even for photon lower
bounds required only at sufficiently large squared momentum. -/
theorem quadratic_cost {N : ℕ} {ρ : Measure ℝ} (hs : ∀ᵐ s ∂ρ, 0 ≤ s)
    (p : ℝ[X]) (hp : p.degree < N) (P : ℝ → ℝ[X]) (hP : ∀ᵐ s ∂ρ, (P s).degree < N)
    (hi : ∀ i : Fin (N+1), Integrable (fun s => subtracted P s (sample i)) ρ)
    {a b : ℝ} (hb : 0 ≤ b) (hm : 0 < ρ.real (Icc a b))
    {D : ℝ → ℝ} {Z : ℝ} (hZ : 0 < Z) (hD : ∀ᶠ X in atTop, Z/X ≤ D X) :
    let F := fun x => p.eval x + ∫ s, subtracted P s x ∂ρ
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ Λ : ℝ in atTop,
      ENNReal.ofReal (C * Λ^2) ≤
        ∫⁻ q in {k : EuclideanSpace ℝ (Fin 4) | ‖k‖ ≤ Λ}, sewnCost F D q := by
  intro F
  obtain ⟨c,hc,h⟩ := band_shell hs p hp P hP hi hb hm
  let A := 2*((N:ℝ)+1)
  have hA : 0 < A := by unfold A; positivity
  refine ⟨Real.pi^2*(Z*(c/((N:ℝ)+1)))/A, by positivity, ?_⟩
  obtain ⟨L,hL⟩ := eventually_atTop.1 hD
  have ht : Tendsto (fun Λ : ℝ => Λ^2/A) atTop atTop :=
    (tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).atTop_div_const hA
  filter_upwards [eventually_gt_atTop (0:ℝ), ht.eventually (eventually_ge_atTop b),
    ht.eventually (eventually_ge_atTop L)] with Λ hΛ hb' hL'
  let Y := Λ^2/A
  have hY : 0 < Y := by unfold Y; positivity
  have hl := (h Y hY hb').2
  rw [show 2*((N:ℝ)+1)*Y = Λ^2 from mul_div_cancel₀ _ hA.ne'] at hl
  refine le_trans ?_ (radial_sewing_lower (D:=D) (dispersion_continuous hs p P hP hi)
    hZ hY hΛ.le (fun X hX => hL X (hL'.trans hX.1)))
  apply ENNReal.ofReal_le_ofReal
  exact (show Real.pi^2*(Z*(c/((N:ℝ)+1)))/A * Λ^2 =
    Real.pi^2*(Z*(c/((N:ℝ)+1)*Y)) by unfold Y; ring).le.trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hl hZ.le) (sq_nonneg _))

theorem infinite_cost {F D : ℝ → ℝ}
    (hl : ∃ C : ℝ, 0 < C ∧ ∀ᶠ Λ : ℝ in atTop,
      ENNReal.ofReal (C * Λ^2) ≤
        ∫⁻ q in {k : EuclideanSpace ℝ (Fin 4) | ‖k‖ ≤ Λ}, sewnCost F D q) :
    (∫⁻ q, sewnCost F D q) = ⊤ := by
  obtain ⟨C,hc,h⟩ := hl
  have ht : Tendsto (fun Λ : ℝ => C*Λ^2) atTop atTop :=
    (tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).const_mul_atTop hc
  apply top_unique
  apply le_of_tendsto (ENNReal.tendsto_ofReal_atTop.comp ht)
  filter_upwards [h] with Λ hΛ
  exact hΛ.trans (lintegral_mono' Measure.restrict_le_self le_rfl)

end UV.DispersionNodes
