import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Tactic

/-! Extended-valued radial integration in Euclidean four-space. These identities
remain valid when the nonnegative integrals are infinite. -/

noncomputable section
open MeasureTheory Set Filter Function Metric
open scoped ENNReal Topology

namespace UV

/-- Nonnegative polar integration, with the actual Haar/sphere normalization. -/
theorem nonnegative_radial_lintegral
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    (μ : Measure E) [μ.IsAddHaarMeasure]
    (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ x, f ‖x‖ ∂μ) =
      (Module.finrank ℝ E : ℝ≥0∞) * μ (ball 0 1) *
        ∫⁻ r : ℝ in Ioi 0, ENNReal.ofReal (r ^ (Module.finrank ℝ E - 1)) * f r := by
  calc
    (∫⁻ x, f ‖x‖ ∂μ) =
        ∫⁻ x : ({(0)}ᶜ : Set E), f ‖x.1‖ ∂(μ.comap (↑)) := by
      rw [lintegral_subtype_comap (measurableSet_singleton _).compl
        (fun x : E => f ‖x‖), restrict_compl_singleton]
    _ = ∫⁻ x : sphere (0 : E) 1 × Ioi (0 : ℝ), f x.2
        ∂μ.toSphere.prod (.volumeIoiPow (Module.finrank ℝ E - 1)) := by
      exact μ.measurePreserving_homeomorphUnitSphereProd.lintegral_comp_emb
        (Homeomorph.measurableEmbedding _) (f ∘ Subtype.val ∘ Prod.snd)
    _ = μ.toSphere univ *
        ∫⁻ x : Ioi (0 : ℝ), f x ∂.volumeIoiPow (Module.finrank ℝ E - 1) := by
      rw [lintegral_prod _ (show AEMeasurable (fun x : sphere (0 : E) 1 × Ioi (0 : ℝ) => f x.2) _ from
        ((hf.comp measurable_subtype_coe).comp measurable_snd).aemeasurable)]
      simp only [lintegral_const, mul_comm]
    _ = _ := by
      rw [Measure.toSphere_apply_univ, Measure.volumeIoiPow,
        lintegral_withDensity_eq_lintegral_mul _ (by fun_prop)
          (show Measurable (fun r : Ioi (0 : ℝ) => f r) from
            hf.comp measurable_subtype_coe)]
      congr 1
      exact lintegral_subtype_comap measurableSet_Ioi
        (fun r : ℝ => ENNReal.ofReal (r ^ (Module.finrank ℝ E - 1)) * f r)

/-- The nonnegative radial formula in dimension four. -/
theorem nonnegative_radial_four (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ k : EuclideanSpace ℝ (Fin 4), f ‖k‖) =
      ENNReal.ofReal (2 * Real.pi ^ 2) *
        ∫⁻ r : ℝ in Ioi 0, ENNReal.ofReal (r ^ 3) * f r := by
  rw [nonnegative_radial_lintegral volume f hf]
  simp only [finrank_euclideanSpace, Fintype.card_fin, Nat.reduceSub]
  have hball : volume (ball (0 : EuclideanSpace ℝ (Fin 4)) 1) =
      ENNReal.ofReal (Real.pi ^ 2 / 2) := by
    rw [InnerProductSpace.volume_ball_of_dim_even (k := 2) (by simp)]
    norm_num
  rw [hball]
  have hc : (4 : ℝ≥0∞) * ENNReal.ofReal (Real.pi ^ 2 / 2) =
      ENNReal.ofReal (2 * Real.pi ^ 2) := by
    rw [show (4 : ℝ≥0∞) = ENNReal.ofReal (4 : ℝ) from by norm_num,
      ← ENNReal.ofReal_mul (by norm_num : 0 ≤ (4 : ℝ))]
    congr 1
    ring
  simp only [Nat.cast_ofNat]
  rw [hc]

/-- The exact square substitution on a nonnegative exterior ray. -/
theorem nonnegative_square_substitution {R : ℝ} (hR : 0 ≤ R)
    (f : ℝ → ℝ≥0∞) :
    (∫⁻ r : ℝ in Ioi R, ENNReal.ofReal (r ^ 3) * f (r ^ 2)) =
      ENNReal.ofReal (1 / 2 : ℝ) *
        ∫⁻ u : ℝ in Ioi (R ^ 2), ENNReal.ofReal u * f u := by
  have hd (r : ℝ) (_hr : r ∈ Ioi R) :
      HasDerivWithinAt (fun r : ℝ => r ^ 2) (2 * r) (Ioi R) r := by
    simpa using ((hasDerivAt_id r).pow 2).hasDerivWithinAt
  have hinj : InjOn (fun r : ℝ => r ^ 2) (Ioi R) := by
    intro r hr t ht he
    exact (sq_eq_sq₀ (hR.trans hr.le) (hR.trans ht.le)).1 he
  have himage : (fun r : ℝ => r ^ 2) '' Ioi R = Ioi (R ^ 2) := by
    ext u
    constructor
    · rintro ⟨r, hr, rfl⟩
      exact (sq_lt_sq₀ hR (hR.trans hr.le)).2 hr
    · intro hu
      refine ⟨Real.sqrt u, (Real.lt_sqrt hR).2 hu, ?_⟩
      exact Real.sq_sqrt ((sq_nonneg R).trans hu.le)
  have hc := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi hd hinj
    (fun u : ℝ => ENNReal.ofReal (u / 2) * f u)
  rw [himage] at hc
  have he : (∫⁻ r : ℝ in Ioi R,
      ENNReal.ofReal |2 * r| * (ENNReal.ofReal (r ^ 2 / 2) * f (r ^ 2))) =
      ∫⁻ r : ℝ in Ioi R, ENNReal.ofReal (r ^ 3) * f (r ^ 2) := by
    apply setLIntegral_congr_fun measurableSet_Ioi
    intro r hr
    have hr0 : 0 ≤ r := hR.trans hr.le
    dsimp only
    rw [abs_of_nonneg (by positivity : 0 ≤ 2 * r), ← mul_assoc,
      ← ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * r)]
    congr 1
    congr 1
    ring
  calc
    _ = ∫⁻ u : ℝ in Ioi (R ^ 2), ENNReal.ofReal (u / 2) * f u := (hc.trans he).symm
    _ = ∫⁻ u : ℝ in Ioi (R ^ 2),
        ENNReal.ofReal (1 / 2 : ℝ) * (ENNReal.ofReal u * f u) := by
      apply lintegral_congr
      intro u
      rw [← mul_assoc, ← ENNReal.ofReal_mul (by norm_num : 0 ≤ (1 / 2 : ℝ))]
      congr 1
      congr 1
      ring
    _ = _ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

/-- The radial variable is the squared Euclidean momentum, with the exact
four-dimensional angular factor. -/
theorem nonnegative_radial_norm_sq_four (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ k : EuclideanSpace ℝ (Fin 4), f (‖k‖ ^ 2)) =
      ENNReal.ofReal (Real.pi ^ 2) *
        ∫⁻ u : ℝ in Ioi 0, ENNReal.ofReal u * f u := by
  rw [nonnegative_radial_four (fun r : ℝ => f (r ^ 2)) (hf.comp (measurable_id.pow_const 2)),
    nonnegative_square_substitution (R := 0) (by norm_num) f]
  simp only [zero_pow (by norm_num : 2 ≠ 0)]
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * Real.pi ^ 2)]
  congr 1
  congr 1
  ring

/-- The exact exterior four-dimensional norm-square change of variables, with
infinite values retained. -/
theorem nonnegative_radial_norm_sq_four_exterior_of_measurable_tail (f : ℝ → ℝ≥0∞)
    {R : ℝ} (hR : 0 ≤ R) (hf : Measurable ((Ioi (R ^ 2)).indicator f)) :
    (∫⁻ k : EuclideanSpace ℝ (Fin 4) in {k | R < ‖k‖}, f (‖k‖ ^ 2)) =
      ENNReal.ofReal (Real.pi ^ 2) *
        ∫⁻ u : ℝ in Ioi (R ^ 2), ENNReal.ofReal u * f u := by
  let g : ℝ → ℝ≥0∞ := (Ioi (R ^ 2)).indicator f
  have hg : Measurable g := hf
  have hleft : (∫⁻ k : EuclideanSpace ℝ (Fin 4), g (‖k‖ ^ 2)) =
      ∫⁻ k : EuclideanSpace ℝ (Fin 4) in {k | R < ‖k‖}, f (‖k‖ ^ 2) := by
    rw [← lintegral_indicator (measurableSet_lt measurable_const measurable_norm)]
    apply lintegral_congr
    intro k
    have he : R ^ 2 < ‖k‖ ^ 2 ↔ R < ‖k‖ := sq_lt_sq₀ hR (norm_nonneg k)
    simp [g, indicator_apply, he]
  have hright : (∫⁻ u : ℝ in Ioi 0, ENNReal.ofReal u * g u) =
      ∫⁻ u : ℝ in Ioi (R ^ 2), ENNReal.ofReal u * f u := by
    have hi : (fun u : ℝ => ENNReal.ofReal u * g u) =
        (Ioi (R ^ 2)).indicator (fun u : ℝ => ENNReal.ofReal u * f u) := by
      ext u
      simp only [g, indicator_apply]
      split_ifs <;> simp
    rw [hi, lintegral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi]
    rw [inter_eq_left.2 (show Ioi (R ^ 2) ⊆ Ioi (0 : ℝ) from
      fun _ hu => lt_of_le_of_lt (sq_nonneg R) hu)]
  rw [← hleft, nonnegative_radial_norm_sq_four g hg, hright]

/-- Globally measurable specialization of the exterior identity. -/
theorem nonnegative_radial_norm_sq_four_exterior (f : ℝ → ℝ≥0∞)
    (hf : Measurable f) {R : ℝ} (hR : 0 ≤ R) :
    (∫⁻ k : EuclideanSpace ℝ (Fin 4) in {k | R < ‖k‖}, f (‖k‖ ^ 2)) =
      ENNReal.ofReal (Real.pi ^ 2) *
        ∫⁻ u : ℝ in Ioi (R ^ 2), ENNReal.ofReal u * f u :=
  nonnegative_radial_norm_sq_four_exterior_of_measurable_tail f hR
    (hf.indicator measurableSet_Ioi)

/-- Continuity is needed only on the exterior ray, as in the source's C2
radial multiplier assumption. There is no condition inside the cutoff. -/
theorem nonnegative_radial_norm_sq_four_exterior_of_continuousOn (f : ℝ → ℝ≥0∞)
    {R : ℝ} (hR : 0 ≤ R) (hf : ContinuousOn f (Ioi (R ^ 2))) :
    (∫⁻ k : EuclideanSpace ℝ (Fin 4) in {k | R < ‖k‖}, f (‖k‖ ^ 2)) =
      ENNReal.ofReal (Real.pi ^ 2) *
        ∫⁻ u : ℝ in Ioi (R ^ 2), ENNReal.ofReal u * f u := by
  classical
  apply nonnegative_radial_norm_sq_four_exterior_of_measurable_tail f hR
  exact hf.measurable_piecewise continuousOn_const measurableSet_Ioi

end UV
