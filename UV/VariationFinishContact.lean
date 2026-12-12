import UV.VariationFinishHeat

/-! The mixed contact from two noncommuting insertions. Taking a
difference quotient of the first integral avoids any hypothesis on
third derivatives, and never exchanges the two insertion orders. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace UV.VariationFinish

variable {E : Type*} [NormedRing E] [NormedAlgebra ℝ E] [CompleteSpace E]

def single (P : ℝ → E) (U : E) (t : ℝ) :=
  ∫ v in (0:ℝ)..t, P (t-v) * U * P v

def productVariation (P Q D : ℝ → E) (V V' W : E) (r t : ℝ) :=
  D (r-t) * V * P t + Q (r-t) * W * P t + Q (r-t) * V' * D t

def contact (P : ℝ → E) (U V W : E) (r : ℝ) :=
  -(∫ t in (0:ℝ)..r, productVariation P P (fun s => -single P U s) V V W r t)

variable {P : ℝ → E}

def Contractive (P : ℝ → E) := ∀ t : ℝ, 0 ≤ t → ‖P t‖ ≤ 1

omit [NormedAlgebra ℝ E] [CompleteSpace E] in
theorem triple (A B C : E) : ‖A*B*C‖ ≤ ‖A‖ * ‖B‖ * ‖C‖ :=
  (norm_mul_le ..).trans (mul_le_mul_of_nonneg_right (norm_mul_le ..) (norm_nonneg _))

omit [CompleteSpace E] in
theorem single_bound (hp : Contractive P) (U : E) {r : ℝ} (hr : 0 ≤ r) :
    ‖single P U r‖ ≤ r * ‖U‖ := by
  have h (t) (ht : t ∈ uIoc (0:ℝ) r) : ‖P (r-t)*U*P t‖ ≤ ‖U‖ := by
    rw [uIoc_of_le hr] at ht
    apply (triple ..).trans
    apply (mul_le_of_le_one_right (by positivity) (hp t ht.1.le)).trans
    exact mul_le_of_le_one_left (norm_nonneg _) (hp _ (sub_nonneg.mpr ht.2))
  simpa only [sub_zero,abs_of_nonneg hr,mul_comm] using
    intervalIntegral.norm_integral_le_of_norm_le_const h

omit [CompleteSpace E] in
theorem contact_bound (hp : Contractive P) (U V W : E) {r : ℝ} (hr : 0 ≤ r) :
    ‖contact P U V W r‖ ≤ r * ‖W‖ + r^2 * ‖U‖ * ‖V‖ := by
  have h (t) (ht : t ∈ uIoc (0:ℝ) r) :
      ‖productVariation P P (fun s => -single P U s) V V W r t‖ ≤ ‖W‖+r*‖U‖*‖V‖ := by
    rw [uIoc_of_le hr] at ht
    have h1 := sub_nonneg.mpr ht.2
    have h2 := ht.1.le
    unfold productVariation
    apply (norm_add_le ..).trans
    apply (add_le_add_left (triple ..) _).trans
    apply (add_le_add_right (norm_add_le ..) _).trans
    apply (add_le_add_right (add_le_add (triple ..) (triple ..)) _).trans
    rw [norm_neg,norm_neg]
    calc
      _ ≤ ((r-t)*‖U‖*‖V‖*1 + 1*‖W‖*1) + 1*‖V‖*(t*‖U‖) := by
        gcongr <;> first | exact hp _ h1 | exact hp _ h2 | exact single_bound hp U h1 | exact single_bound hp U h2
      _ = _ := by ring
  rw [contact,norm_neg]
  apply (intervalIntegral.norm_integral_le_of_norm_le_const h).trans_eq
  rw [sub_zero,abs_of_nonneg hr]; ring

theorem insertion_joint :
    Continuous (fun p : (E × E × E) × ℝ => insertion p.1.1 p.1.2.1 p.1.2.2 p.2) := by
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous _ continuous_snd
  exact ((heat_cont.comp (continuous_fst.fst.fst.prodMk
    (continuous_fst.snd.sub continuous_snd))).mul continuous_fst.fst.snd.snd).mul
    (heat_cont.comp (continuous_fst.fst.snd.fst.prodMk continuous_snd))

private def kernel (A V : E) (r : ℝ) (p : E × E × E × E) (t : ℝ) :=
  productVariation (heat A) (heat p.1) (fun s => -insertion p.1 A p.2.2.1 s) V p.2.1 p.2.2.2 r t

private theorem kernel_cont (A V : E) (r : ℝ) :
    Continuous (Function.uncurry (kernel A V r)) := by
  let T := (E × E × E × E) × ℝ
  have hi {g : T → ℝ} (hg : Continuous g) :
      Continuous (fun p : T => -insertion p.1.1 A p.1.2.2.1 (g p)) :=
    (insertion_joint.comp ((continuous_fst.fst.prodMk
      (continuous_const.prodMk continuous_fst.snd.snd.fst)).prodMk hg)).neg
  have hq : Continuous (fun p : T => heat p.1.1 (r-p.2)) :=
    heat_cont.comp (continuous_fst.fst.prodMk (continuous_const.sub continuous_snd))
  have hp : Continuous (fun p : T => heat A p.2) := (heat_time A).comp continuous_snd
  exact ((((hi (continuous_const.sub continuous_snd)).mul continuous_const).mul hp).add
    ((hq.mul continuous_fst.snd.snd.snd).mul hp)).add ((hq.mul continuous_fst.snd.fst).mul (hi continuous_snd))

private def mixedQuot (A V : E) (r : ℝ) (p : E × E × E × E) :=
  -(∫ t in (0:ℝ)..r, kernel A V r p t)

private theorem quotient (A B V D : E) (r t : ℝ) :
    t • (-insertion B B D r - -insertion A A V r) =
      mixedQuot A V r (B, D, t • (B-A), t • (D-V)) := by
  have hc (X Y : E) : Continuous (fun v => heat X (r-v)*Y*heat X v) :=
    (((heat_time X).comp (continuous_const.sub continuous_id)).mul continuous_const).mul (heat_time X)
  have he (v : ℝ) :
      -insertion B A (t • (B-A)) v = t • (heat B v - heat A v) := by
    rw [heat_difference,smul_neg,insertion,insertion,← intervalIntegral.integral_smul]
    simp only [smul_mul_assoc,mul_smul_comm]
  rw [neg_sub_neg,← neg_sub,smul_neg,insertion,insertion,← intervalIntegral.integral_sub
    ((hc B D).intervalIntegrable ..) ((hc A V).intervalIntegrable ..),
    ← intervalIntegral.integral_smul,mixedQuot]
  congr 1
  apply intervalIntegral.integral_congr
  intro x _
  simp only [kernel,productVariation,he,mul_smul_comm,smul_mul_assoc,← smul_add]
  congr 1
  noncomm_ring

/-- U is the variation of the generator, V its second directional
coefficient and W the variation of V. This assertion computes the
derivative of the actual first Duhamel integral. -/
theorem mixed_derivative {A B : ℝ → E} {U W : E} {x : ℝ}
    (ha : HasDerivAt A U x) (hb : HasDerivAt B W x) (r : ℝ) :
    HasDerivAt (fun y => -insertion (A y) (A y) (B y) r)
      (contact (heat (A x)) U (B x) W r) x := by
  have hc : Continuous (mixedQuot (A x) (B x) r) :=
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (kernel_cont (A x) (B x) r) continuous_const).neg
  have h1 := ha.continuousAt.tendsto.comp (show Tendsto (fun t => x + t)
      (𝓝[≠] (0:ℝ)) (𝓝 x) by
    simpa only [add_zero] using (show Tendsto id (𝓝[≠] (0:ℝ)) (𝓝 (0:ℝ)) from nhdsWithin_le_nhds).const_add x)
  have h1b := hb.continuousAt.tendsto.comp (show Tendsto (fun t => x + t)
      (𝓝[≠] (0:ℝ)) (𝓝 x) by
    simpa only [add_zero] using (show Tendsto id (𝓝[≠] (0:ℝ)) (𝓝 (0:ℝ)) from nhdsWithin_le_nhds).const_add x)
  have h2 := hasDerivAt_iff_tendsto_slope_zero.mp ha
  have h3 := hasDerivAt_iff_tendsto_slope_zero.mp hb
  apply hasDerivAt_iff_tendsto_slope_zero.mpr
  refine (hc.continuousAt.tendsto.comp (h1.prodMk_nhds (h1b.prodMk_nhds (h2.prodMk_nhds h3)))).congr' ?_
  filter_upwards with t
  exact (quotient (A x) (A (x+t)) (B x) (B (x+t)) r t⁻¹).symm

end UV.VariationFinish
