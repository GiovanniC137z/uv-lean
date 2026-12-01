import UV.MovingAngularNovParseval
import UV.MovingAngularNovWord

/-! Closing all cut times simultaneously with the angular weight of the
complete chronological word on one side. -/
noncomputable section
open MeasureTheory Set Real
open scoped ComplexConjugate ComplexInnerProductSpace
namespace UV.MovingChargedDepth

open private UV.MovingChargedDepth.polarized from UV.MovingSeamTrace
open private UV.MovingChargedDepth.SeamTransform.parameter_measurable
  UV.MovingChargedDepth.SeamTransform.sq_integrable from UV.MovingAngularNovParseval

private theorem seam_paired {X : Type*} [MeasurableSpace X] {μ ν : Measure X}
    [IsFiniteMeasure μ] (F : SeamTransform μ ν) (f g : X → ℂ) (hf : Measurable f) (hg : Measurable g)
    (M N : ℝ) (hM : ∀ t, ‖f t‖ ≤ M) (hN : ∀ t, ‖g t‖ ≤ N) :
    let J := seamIntegral μ F.wave
    Integrable (fun ξ => conj (J f ξ)*J g ξ) ν ∧
    (∫ ξ, conj (J f ξ)*J g ξ ∂ν) = (F.scale : ℂ) * ∫ x, conj (f x)*g x ∂μ ∧
    (∫ ξ, ‖conj (J f ξ)*J g ξ‖ ∂ν) ≤ F.scale *
      (sqrt (∫ x, ‖f x‖^2 ∂μ)*sqrt (∫ x, ‖g x‖^2 ∂μ)) := by
  intro J
  have meas (v : X → ℂ) (hv : Measurable v) : Measurable (J v) :=
    F.parameter_measurable (hv.comp measurable_snd) measurable_id
  have ofT (v : X → ℂ) (hv : Measurable v) (C : ℝ) (hC : ∀ t, ‖v t‖ ≤ C) : MemLp v 2 μ :=
    MemLp.of_bound hv.aestronglyMeasurable C (ae_of_all _ hC)
  have ofF (v : X → ℂ) (hv : Measurable v) (C : ℝ) (hC : ∀ t, ‖v t‖ ≤ C) : MemLp (J v) 2 ν :=
    (memLp_two_iff_integrable_sq_norm (meas v hv).aestronglyMeasurable).mpr (F.energy v hv C hC).1
  let u := (ofT f hf M hM).toLp f
  let v := (ofT g hg N hN).toLp g
  let U := (ofF f hf M hM).toLp (J f)
  let V := (ofF g hg N hN).toLp (J g)
  have hu : ⇑u =ᵐ[μ] f := (ofT f hf M hM).coeFn_toLp
  have hv : ⇑v =ᵐ[μ] g := (ofT g hg N hN).coeFn_toLp
  have hU : ⇑U =ᵐ[ν] J f := (ofF f hf M hM).coeFn_toLp
  have hV : ⇑V =ᵐ[ν] J g := (ofF g hg N hN).coeFn_toLp
  have norms (w : X → ℂ) (hw : Measurable w) (D : ℝ) (hD : ∀ t, ‖w t‖≤D)
      (z : Lp ℂ 2 μ) (Z : Lp ℂ 2 ν) (hz : ⇑z =ᵐ[μ] w) (hZ : ⇑Z =ᵐ[ν] J w) :
      ‖Z‖^2=F.scale*‖z‖^2 := by
    rw [UV.opening_l2_norm_square ν Z,UV.opening_l2_norm_square μ z,
      integral_congr_ae (hZ.mono fun _ e => congrArg (fun p : ℂ => ‖p‖^2) e),
      integral_congr_ae (hz.mono fun _ e => congrArg (fun p : ℂ => ‖p‖^2) e)]
    exact (F.energy _ hw D hD).2
  have linear (c : ℂ) (ξ : X) : J (fun x => f x+c*g x) ξ=J f ξ+c*J g ξ := by
    have hi (w : X → ℂ) (hw : Measurable w) (D : ℝ) (hD : ∀ t, ‖w t‖≤D) :
        Integrable (fun t => w t * F.wave (ξ,t)) μ :=
      Integrable.of_bound (hw.mul (F.measurable.comp measurable_prodMk_left)).aestronglyMeasurable
        D (ae_of_all _ (fun x => by rw [norm_mul,F.unit_norm,mul_one]; exact hD x))
    simp only [J,seamIntegral,add_mul,mul_assoc]
    rw [integral_add (hi f hf M hM) ((hi g hg N hN).const_mul c),integral_const_mul]
  have hP := UV.MovingChargedDepth.polarized u v U V F.scale (norms g hg N hN v V hv hV) (by
    intro c
    apply norms (fun t => f t+c*g t) (hf.add (measurable_const.mul hg)) (M+‖c‖*N)
      (fun t => (norm_add_le ..).trans (add_le_add (hM _) (by rw [norm_mul]; gcongr; exact hN _)))
    · filter_upwards [Lp.coeFn_add u (c • v),Lp.coeFn_smul c v,hu,hv] with t h1 h2 h3 h4
      simp only [h1,Pi.add_apply,h2,Pi.smul_apply,h3,h4,smul_eq_mul]
    · filter_upwards [Lp.coeFn_add U (c • V),Lp.coeFn_smul c V,hU,hV] with t h1 h2 h3 h4
      simp only [h1,Pi.add_apply,h2,Pi.smul_apply,h3,h4,smul_eq_mul]
      exact (linear c t).symm)
  have pair {m : Measure X} (x y : Lp ℂ 2 m) (p q : X → ℂ) (hx : ⇑x =ᵐ[m] p) (hy : ⇑y =ᵐ[m] q) :
      inner ℂ x y=∫ t, conj (p t)*q t ∂m := by
    rw [L2.inner_def]; apply integral_congr_ae
    filter_upwards [hx,hy] with t h₁ h₂
    rw [h₁,h₂,RCLike.inner_apply']
  rw [pair U V _ _ hU hV,pair u v _ _ hu hv] at hP
  have a := ofF f hf M hM
  have b := ofF g hg N hN
  have H := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (ae_of_all ν fun t => norm_nonneg (J f t)) (ae_of_all ν fun t => norm_nonneg (J g t))
    (by simpa using a.norm) (by simpa using b.norm)
  simp only [rpow_two,←sqrt_eq_rpow] at H
  have hh : Integrable (fun ξ => ‖J f ξ‖*‖J g ξ‖) ν := a.norm.integrable_mul b.norm
  refine ⟨hh.mono' ((Complex.continuous_conj.measurable.comp (meas f hf)).mul
    (meas g hg)).aestronglyMeasurable (ae_of_all _ (fun t => by simp)),hP,?_⟩
  simp only [norm_mul,RCLike.norm_conj]
  apply H.trans_eq
  change sqrt (∫ ξ, ‖seamIntegral μ F.wave f ξ‖^2 ∂ν)*sqrt (∫ ξ, ‖seamIntegral μ F.wave g ξ‖^2 ∂ν)=_
  rw [(F.energy f hf M hM).2,(F.energy g hg N hN).2]
  simp only [sqrt_mul F.scale_pos.le]
  linear_combination (sqrt (∫ x, ‖f x‖^2 ∂μ)*sqrt (∫ x, ‖g x‖^2 ∂μ))*(sq_sqrt F.scale_pos.le)

/-- The simultaneous integral in L temporal frequencies uses the manuscript's
angular phase (no 2π in its exponent). -/
def jointSeamAmplitude {n : ℕ} (a b : ℝ) (f : (Fin n → ℝ) → ℂ) (ξ : Fin n → ℝ) : ℂ :=
  seamIntegral (seamCubeMeasure n (volume.restrict (Ioc a b)))
    (fun z => ∏ i, UV.openingFourierWave (z.1 i) (z.2 i)) f ξ

/-- Exact recovery of the diagonal and absolute product-of-end-norms bound,
with one nonseparable weight on the whole word. No independence between
coordinates of W is required. -/
theorem correlated_seam_closure {n : ℕ} {a b : ℝ} (hab : a<b)
    (A B : Fin n → ℝ → ℂ) (hA : ∀ i, Measurable (A i)) (hB : ∀ i, Measurable (B i))
    (M N : Fin n → ℝ) (hM : ∀ i t, ‖A i t‖ ≤ M i) (hN : ∀ i t, ‖B i t‖ ≤ N i)
    (W : (Fin n → ℝ) → ℝ) (hW : Measurable W) (hWbound : ∀ y, |W y| ≤ 1) :
    let U := fun y : Fin n → ℝ => (W y : ℂ)*∏ i, A i (y i)
    let V := fun y : Fin n → ℝ => ∏ i, B i (y i)
    let K := fun ξ : Fin n → ℝ => jointSeamAmplitude a b U (-ξ)*jointSeamAmplitude a b V ξ
    Integrable K ∧
    (∫ ξ, K ξ) = (((2*π)^n : ℝ) : ℂ) *
      ∫ y, U y*V y ∂seamCubeMeasure n (volume.restrict (Ioc a b)) ∧
    (∫ ξ, ‖K ξ‖) ≤ (2*π)^n *
      ∏ i, sqrt (∫ t in Ioc a b, ‖A i t‖^2)*sqrt (∫ t in Ioc a b, ‖B i t‖^2) := by
  intro U V K
  let μ := volume.restrict (Ioc a b)
  let m := seamCubeMeasure n μ
  haveI : IsFiniteMeasure μ := ⟨by simp [μ]⟩
  haveI : IsFiniteMeasure m := inferInstanceAs (IsFiniteMeasure (Measure.pi (fun _ : Fin n => μ)))
  obtain ⟨F,hw,hc⟩ := seam_cube_transform hab n
  have mprod (f : Fin n → ℝ → ℂ) (hf : ∀ i, Measurable (f i)) :
      Measurable (fun y : Fin n → ℝ => ∏ i, f i (y i)) :=
    Finset.measurable_prod _ fun i _ => (hf i).comp (measurable_pi_apply i)
  have bprod (f : Fin n → ℝ → ℂ) (D : Fin n → ℝ) (hD : ∀ i t, ‖f i t‖ ≤ D i) (y : Fin n → ℝ) :
      ‖∏ i, f i (y i)‖ ≤ ∏ i, D i := by
    rw [norm_prod]; exact Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun i _ => hD i _)
  have uprod (y : Fin n → ℝ) : ‖U y‖ ≤ ‖∏ i, A i (y i)‖ := by
    change ‖(W y : ℂ)*_‖ ≤ _
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (hWbound y)
  let f := fun y => conj (U y)
  have mf : Measurable f := Complex.continuous_conj.measurable.comp
    ((Complex.continuous_ofReal.measurable.comp hW).mul (mprod A hA))
  have h := seam_paired F f V mf (mprod B hB) (∏ i, M i) (∏ i,N i)
    (fun y => by simpa [f] using (uprod y).trans (bprod A M hM y)) (bprod B N hN)
  have kernel (ξ : Fin n → ℝ) : K ξ =
      conj (seamIntegral m F.wave f ξ) * seamIntegral m F.wave V ξ := by
    simp only [K,jointSeamAmplitude,seamIntegral,←integral_conj,f,map_mul,RCLike.conj_conj,hw,
      map_prod,UV.opening_fourier_wave_conj,Pi.neg_apply,m,μ]
  have equivK : K = fun ξ => conj (seamIntegral m F.wave f ξ) * seamIntegral m F.wave V ξ := funext kernel
  have hs (g : Fin n → ℝ → ℂ) :
      sqrt (∫ y, ‖∏ i, g i (y i)‖^2 ∂m) = ∏ i,sqrt (∫ t, ‖g i t‖^2 ∂μ) := by
    simp only [norm_prod,←Finset.prod_pow]
    change sqrt (∫ y : Fin n → ℝ, ∏ i, ‖g i (y i)‖^2 ∂Measure.pi (fun _ => μ)) = _
    rw [integral_fintype_prod_eq_prod (μ := fun _ : Fin n => μ) (fun i t => ‖g i t‖^2)]
    apply (sqrt_eq_iff_eq_sq (Finset.prod_nonneg (fun _ _ => integral_nonneg (fun _ => sq_nonneg _)))
      (Finset.prod_nonneg (fun _ _ => sqrt_nonneg _))).mpr
    rw [←Finset.prod_pow]
    exact Finset.prod_congr rfl fun i _ => (sq_sqrt (integral_nonneg (fun _ => sq_nonneg _))).symm
  refine ⟨equivK ▸ h.1, ?_, ?_⟩
  · rw [equivK]
    simpa only [f,RCLike.conj_conj,hc] using h.2.1
  · rw [equivK]
    apply h.2.2.trans
    simp only [f,RCLike.norm_conj,hc]
    have hu : (∫ y, ‖U y‖^2 ∂m) ≤ ∫ y, ‖∏ i, A i (y i)‖^2 ∂m := by
      apply integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _)
        (UV.MovingChargedDepth.SeamTransform.sq_integrable m (mprod A hA) (∏ i,M i) (bprod A M hM))
      exact ae_of_all _ fun y => pow_le_pow_left₀ (norm_nonneg _) (uprod y) _
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    change sqrt (∫ x, ‖U x‖^2 ∂m)*sqrt (∫ x, ‖∏ i, B i (x i)‖^2 ∂m) ≤ ∏ i, sqrt (∫ t, ‖A i t‖^2 ∂μ)*sqrt (∫ t, ‖B i t‖^2 ∂μ)
    rw [Finset.prod_mul_distrib, ← hs A, ← hs B]
    exact mul_le_mul_of_nonneg_right (sqrt_le_sqrt hu) (sqrt_nonneg _)
/-- The off-diagonal extension uses the actual chronological multiplier on
the first half of the cut, even when every jump time depends on every seam. -/
theorem angular_word_seam {n : ℕ} {ι : Type*} [Fintype ι] {T δ ρ : ℝ} (hT : 0<T)
    (j₀ : ℝ) (ℓ : ℤ) (sign : ι → ℤ) {τ : ι → (Fin n → ℝ) → ℝ}
    (hτ : ∀ i, Measurable (τ i)) {X : ℝ → ℝ} (hX : Measurable X)
    (hρ : 0 < ρ) (hmin : ∀ t ∈ Ioc 0 T, ρ ≤ X t)
    (hδ : 0 < δ) (hgap : ∀ k : ℤ, δ ≤ |j₀ + ℓ*(k : ℝ)|)
    (A B : Fin n → ℝ → ℂ) (hA : ∀ i, Measurable (A i)) (hB : ∀ i, Measurable (B i))
    (M N : Fin n → ℝ) (hM : ∀ i t, ‖A i t‖ ≤ M i) (hN : ∀ i t, ‖B i t‖ ≤ N i) :
    let W := angularWordWeight j₀ δ T ℓ sign τ X
    let U := fun y : Fin n → ℝ => (W y : ℂ)*∏ i, A i (y i)
    let V := fun y : Fin n → ℝ => ∏ i, B i (y i)
    let K := fun ξ : Fin n → ℝ => jointSeamAmplitude 0 T U (-ξ)*jointSeamAmplitude 0 T V ξ
    Integrable K ∧
    (∫ ξ, K ξ) = (((2*π)^n : ℝ) : ℂ) *
      ∫ y, U y*V y ∂seamCubeMeasure n (volume.restrict (Ioc 0 T)) ∧
    (∫ ξ, ‖K ξ‖) ≤ (2*π)^n *
      ∏ i, sqrt (∫ t in Ioc 0 T, ‖A i t‖^2)*sqrt (∫ t in Ioc 0 T, ‖B i t‖^2) := by
  have h := angular_word_weight j₀ ℓ sign hτ hX hρ hmin hδ hgap
  exact correlated_seam_closure hT A B hA hB M N hM hN _ h.1
    (fun y => (abs_of_pos (h.2 y).2.1).trans_le (h.2 y).2.2)

/-- Summing radial endpoint norm products over the shifted Fourier lattice
preserves the direct-sum bound for every net integer displacement. -/
theorem shifted_boundary_vectors {E : Type*} [NormedAddCommGroup E]
    (v w : lp (fun _ : ℤ => E) 2) (d : ℤ) :
    Summable (fun k : ℤ => ‖v k‖*‖w (k+d)‖) ∧
      ∑' k : ℤ, ‖v k‖*‖w (k+d)‖ ≤ ‖v‖*‖w‖ := by
  have hv := lp.hasSum_norm (p := 2) (by norm_num) v
  have hw := (Equiv.addRight d).hasSum_iff.mpr (lp.hasSum_norm (p := 2) (by norm_num) w)
  obtain ⟨C,_,hc,hs⟩ := Real.inner_le_Lp_mul_Lq_hasSum_of_nonneg Real.HolderConjugate.two_two
    (norm_nonneg v) (norm_nonneg w) (fun k => norm_nonneg (v k)) (fun k => norm_nonneg (w (k+d)))
    (by simpa only [ENNReal.toReal_ofNat] using hv) (by simpa only [ENNReal.toReal_ofNat] using hw)
  exact ⟨hs.summable,hs.tsum_eq.trans_le hc⟩

end UV.MovingChargedDepth
