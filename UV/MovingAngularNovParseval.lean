import UV.MovingSeamTrace

/-! Tensorization of angular-frequency Parseval on slabs. Inputs to the
joint transform may depend on every cut time, including overlapping loops. -/
noncomputable section
open MeasureTheory Set Real
open scoped ComplexConjugate
namespace UV.MovingChargedDepth

/-- Unnormalized Fourier integral, with finite time measure μ. -/
def seamIntegral {X : Type*} [MeasurableSpace X] (μ : Measure X) (wave : X × X → ℂ)
    (f : X → ℂ) (ξ : X) : ℂ := ∫ x, f x * wave (ξ,x) ∂μ

/-- Parseval data for an actual integral kernel on a rectangular time box. -/
structure SeamTransform {X : Type*} [MeasurableSpace X] (μ ν : Measure X) where
  wave : X × X → ℂ
  measurable : Measurable wave
  unit_norm : ∀ z, ‖wave z‖ = 1
  scale : ℝ
  scale_pos : 0 < scale
  energy : ∀ (f : X → ℂ), Measurable f → ∀ M : ℝ, (∀ x, ‖f x‖ ≤ M) →
    Integrable (fun ξ => ‖seamIntegral μ wave f ξ‖^2) ν ∧
    (∫ ξ, ‖seamIntegral μ wave f ξ‖^2 ∂ν) = scale * ∫ x, ‖f x‖^2 ∂μ

def intervalSeam {a b : ℝ} (h : a < b) :
    SeamTransform (volume.restrict (Ioc a b)) volume where
  wave z := UV.openingFourierWave z.1 z.2
  measurable := by unfold UV.openingFourierWave; fun_prop
  unit_norm z := UV.opening_fourier_wave_norm _ _
  scale := 2 * π
  scale_pos := by positivity
  energy f hf M hM := by
    simpa only [seamIntegral, intervalAmplitude, intervalIntegral.integral_of_le h.le]
      using interval_parseval h f hf M hM

section
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ ν : Measure X} {σ τ : Measure Y}

private theorem SeamTransform.parameter_measurable {A : Type*} [MeasurableSpace A] [SFinite μ]
    (F : SeamTransform μ ν) {f : A × X → ℂ} (hf : Measurable f) {k : A → X} (hk : Measurable k) :
    Measurable (fun p => seamIntegral μ F.wave (fun t => f (p,t)) (k p)) :=
  (hf.mul (F.measurable.comp ((hk.comp measurable_fst).prodMk measurable_snd))).stronglyMeasurable.integral_prod_right'.measurable

private theorem SeamTransform.uniform_bound [IsFiniteMeasure μ] (F : SeamTransform μ ν)
    {f : X → ℂ} {M : ℝ} (h : ∀ x, ‖f x‖ ≤ M) (ξ : X) :
    ‖seamIntegral μ F.wave f ξ‖ ≤ M * μ.real univ := by
  apply norm_integral_le_of_norm_le_const
  exact ae_of_all _ fun t => by rw [norm_mul,F.unit_norm,mul_one]; exact h t

private theorem SeamTransform.sq_integrable {A : Type*} [MeasurableSpace A] (m : Measure A) [IsFiniteMeasure m]
    {f : A → ℂ} (hf : Measurable f) (M : ℝ) (h : ∀ x, ‖f x‖ ≤ M) :
    Integrable (fun x => ‖f x‖^2) m :=
  Integrable.of_bound (by fun_prop) (M^2) (ae_of_all _ fun x => by
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (h x) 2)

/-- Two independently integrated coordinate blocks, with a fully joint
input. Iteration applies to any finite number of cut coordinates. -/
def SeamTransform.prod [IsFiniteMeasure μ] [IsFiniteMeasure σ] [SFinite ν] [SFinite τ]
    (F : SeamTransform μ ν) (G : SeamTransform σ τ) :
    SeamTransform (μ.prod σ) (ν.prod τ) where
  wave z := F.wave (z.1.1,z.2.1) * G.wave (z.1.2,z.2.2)
  measurable := (F.measurable.comp ((measurable_fst.comp measurable_fst).prodMk
    (measurable_fst.comp measurable_snd))).mul (G.measurable.comp
    ((measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd)))
  unit_norm z := by rw [norm_mul,F.unit_norm,G.unit_norm,mul_one]
  scale := F.scale * G.scale
  scale_pos := mul_pos F.scale_pos G.scale_pos
  energy f hf M hM := by
    let B (p : X × Y) := seamIntegral σ G.wave (fun y => f (p.1,y)) p.2
    have hB : Measurable B := G.parameter_measurable
      (hf.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)) measurable_snd
    have hBn (p : X × Y) : ‖B p‖ ≤ M * σ.real univ := G.uniform_bound (fun _ => hM _) _
    let D (p : X × Y) := seamIntegral μ F.wave (fun x => B (x,p.2)) p.1
    have hD : Measurable D := F.parameter_measurable
      (hB.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst))) measurable_fst
    have partialG (x : X) := G.energy (fun y => f (x,y)) (hf.comp measurable_prodMk_left) M (fun _ => hM _)
    have partialF (y : Y) := F.energy (fun x => B (x,y)) (hB.comp measurable_prodMk_right)
      (M * σ.real univ) (fun _ => hBn _)
    have hf2 := SeamTransform.sq_integrable (μ.prod σ) hf M hM
    have hB2 : Integrable (fun p => ‖B p‖^2) (μ.prod τ) := by
      apply (integrable_prod_iff (by fun_prop)).mpr
      refine ⟨ae_of_all _ (fun x => (partialG x).1), ?_⟩
      simp only [Real.norm_of_nonneg (sq_nonneg _)]
      change Integrable (fun x => ∫ y, ‖seamIntegral σ G.wave (fun s => f (x,s)) y‖^2 ∂τ) μ
      simp_rw [fun x => (partialG x).2]
      exact hf2.integral_prod_left.const_mul _
    have hD2 : Integrable (fun p => ‖D p‖^2) (ν.prod τ) := by
      apply (integrable_prod_iff' (by fun_prop)).mpr
      refine ⟨ae_of_all _ (fun y => (partialF y).1), ?_⟩
      simp only [Real.norm_of_nonneg (sq_nonneg _)]
      change Integrable (fun y => ∫ x, ‖seamIntegral μ F.wave (fun s => B (s,y)) x‖^2 ∂ν) τ
      simp_rw [fun y => (partialF y).2]
      exact hB2.integral_prod_right.const_mul _
    have heq (p : X × Y) : seamIntegral (μ.prod σ)
        (fun z : (X × Y) × (X × Y) => F.wave (z.1.1,z.2.1)*G.wave (z.1.2,z.2.2)) f p = D p := by
      let h := fun q : X × Y => f q * (F.wave (p.1,q.1) * G.wave (p.2,q.2))
      have hh : Integrable h (μ.prod σ) := Integrable.of_bound
        (hf.mul ((F.measurable.comp (measurable_const.prodMk measurable_fst)).mul
          (G.measurable.comp (measurable_const.prodMk measurable_snd)))).aestronglyMeasurable
        M (ae_of_all _ fun q => by simp [h,F.unit_norm,G.unit_norm,hM q])
      change (∫ q, h q ∂μ.prod σ) = _
      rw [integral_prod _ hh]
      apply integral_congr_ae
      refine ae_of_all _ fun x => ?_
      change (∫ y, f (x,y) * (F.wave (p.1,x)*G.wave (p.2,y)) ∂σ) = (∫ y, f (x,y)*G.wave (p.2,y) ∂σ)*F.wave (p.1,x)
      rw [← integral_mul_const]
      apply integral_congr_ae
      exact ae_of_all _ fun _ => by ring
    simp_rw [heq]
    refine ⟨hD2, ?_⟩
    rw [integral_prod_symm _ hD2]
    change (∫ y, (∫ x, ‖seamIntegral μ F.wave (fun s => B (s,y)) x‖^2 ∂ν) ∂τ) = _
    simp_rw [fun y => (partialF y).2]
    rw [integral_const_mul, ← integral_prod_symm _ hB2, integral_prod _ hB2]
    change F.scale * (∫ x, (∫ y, ‖seamIntegral σ G.wave (fun s => f (x,s)) y‖^2 ∂τ) ∂μ) = _
    simp_rw [fun x => (partialG x).2]
    rw [integral_const_mul, ← integral_prod _ hf2, mul_assoc]
/-- Simultaneous measurable change of coordinates on time and frequency. -/
def SeamTransform.pullback (F : SeamTransform μ ν) {σ τ : Measure Y} (e : Y ≃ᵐ X)
    (hμ : MeasurePreserving e σ μ) (hν : MeasurePreserving e τ ν) : SeamTransform σ τ where
  wave z := F.wave (e z.1, e z.2)
  measurable := F.measurable.comp ((e.measurable.comp measurable_fst).prodMk (e.measurable.comp measurable_snd))
  unit_norm _ := F.unit_norm _
  scale := F.scale
  scale_pos := F.scale_pos
  energy f hf M hM := by
    have H := F.energy (f ∘ e.symm) (hf.comp e.symm.measurable) M (fun _ => hM _)
    have heq (ξ : Y) : seamIntegral σ (fun z : Y × Y => F.wave (e z.1,e z.2)) f ξ =
        seamIntegral μ F.wave (f ∘ e.symm) (e ξ) := by
      simp only [seamIntegral,Function.comp_apply]
      rw [← hμ.integral_comp' (fun t => f (e.symm t)*F.wave (e ξ,t))]
      simp
    simp_rw [heq]
    refine ⟨(hν.integrable_comp_emb e.measurableEmbedding).mpr H.1, ?_⟩
    rw [hν.integral_comp' (fun η => ‖seamIntegral μ F.wave (f ∘ e.symm) η‖^2), H.2]
    simp only [Function.comp_apply]
    rw [← hμ.integral_comp' (fun t => ‖f (e.symm t)‖^2)]
    simp

end

def seamCubeMeasure (n : ℕ) (μ : Measure ℝ) : Measure (Fin n → ℝ) :=
  Measure.pi (fun _ => μ)

/-- On an L-dimensional box the kernel is the product of the L genuine
angular-frequency waves. Each open loop contributes one factor 2π. -/
theorem seam_cube_transform {a b : ℝ} (hab : a < b) (n : ℕ) :
    ∃ F : SeamTransform (seamCubeMeasure n (volume.restrict (Ioc a b))) (seamCubeMeasure n volume),
      (∀ z, F.wave z = ∏ i, UV.openingFourierWave (z.1 i) (z.2 i)) ∧ F.scale=(2*π)^n := by
  let μ := volume.restrict (Ioc a b)
  haveI : IsFiniteMeasure μ := ⟨by simp [μ]⟩
  induction n with
  | zero =>
    let x : Fin 0 → ℝ := Fin.elim0
    let F : SeamTransform (seamCubeMeasure 0 μ) (seamCubeMeasure 0 volume) := {
      wave := fun _ => 1
      measurable := measurable_const
      unit_norm := fun _ => norm_one
      scale := 1
      scale_pos := zero_lt_one
      energy := by
        intro f hf M hM
        simp [seamCubeMeasure,seamIntegral,Measure.pi_of_empty _ x] }
    exact ⟨F,fun _ => by simp [F],by simp [F]⟩
  | succ n ih =>
    obtain ⟨F,hw,hc⟩ := ih
    letI : IsFiniteMeasure (seamCubeMeasure n μ) := inferInstanceAs (IsFiniteMeasure (Measure.pi (fun _ : Fin n => μ)))
    letI : SigmaFinite (seamCubeMeasure n volume) := inferInstanceAs (SigmaFinite (Measure.pi (fun _ : Fin n => (volume : Measure ℝ))))
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0
    let G := ((intervalSeam hab).prod F).pullback e
      (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => μ) 0)
      (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => (volume : Measure ℝ)) 0)
    refine ⟨G, ?_, ?_⟩
    · intro z
      change UV.openingFourierWave (z.1 0) (z.2 0)*F.wave _=_
      rw [hw,Fin.prod_univ_succ]
      rfl
    · change (2*π)*F.scale = _
      rw [hc,pow_succ,mul_comm]
end UV.MovingChargedDepth
