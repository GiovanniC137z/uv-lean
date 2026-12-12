import UV.CTRootedVaryLoop

/-! Uniform graph estimates for independently varying incident
directions. Each external datum is fixed when integrating the
internal variables. -/

noncomputable section
open Matrix MeasureTheory Finset
open scoped Matrix.Norms.L2Operator ContDiff

namespace UV.SectorPlane

variable {Q P ι K : Type*} [MeasurableSpace Q] [NormedAddCommGroup P] [NormedSpace ℝ P]
  [Fintype ι] [DecidableEq ι] [DecidableEq K]
local notation "Mat" => Matrix ι ι ℂ

variable {E C S : Type*} [Fintype E] [DecidableEq E] [Fintype C] [MeasurableSpace S]
  {n : ℕ} {A : E → Fin n → ℝ}

omit [MeasurableSpace Q] in
theorem ct_vary_combine {v a : ℝ} (c : GradedGaugeCutoff v) (hv : 0<v) (ha : 0<a)
    (B : WilsonIncidenceBasis A) (line : E → RootedPhotonLine)
    (μ : Measure S) [IsFiniteMeasure μ]
    (F : C → Q → S × (B.Chord → OSFourSpace) → RootMomentum → ℂ)
    (hm : ∀ i y, Measurable (fun z : (S × (B.Chord → OSFourSpace)) × RootMomentum => F i y z.1 z.2))
    (M : C → ℝ) (hM : ∀ i y s, Integrable (F i y s) ∧ (∫ x, ‖F i y s x‖) ≤ M i) :
    let ν := (μ.prod (Measure.pi fun _ : B.Chord => volume)).prod
      (Measure.pi fun _ : C => (volume : Measure RootMomentum))
    ∃ T : ℝ, ∀ y b,
    let G := UV.wilsonJointFactors (fun s : S × (B.Chord → OSFourSpace) => rootedPhotonProduct B line c a b s.2)
      (fun i => F i y)
    Integrable G ν ∧ (∫ z, ‖G z‖ ∂ν) ≤ T := by
  intro ν
  obtain ⟨g,hg,hb⟩ := ct_photon_uniform c hv ha B line
  let ρ := μ.prod (Measure.pi fun _ : B.Chord => (volume : Measure OSFourSpace))
  let R := fun i => max 0 (M i)
  refine ⟨(∫ s, g s.2 ∂ρ) * ∏ i, R i,fun y b => ?_⟩
  have hp := rooted_photon_product B line c hv ha b
  have hj := UV.wilson_joint_factors_measure (fun _ : C => (volume : Measure RootMomentum))
    ρ (F := fun i => F i y) (hp.1.comp measurable_snd) (hp.2.comp_snd μ) (fun i => hm i y)
    (fun i s => (hM i y s).1) R (fun i s => (hM i y s).2.trans (le_max_right _ _))
  refine ⟨hj.1,hj.2.trans ?_⟩
  exact mul_le_mul_of_nonneg_right (integral_mono (hp.2.comp_snd μ).norm (hg.comp_snd μ)
    (fun s => hb b s.2)) (prod_nonneg fun i _ => le_max_left _ _)

private theorem ct_measurable_external {R : Type*} [MeasurableSpace R]
    {f : Q × R → RootMomentum → ℂ} (y : Q)
    (h : Measurable (fun z : (Q × R) × RootMomentum => f z.1 z.2)) :
    Measurable (fun z : R × RootMomentum => f (y,z.1) z.2) :=
  h.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)

theorem ct_vary_uniform [Nonempty ι] (H : RootedHopping ι)
    {m v a : ℝ} (hm : 0<m) (c : GradedGaugeCutoff v) (hv : 0<v) (ha : 0<a)
    (B : WilsonIncidenceBasis A) (line : E → RootedPhotonLine)
    (μ : Measure S) [IsFiniteMeasure μ]
    {r : C → Q × S × (B.Chord → OSFourSpace) → ℝ} (hr : ∀ i, Measurable (r i))
    (hI : ∀ i s, r i s ∈ Set.Icc (0:ℝ) 1)
    (U : C → CTRootedSource (Q × S × (B.Chord → OSFourSpace)) P K)
    (k : C → K) (X : C → ThinCurrentPlane) (us : C → List (Q → P))
    (hu : ∀ i, ∀ u ∈ us i, CTMoving u) :
    let ν := (μ.prod (Measure.pi fun _ : B.Chord => volume)).prod
      (Measure.pi fun _ : C => (volume : Measure RootMomentum))
    ∃ M : ℝ, ∀ (y : Q) b,
    let G := ctTransferGraph H m c a B line r U k X
      (fun i => (us i).map (fun u => u y)) y b
    Integrable G ν ∧ (∫ z, ‖G z‖ ∂ν) ≤ M := by
  intro ν
  let vs := fun i (y : Q) => (us i).map (fun u => u y)
  let F := fun i (y : Q) s x =>
    (U i).bareCoefficient H m (vs i y) (k i) (X i) (y,s) x (r i (y,s))
  have hF (i y) : Measurable (fun z : (S × (B.Chord → OSFourSpace)) × RootMomentum =>
      F i y z.1 z.2) := by
    have h := ct_loop_bounds hm (hr i) (fun s => by rw [abs_of_nonneg (hI i s).1]; exact (hI i s).2)
      ((U i).bare_words H hm (hr i) (hI i) (vs i y) (k i) (X i))
    exact ct_measurable_external (f := fun s x =>
      (U i).bareCoefficient H m (vs i y) (k i) (X i) s x (r i s)) y h.1
  have hh (i) := (U i).varying_bound H hm (k i) (X i) (hr i) (hI i) [] (us i) (hu i)
  unfold CTMovingBound at hh
  choose M hM using hh
  exact ct_vary_combine c hv ha B line μ F hF M (fun i y s => hM i y (y,s))

end UV.SectorPlane
