import UV.CTRootedSewing

/-! Uniformity in the external data. All incoming transfers and
charged shifts may vary even when the external factors vanish.
No inverse of a soft factor occurs in the proof. -/

noncomputable section
open Matrix MeasureTheory Finset
open scoped Matrix.Norms.L2Operator ContDiff

namespace UV.SectorPlane

variable {Q P ι K : Type*} [MeasurableSpace Q] [NormedAddCommGroup P] [NormedSpace ℝ P]
  [Fintype ι] [DecidableEq ι] [DecidableEq K]
local notation "Mat" => Matrix ι ι ℂ

variable {E C S : Type*} [Fintype E] [DecidableEq E] [Fintype C] [MeasurableSpace S]
  {n : ℕ} {A : E → Fin n → ℝ}

theorem ct_photon_uniform {v a : ℝ} (c : GradedGaugeCutoff v) (hv : 0<v) (ha : 0<a)
    (B : WilsonIncidenceBasis A) (line : E → RootedPhotonLine) :
    ∃ g, Integrable g (Measure.pi fun _ : B.Chord => (volume : Measure OSFourSpace)) ∧
      ∀ b q, ‖rootedPhotonProduct B line c a b q‖ ≤ g q := by
  classical
  let K := ((1+2*v)+(1+v⁻¹))^2
  let kind := fun e => (line e).kind
  have hc := fun e => (kind e).root_line_bounds ha
  refine ⟨_,((Integrable.fintype_prod (fun i : B.Chord => (hc i).2.1)).const_mul
    ((4:ℝ)^B.tree.card)).const_mul (K^Fintype.card E),fun b q => ?_⟩
  have h : ‖rootedPhotonProduct B line c a b q‖ ≤
      K^Fintype.card E * ∏ e, (kind e).rootEnvelope a (B.flow b q e) := by
    have h' := prod_le_prod (s := univ) (fun e _ => abs_nonneg ((line e).value c a (B.flow b q e)))
      (fun e _ => (line e).bound c hv (B.flow b q e))
    simpa only [rootedPhotonProduct,Complex.norm_real,Real.norm_eq_abs,Finset.abs_prod,prod_mul_distrib,
      prod_const,card_univ,K,kind,Function.comp_apply] using h'
  apply h.trans
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg (sq_nonneg _) _)
  rw [←Fintype.prod_subtype_mul_prod_subtype (fun e => e ∈ B.tree)]
  rw [show Subtype.fintype (fun e => e ∈ B.tree) = Finset.Subtype.fintype B.tree from Subsingleton.elim _ _]
  simp only [B.tree_flow,B.chord_flow]
  apply mul_le_mul_of_nonneg_right _ (prod_nonneg fun (j : B.Chord) _ => ((hc j.val).2.2 (q j)).1)
  simpa only [prod_const,card_univ,Fintype.card_coe] using
    prod_le_prod (s := univ) (fun (e : B.tree) _ => ((hc e.val).2.2 (B.onTree b q e)).1)
      (fun e _ => ((hc e.val).2.2 (B.onTree b q e)).2)

def ctTransferGraph (H : RootedHopping ι) (m : ℝ) {v : ℝ} (c : GradedGaugeCutoff v) (a : ℝ)
    (B : WilsonIncidenceBasis A) (line : E → RootedPhotonLine)
    (r : C → Q × S × (B.Chord → OSFourSpace) → ℝ)
    (U : C → CTRootedSource (Q × S × (B.Chord → OSFourSpace)) P K)
    (k : C → K) (X : C → ThinCurrentPlane) (us : C → List P) (y : Q) (b : Fin n → OSFourSpace) :=
  UV.wilsonJointFactors (fun s : S × (B.Chord → OSFourSpace) => rootedPhotonProduct B line c a b s.2)
    (fun i s x => (U i).bareCoefficient H m (us i) (k i) (X i) (y,s) x (r i (y,s)))

private theorem ct_uniform_combine {v a : ℝ} (c : GradedGaugeCutoff v) (hv : 0<v) (ha : 0<a)
    (B : WilsonIncidenceBasis A) (line : E → RootedPhotonLine)
    (μ : Measure S) [IsFiniteMeasure μ]
    (F : C → Q × S × (B.Chord → OSFourSpace) → RootMomentum → ℂ)
    (hm : ∀ i, Measurable (fun z : (Q × S × (B.Chord → OSFourSpace)) × RootMomentum => F i z.1 z.2))
    (M : C → ℝ) (hM : ∀ i s, Integrable (F i s) ∧ (∫ x, ‖F i s x‖) ≤ M i) :
    let ν := (μ.prod (Measure.pi fun _ : B.Chord => volume)).prod
      (Measure.pi fun _ : C => (volume : Measure RootMomentum))
    ∃ T : ℝ, ∀ y b,
    let G := UV.wilsonJointFactors (fun s : S × (B.Chord → OSFourSpace) => rootedPhotonProduct B line c a b s.2)
      (fun i s => F i (y,s))
    Integrable G ν ∧ (∫ z, ‖G z‖ ∂ν) ≤ T := by
  intro ν
  obtain ⟨g,hg,hb⟩ := ct_photon_uniform c hv ha B line
  let ρ := μ.prod (Measure.pi fun _ : B.Chord => (volume : Measure OSFourSpace))
  let R := fun i => max 0 (M i)
  refine ⟨(∫ s, g s.2 ∂ρ) * ∏ i, R i,fun y b => ?_⟩
  have hp := rooted_photon_product B line c hv ha b
  have hF (i) : Measurable (fun z : (S × (B.Chord → OSFourSpace)) × RootMomentum => F i (y,z.1) z.2) :=
    (hm i).comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
  have hj := UV.wilson_joint_factors_measure (fun _ : C => (volume : Measure RootMomentum))
    ρ (F := fun i s => F i (y,s)) (hp.1.comp measurable_snd) (hp.2.comp_snd μ) hF
    (fun i s => (hM i (y,s)).1) R (fun i s => (hM i (y,s)).2.trans (le_max_right _ _))
  refine ⟨hj.1,hj.2.trans ?_⟩
  exact mul_le_mul_of_nonneg_right (integral_mono (hp.2.comp_snd μ).norm (hg.comp_snd μ)
    (fun s => hb b s.2)) (prod_nonneg fun i _ => le_max_left _ _)

theorem ct_transfer_uniform [Nonempty ι] (H : RootedHopping ι)
    {m v a : ℝ} (hm : 0<m) (c : GradedGaugeCutoff v) (hv : 0<v) (ha : 0<a)
    (B : WilsonIncidenceBasis A) (line : E → RootedPhotonLine)
    (μ : Measure S) [IsFiniteMeasure μ]
    {r : C → Q × S × (B.Chord → OSFourSpace) → ℝ} (hr : ∀ i, Measurable (r i))
    (hI : ∀ i s, r i s ∈ Set.Icc (0:ℝ) 1)
    (U : C → CTRootedSource (Q × S × (B.Chord → OSFourSpace)) P K)
    (k : C → K) (X : C → ThinCurrentPlane) (us : C → List P) :
    let ν := (μ.prod (Measure.pi fun _ : B.Chord => volume)).prod
      (Measure.pi fun _ : C => (volume : Measure RootMomentum))
    ∃ M : ℝ, ∀ y b, let G := ctTransferGraph H m c a B line r U k X us y b
    Integrable G ν ∧ (∫ z, ‖G z‖ ∂ν) ≤ M := by
  intro ν
  have h (i) := ct_loop_bounds hm (hr i) (fun s => by rw [abs_of_nonneg (hI i s).1]; exact (hI i s).2)
    ((U i).bare_words H hm (hr i) (hI i) (us i) (k i) (X i))
  choose M hM using fun i => (h i).2
  exact ct_uniform_combine c hv ha B line μ
    (fun i s x => (U i).bareCoefficient H m (us i) (k i) (X i) s x (r i s)) (fun i => (h i).1) M hM

/-- In normalized source coordinates the extracted kernel is uniformly
bounded in L¹ as *all* incoming transverse momenta vary. -/
theorem ct_transfer_soft_uniform [Nonempty ι] (H : RootedHopping ι)
    {m v a : ℝ} (hm : 0<m) (c : GradedGaugeCutoff v) (hv : 0<v) (ha : 0<a)
    (B : WilsonIncidenceBasis A) (line : E → RootedPhotonLine)
    (μ : Measure S) [IsFiniteMeasure μ]
    {r : C → Q × S × (B.Chord → OSFourSpace) → ℝ} (hr : ∀ i, Measurable (r i))
    (hI : ∀ i s, r i s ∈ Set.Icc (0:ℝ) 1)
    (U : C → CTRootedSource (Q × S × (B.Chord → OSFourSpace)) P K)
    (k : C → K) (X : C → ThinCurrentPlane) (us : C → List ((Q → Option OSFourSpace) × P)) :
    let ν := (μ.prod (Measure.pi fun _ : B.Chord => volume)).prod
      (Measure.pi fun _ : C => (volume : Measure RootMomentum))
    ∃ M : ℝ, ∀ y b,
    let G := ctTransferGraph H m c a B line r U k X
      (fun i => (us i).map fun u => ctSoft (u.1 y) • u.2) y b
    let F := ctTransferGraph H m c a B line r U k X (fun i => (us i).map Prod.snd) y b
    Integrable F ν ∧ (∫ z, ‖F z‖ ∂ν) ≤ M ∧
      ∀ z, G z = (∏ i, ((((us i).map fun u => ctSoft (u.1 y)).prod : ℝ) : ℂ)) * F z := by
  intro ν
  obtain ⟨M,h⟩ := ct_transfer_uniform H hm c hv ha B line μ hr hI U k X (fun i => (us i).map Prod.snd)
  refine ⟨M,fun y b => ⟨(h y b).1,(h y b).2,fun z => ?_⟩⟩
  have he (i) (s) (x) :
      (U i).bareCoefficient H m ((us i).map fun u => ctSoft (u.1 y) • u.2)
        (k i) (X i) s x (r i s) =
        ((us i).map fun u => ctSoft (u.1 y)).prod •
          (U i).bareCoefficient H m ((us i).map Prod.snd) (k i) (X i) s x (r i s) := by
    simpa only [List.map_map,Function.comp_def] using (U i).bare_soft H hm
      ((us i).map fun u => (u.1 y,u.2)) (k i) (X i) s x (hI i s)
  simp only [ctTransferGraph,UV.wilsonJointFactors,he,Complex.real_smul,prod_mul_distrib]
  ring

end UV.SectorPlane
