import UV.CTObservedUniform
import UV.CTPreparedTorus
import UV.CTPhotonEdge

/-! Sewing at fixed or distributed external momenta. The same transfer
variable can affect all charged components and all internal photon
lines. The finite auxiliary measure accommodates every ray and hopping
interpolation. The open chains retain the phases of both endpoints. -/
noncomputable section
open MeasureTheory Real Set
namespace UV.SectorPlane

variable {Q Z S P K ι C O : Type*} [MeasurableSpace Q] [MeasurableSpace Z] [MeasurableSpace S]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [DecidableEq K]
  [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype C] [Fintype O]

theorem ct_mixed_weight {f : Q × S × Z → ℂ} (h : CTBound f) (μ : Measure S) [IsFiniteMeasure μ]
    (ρ : Measure Z) [SFinite ρ] :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (y : Q) (w : Z → ℂ), Measurable w → Integrable w ρ →
      let u := fun s : S × Z => w s.2 * f (y,s)
      Measurable u ∧ Integrable u (μ.prod ρ) ∧
        (∫ s, ‖u s‖ ∂μ.prod ρ) ≤ (∫ z, ‖w z‖ ∂ρ)*B := by
  obtain ⟨hf,A,bd⟩ := h
  let D := max 0 A
  have hn : 0≤D := le_max_left _ _
  refine ⟨μ.real Set.univ*D, by positivity, fun y w hm hi => ?_⟩
  intro u
  have m : Measurable u := (hm.comp measurable_snd).mul (hf.comp (measurable_const.prodMk measurable_id))
  have b (s : S × Z) : ‖u s‖ ≤ ‖w s.2‖*D := by
    unfold u
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left ((bd _).trans (le_max_right _ _)) (norm_nonneg _)
  have i := (hi.norm.comp_snd μ).mul_const D
  have iu := i.mono' m.aestronglyMeasurable (ae_of_all _ b)
  refine ⟨m,iu,(integral_mono iu.norm i b).trans_eq ?_⟩
  rw [integral_mul_const,integral_prod _ (hi.norm.comp_snd μ)]
  simp only [integral_const,smul_eq_mul]
  ring

theorem ct_external_product (M : GradedMatterModel ι)
    (B : O → CTRootedSource Q P K) (e : O → CTExternal ι Q P K) :
    CTBound (fun s => ∏ i, ((B i).action M.rooted).openRow (e i) s) := by
  have h (i) := ((B i).action M.rooted).open_row_bound (e i)
  choose L hL using fun i => (h i).2
  refine ⟨Finset.measurable_prod _ (fun i _ => (h i).1),∏ i, L i,fun s => ?_⟩
  rw [norm_prod]
  exact Finset.prod_le_prod (fun i _ => norm_nonneg _) fun i _ => hL i s

theorem ct_contracted {f : Q × S × Z → ℂ} (bound : CTBound f)
    (F : C → Q × S × Z → RootMomentum → ℂ)
    (meas : ∀ i, Measurable (fun z : (Q × S × Z) × RootMomentum => F i z.1 z.2))
    (hL' : ∀ i, ∃ L : ℝ, ∀ s, Integrable (F i s) ∧ (∫ x, ‖F i s x‖) ≤ L)
    (μ : Measure S) [IsFiniteMeasure μ] (ρ : Measure Z) [SFinite ρ] :
    let ν := (μ.prod ρ).prod (Measure.pi fun _ : C => (volume : Measure RootMomentum))
    ∃ D : ℝ, 0≤D ∧ ∀ (y : Q) (w : Z → ℂ), Measurable w → Integrable w ρ →
      let G := UV.wilsonJointFactors (fun s : S × Z => w s.2 * f (y,s)) (fun i s => F i (y,s))
      Integrable G ν ∧ (∫ z, ‖G z‖ ∂ν) ≤ (∫ z, ‖w z‖ ∂ρ)*D := by
  intro ν
  obtain ⟨A,hA,openbd⟩ := ct_mixed_weight bound μ ρ
  choose L hL using hL'
  let R := fun i => max 0 (L i)
  have hR : 0 ≤ ∏ i, R i := Finset.prod_nonneg fun _ _ => le_max_left _ _
  refine ⟨A * ∏ i,R i,mul_nonneg hA hR,fun y w hm hi => ?_⟩
  intro G
  obtain ⟨m,b,bd⟩ := openbd y w hm hi
  have mf (i) : Measurable (fun z : (S × Z) × RootMomentum => F i (y,z.1) z.2) :=
    (meas i).comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
  have j := UV.wilson_joint_factors_measure (fun _ : C => (volume : Measure RootMomentum))
    (μ.prod ρ) (F:=fun i s => F i (y,s)) m b mf (fun i s => (hL i (y,s)).1) R
    (fun i s => (hL i (y,s)).2.trans (le_max_right _ _))
  rw [←mul_assoc]
  exact ⟨j.1,j.2.trans (mul_le_mul_of_nonneg_right bd hR)⟩

variable (M : GradedMatterModel ι)
    (U : C → CTRootedSource (Q × S × Z) P K)
    (k : C → K) (X : C → ThinCurrentPlane)
    (marks : C → List (CTJointObservation (Q × S × Z) P))
    (B : O → CTRootedSource (Q × S × Z) P K) (e : O → CTExternal ι (Q × S × Z) P K)
    (r : C → Q × S × Z → ℝ)

def ctChargedGraph (y : Q) (w : Z → ℂ) :=
  UV.wilsonJointFactors (fun s : S × Z => w s.2 *
    ∏ j, ((B j).action M.rooted).openRow (e j) (y,s))
    (fun i s x => (U i).bareCoefficient M.rooted M.mass
      ((marks i).map fun u => u.value (X i) (y,s)) (k i) (X i) (y,s) x (r i (y,s)))

set_option maxHeartbeats 1100000 in
theorem ct_charged_weight (hr : ∀ i, Measurable (r i))
    (hI : ∀ i s, r i s ∈ Icc (0:ℝ) 1)
    (μ : Measure S) [IsFiniteMeasure μ] (ρ : Measure Z) [SFinite ρ] :
    let ν := (μ.prod ρ).prod (Measure.pi fun _ : C => (volume : Measure RootMomentum))
    ∃ D : ℝ, 0≤D ∧ ∀ (y : Q) (w : Z → ℂ), Measurable w → Integrable w ρ →
      let F := ctChargedGraph M U k X marks B e r y w
      Integrable F ν ∧ (∫ z, ‖F z‖ ∂ν) ≤ (∫ z, ‖w z‖ ∂ρ)*D := by
  intro ν
  let F := fun i s x => (U i).bareCoefficient M.rooted M.mass
    ((marks i).map fun u => u.value (X i) s) (k i) (X i) s x (r i s)
  have h (i) := (U i).joint_observed M.rooted M.mass_pos (k i) (X i) (hr i) (hI i)
    ((marks i).map (CTJointObservation.value (X i))) (by
      intro u hu
      obtain ⟨p,_,rfl⟩ := List.mem_map.mp hu
      exact p.bounded _)
  simp only [List.map_map,Function.comp_def] at h
  have hc := ct_contracted (ct_external_product M B e) F
    (fun i => (h i).1) (fun i => (h i).2) μ ρ
  unfold ctChargedGraph
  exact hc

end UV.SectorPlane
