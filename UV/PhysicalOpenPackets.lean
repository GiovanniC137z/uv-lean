import UV.PhysicalOpenIdentity
import UV.ContinueOrderedTorusProduct

/-! Joint packet integrations with unbounded measurable external momenta.
No photon or charged internal frequency is integrated in advance. -/
noncomputable section
open MeasureTheory Finset
open scoped Matrix
namespace UV.SectorPlane.OrderedTwoBandPath

variable {Z : Type*} [MeasurableSpace Z]

theorem packet_from_uniform {Q I : Type*} [MeasurableSpace Q] {D : I → Type*} [∀ N, Fintype (D N)]
    (μ : Measure Z) [SFinite μ] (ν : Measure Q) [SFinite ν] (w : Z → ℂ) (hw : Integrable w μ)
    (F : (N : I) → D N → Z → Q → ℂ)
    (hF : ∀ N f, Measurable (fun y : Z × Q => F N f y.1 y.2))
    {K : I → ℝ} (hK : Summable K) (hi : ∀ z N f, Integrable (F N f z) ν)
    (hb : ∀ z N, (∑ f, ∫ q, ‖F N f z q‖ ∂ν) ≤ K N) :
    let G := fun N f (y : Z × Q) => w y.1 * F N f y.1 y.2
    (∀ N f, Integrable (G N f) (μ.prod ν)) ∧
      Summable (fun N => ∑ f, ∫ y, ‖G N f y‖ ∂μ.prod ν) := by
  intro G
  have hsec (N f z) : Integrable (fun q => G N f (z,q)) ν := (hi z N f).const_mul (w z)
  have he N f z : (∫ q, ‖G N f (z,q)‖ ∂ν) = ‖w z‖ * ∫ q, ‖F N f z q‖ ∂ν := by
    simp only [G,norm_mul,integral_const_mul]
  have hI N f : Integrable (G N f) (μ.prod ν) := by
    apply ordered_torus_external_packet μ ν _ hw.norm (G N f)
      (hw.aestronglyMeasurable.comp_fst.mul (hF N f).aestronglyMeasurable)
      (ae_of_all _ (hsec N f)) (C := K N)
    refine ae_of_all _ fun z => ?_
    rw [he,norm_norm,mul_comm]
    exact mul_le_mul_of_nonneg_right ((single_le_sum
      (f := fun j => ∫ q, ‖F N j z q‖ ∂ν) (fun _ _ => integral_nonneg fun _ => norm_nonneg _) (mem_univ f)).trans
      (hb z N)) (norm_nonneg _)
  refine ⟨hI,?_⟩
  apply (hK.mul_left (∫ z, ‖w z‖ ∂μ)).of_nonneg_of_le
    (fun _ => sum_nonneg fun _ _ => integral_nonneg fun _ => norm_nonneg _)
  intro N
  simp_rw [fun f => integral_prod _ (hI N f).norm]
  have hi' f := (hI N f).integral_norm_prod_left
  rw [←integral_finset_sum _ (fun f _ => hi' f),←integral_mul_const]
  apply integral_mono (integrable_finset_sum _ (fun f _ => hi' f)) (hw.norm.mul_const _)
  intro z
  simp_rw [he]
  rw [←mul_sum]
  exact mul_le_mul_of_nonneg_left (hb z N) (norm_nonneg _)

variable {V U J : Type*} [Fintype V] [DecidableEq V] [Fintype U] [Fintype J]
    {n : ℕ} {d N : V → ℕ}

theorem packet_tree_measurable (src dst : Fin n → Option (Fin n)) (u v : J → Option (Fin n))
    (b : Z → Fin n → OrderedTorusTransfer) (hb : Measurable b) (i : Fin n) :
    Measurable (fun y : Z × (J → OrderedTorusTransfer) => orderedTorusTreeFlow src dst u v (b y.1) y.2 i) := by
  classical
  let M := orderedIntegerIncidence src dst
  let D := orderedIntegerIncidence u v
  let K := fun w : (Fin n → OrderedHopWinding) × (J → OrderedHopWinding) => fun j : Fin 3 =>
    (M⁻¹ *ᵥ ((fun k => w.1 k j)-D *ᵥ (fun k => w.2 k j))) i
  apply Measurable.prodMk
  · exact (measurable_of_countable K).comp
      ((measurable_pi_lambda _ fun j => measurable_fst.comp ((measurable_pi_apply j).comp
        (hb.comp measurable_fst))).prodMk (measurable_pi_lambda _ fun j =>
        measurable_fst.comp ((measurable_pi_apply j).comp measurable_snd)))
  · simp only [Matrix.mulVec,dotProduct,Pi.sub_apply]
    fun_prop

omit [DecidableEq V] [Fintype U] in
theorem pathGraph_packet_measurable (c : V → Bool) (src dst : Fin n → Option (Fin n))
    (u v : J → Option (Fin n)) (b : Z → Fin n → OrderedTorusTransfer) (hb : Measurable b)
    (owner : ((w : V) × Fin (d w)) ≃ ((Fin n ⊕ J) × Bool) ⊕ U)
    (kind : Fin n ⊕ J → OrderedPhotonKind) (ij : Fin n ⊕ J → Fin 3 × Fin 3)
    (ext : Z → U → ElectricMark) (he : ∀ i, ElectricMark.borel (ext · i))
    (s t : V → Bool) (p : Z → V → ℝ × Spatial) (hp : Measurable p)
    (δ : Fin 3 → ℝ) (a : ℝ) {m σ : ℝ} (hm : 0<m) (g : ℝ) (hσ : 0<σ) (f : PathPositions c d N) :
    Measurable (fun y : Z × (J → OrderedTorusTransfer) × ((w : V) → hoppingFourierSpace (c w)) =>
      pathGraph c src dst u v (b y.1) owner kind ij (ext y.1) s t (p y.1) δ a m g σ f y.2) := by
  let P := Z × (J → OrderedTorusTransfer)
  let route := fun y : P => hoppingTorusRoute (orderedTorusTreeFlow src dst u v (b y.1)) y.2
  have hr e : Measurable (route · e) := by
    cases e with
    | inl i => exact packet_tree_measurable src dst u v b hb i
    | inr j => exact (measurable_pi_apply j).comp measurable_snd
  let marks := fun w i (y : P) => ownersAt owner kind ij (ext y.1) (fun e => boxTransfer δ (route y e)) w i
  have hmk w i : ElectricMark.borel (marks w i) := by
    unfold marks ownersAt
    cases owner ⟨w,i⟩ with
    | inl e =>
      have hk : Measurable (fun y => boxTransfer δ (route y e.1)) :=
        (measurable_snd.comp (hr _)).prodMk
          ((measurable_of_countable (orderedTorusMomentum δ)).comp (measurable_fst.comp (hr _)))
      exact photonMark_borel _ _ hk _
    | inr j => exact ElectricMark.borel_comp (he j) measurable_fst
  let W := fun y => hoppingTorusPhotonWord kind ij δ a (route y)
  have hW : Measurable W := Complex.continuous_ofReal.measurable.comp (measurable_prod _ fun e _ =>
    ((kind e).measurable_torusProjected _ _ _ _).comp (hr e))
  let F := fun w (y : P) => pathSymbol (c w) (N w) (f w) (marks w · y) (s w) (t w) m g σ (p y.1 w) δ
  have hF w : Measurable (fun y : P × hoppingFourierSpace (c w) => F w y.1 y.2) :=
    pathSymbol_measurable (f w) (marks w) (hmk w) (s w) (t w) hm g hσ _
      ((measurable_pi_apply w).comp (hp.comp measurable_fst)) δ
  have hπ : Measurable (fun y : Z × (J → OrderedTorusTransfer) × ((w : V) → hoppingFourierSpace (c w)) => ((y.1,y.2.1),y.2.2)) :=

    ((measurable_fst.prodMk (measurable_fst.comp measurable_snd)).prodMk
      (measurable_snd.comp measurable_snd))
  have hq := (wilson_factors_measurable hW hF).comp hπ
  simp only [Function.comp_def,wilsonJointFactors] at hq
  exact hq

/-- A single integrable joint packet weight covers correlated external
endpoints and photon probes. Integrate external and internal variables
jointly and sum the absolute costs of all positions and hop numbers. -/
theorem mixed_torus_packets (c : V → Bool) (src dst : Fin n → Option (Fin n))
    (u v : J → Option (Fin n)) (b : Z → Fin n → OrderedTorusTransfer) (hb : Measurable b)
    (owner : ((w : V) × Fin (d w)) ≃ ((Fin n ⊕ J) × Bool) ⊕ U)
    (kind : Fin n ⊕ J → OrderedPhotonKind) (ij : Fin n ⊕ J → Fin 3 × Fin 3)
    (ext : Z → U → ElectricMark) (he : ∀ i, ElectricMark.borel (ext · i))
    (s t : V → Bool) (p : Z → V → ℝ × Spatial) (hp : Measurable p)
    {δ : Fin 3 → ℝ} {h a m g σ : ℝ} (hh : 0<h) (hδ : ∀ i, h ≤ δ i)
    (ha : 0<a) (hg : 2*|g|<m) (hσ : 0<σ)
    (ρ : Measure Z) [SFinite ρ] (w : Z → ℂ) (hw : Integrable w ρ) :
    let μ := Measure.pi (fun _ : J => orderedTorusTransferMeasure)
    let ν := Measure.pi (fun i => hoppingFourierMeasure (c i))
    let G := fun (N : V → ℕ) (f : PathPositions c d N)
      (y : Z × (J → OrderedTorusTransfer) × ((i : V) → hoppingFourierSpace (c i))) =>
      w y.1 * pathGraph c src dst u v (b y.1) owner kind ij (ext y.1) s t (p y.1) δ a m g σ f y.2
    (∀ N f, Integrable (G N f) (ρ.prod (μ.prod ν))) ∧ Summable
      (fun N : V → ℕ => ∑ f : PathPositions c d N, ∫ y, ‖G N f y‖ ∂ρ.prod (μ.prod ν)) := by
  intro μ ν G
  obtain ⟨K,hK,h⟩ := mixed_torus_hopping c src dst u v owner kind ij hh hδ ha hg hσ
  have hm : 0<m := by linarith [abs_nonneg g]
  let F := fun (N : V → ℕ) (f : PathPositions c d N) (z : Z) =>
    pathGraph c src dst u v (b z) owner kind ij (ext z) s t (p z) δ a m g σ f
  exact packet_from_uniform ρ (μ.prod ν) w hw F
    (fun _ f => pathGraph_packet_measurable c src dst u v b hb owner kind ij ext he s t p hp δ a hm g hσ f)
    hK (fun z => (h (b z) (ext z) s t (p z)).1) (fun z => (h (b z) (ext z) s t (p z)).2.1)

end UV.SectorPlane.OrderedTwoBandPath
