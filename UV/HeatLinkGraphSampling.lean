import UV.HeatLinkRoutedWords
import UV.HeatLinkPhotonSampling

/-! Absolute sums of the heat-link graph factors at fixed positive widths.
Each closed word carries an independent lattice circulation. All its
contact shifts can depend on the same set of photon momenta. -/

noncomputable section
open MeasureTheory MeasureTheory.Measure Set Filter Real UV.SectorPlane
open scoped Matrix.Norms.L2Operator
namespace UV.HeatLinkMarks

theorem pi_count_eq {I K : Type*} [Fintype I] [Countable K] [MeasurableSpace K]
    [MeasurableSingletonClass K] :
    Measure.pi (fun _ : I => (count : Measure K)) = count := by
  apply Measure.ext_of_singleton
  intro k
  rw [←univ_pi_singleton k,Measure.pi_pi,univ_pi_singleton]
  simp

theorem prod_count_eq {K L : Type*} [Countable K] [Countable L] [MeasurableSpace K]
    [MeasurableSpace L] [MeasurableSingletonClass K] [MeasurableSingletonClass L] :
    (count : Measure K).prod (count : Measure L) = count := by
  apply Measure.ext_of_singleton
  rintro ⟨k,l⟩
  rw [←singleton_prod_singleton,prod_prod,singleton_prod_singleton]
  simp

/-- Fourier spinor entry at the endpoints of an open charged line.
The zero-vertex case retains the actual free inverse. -/
def openEntryAtWidths {l : ℕ} {n : Fin l → ℕ} (v : (i : Fin l) → Vertex (n i)) (k t : OSFourSpace)
    (i j : Fin 4) (m ζ σ : ℝ) : ℂ := (chainAtWidths v m ζ σ k * propagator m ζ t) i j

def openEntry {l : ℕ} {n : Fin l → ℕ} (v : (i : Fin l) → Vertex (n i)) (k t : OSFourSpace)
    (i j : Fin 4) (m σ : ℝ) : ℂ := (chain v m σ k * propagator m σ t) i j

theorem open_bound_at_widths (w : ℝ → ℝ) (b : NormalReciprocalBasis) {m : ℝ} (hm : 0<m) {l : ℕ} (n : Fin l → ℕ) :
    ∃ C : ℝ, 0≤C ∧ ∀ σ : ℝ, 0<σ → ∀ v k t i j,
      ‖@openEntryAtWidths l n v k t i j m (w σ) σ‖ ≤ C*σ^(∑ i, n i) := by
  obtain ⟨C,hC,H⟩ := chain_uniform_at_widths w b hm n
  refine ⟨C*m⁻¹,mul_nonneg hC (inv_nonneg.mpr hm.le),fun σ hσ v k t i j => ?_⟩
  exact (wilson_matrix_entry_le_opnorm _ _ _).trans ((norm_mul_le ..).trans
    ((mul_le_mul (H σ hσ v k) (propagator_norm hm (w σ) t) (norm_nonneg _) (mul_nonneg hC (pow_nonneg hσ.le _))).trans_eq (by ring)))

theorem open_bound (b : NormalReciprocalBasis) {m : ℝ} (hm : 0<m) {l : ℕ} (n : Fin l → ℕ) :
    ∃ C : ℝ, 0≤C ∧ ∀ σ : ℝ, 0<σ → ∀ v k t i j,
      ‖@openEntry l n v k t i j m σ‖ ≤ C*σ^(∑ i, n i) :=
  open_bound_at_widths id b hm n

/-- Momentum constraints, endpoints and spin contractions are applied after
choosing the independent photon modes. Both marks of a self-contraction
may occur on one charged contact. -/
structure Shape where
  photons : ℕ
  cycles : ℕ
  openLines : ℕ
  cycleLength : Fin cycles → ℕ
  openLength : Fin openLines → ℕ
  anchorOrder : Fin cycles → ℕ
  cycleOrder : (i : Fin cycles) → Fin (cycleLength i) → ℕ
  openOrder : (i : Fin openLines) → Fin (openLength i) → ℕ

abbrev Shape.PhotonModes (g : Shape) (b : NormalReciprocalBasis) := Fin g.photons → NormalReciprocalLattice b
abbrev Shape.Modes (g : Shape) (b : NormalReciprocalBasis) :=
  g.PhotonModes b × (Fin g.cycles → NormalReciprocalLattice b)

structure Routing (g : Shape) (b : NormalReciprocalBasis) where
  photonTests : Fin g.photons → WilsonPhotonPolarizations
  anchor : (i : Fin g.cycles) → g.PhotonModes b → Vertex (g.anchorOrder i)
  tails : (i : Fin g.cycles) → g.PhotonModes b → (j : Fin (g.cycleLength i)) → Vertex (g.cycleOrder i j)
  opens : (i : Fin g.openLines) → g.PhotonModes b → (j : Fin (g.openLength i)) → Vertex (g.openOrder i j)
  firstMode : Fin g.openLines → g.PhotonModes b → OSFourSpace
  lastMode : Fin g.openLines → g.PhotonModes b → OSFourSpace
  firstSpin : Fin g.openLines → Fin 4
  lastSpin : Fin g.openLines → Fin 4

def Routing.outerAtWidths {g b} (R : Routing g b) (m ζ σ r : ℝ) (p : g.PhotonModes b) : ℂ :=
  (∏ e, ((wilsonTransverseEntry (R.photonTests e).incoming (R.photonTests e).outgoing (p e) * photon r (p e) : ℝ) : ℂ)) *
    ∏ i, openEntryAtWidths (R.opens i p) (R.firstMode i p) (R.lastMode i p) (R.firstSpin i) (R.lastSpin i) m ζ σ

def Routing.outer {g b} (R : Routing g b) (m σ r : ℝ) (p : g.PhotonModes b) : ℂ :=
  (∏ e, ((wilsonTransverseEntry (R.photonTests e).incoming (R.photonTests e).outgoing (p e) * photon r (p e) : ℝ) : ℂ)) *
    ∏ i, openEntry (R.opens i p) (R.firstMode i p) (R.lastMode i p) (R.firstSpin i) (R.lastSpin i) m σ

def Routing.termAtWidths {g b} (R : Routing g b) (m ζ σ r : ℝ) : g.Modes b → ℂ :=
  wilsonJointFactors (R.outerAtWidths m ζ σ r) (fun i p k => cycleAtWidths (R.anchor i p) (R.tails i p) m ζ σ k)

def Routing.term {g b} (R : Routing g b) (m σ r : ℝ) : g.Modes b → ℂ :=
  wilsonJointFactors (R.outer m σ r) (fun i p k => cycle (R.anchor i p) (R.tails i p) m σ k)

theorem photon_all (b : NormalReciprocalBasis) :
    ∃ B : ℝ, 0≤B ∧ ∀ r : ℝ, 0<r → let f := fun k : NormalReciprocalLattice b => photon r k
      Integrable f count ∧ (∫ k, f k ∂count) ≤ B*((min r 1)^2)⁻¹ := by
  obtain ⟨B,hB,H⟩ := photon_sampling b
  refine ⟨B,hB,fun r hr => ?_⟩
  let t := min r 1
  have ht : 0<t := lt_min hr zero_lt_one
  obtain ⟨hi,hb⟩ := H t ht (min_le_right ..)
  have hm (s : ℝ) : Measurable (photon s) := by unfold photon; fun_prop
  have hIc := (integrable_map_measure (hm t).aestronglyMeasurable measurable_subtype_coe.aemeasurable).mp hi
  have he := integral_map (μ := (count : Measure (NormalReciprocalLattice b)))
    measurable_subtype_coe.aemeasurable (hm t).aestronglyMeasurable
  have hpt (k : NormalReciprocalLattice b) : photon r k ≤ photon t k := by
    unfold photon
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    apply exp_le_exp.mpr
    nlinarith [mul_le_mul_of_nonneg_right (min_le_left r 1) (norm_nonneg (k:OSFourSpace))]
  have hI : Integrable (fun k : NormalReciprocalLattice b => photon r k) count := by
    apply hIc.mono' ((hm r).comp measurable_subtype_coe).aestronglyMeasurable
    exact ae_of_all _ fun k => by
      change ‖photon r k‖ ≤ photon t k
      rw [Real.norm_of_nonneg (show 0≤photon r k from div_nonneg (exp_pos _).le (sq_nonneg _))]
      exact hpt k
  exact ⟨hI,(integral_mono hI hIc hpt).trans (he.symm.trans_le hb)⟩

/-- The exponent is the sum, over all contacts in the diagram, of the
number of its photon marks minus one. -/
def Shape.extraMarks (g : Shape) :=
  (∑ i, ∑ j, g.openOrder i j) + ∑ i, (g.anchorOrder i + ∑ j, g.cycleOrder i j)

theorem routed_graph_absolute_at_widths (w : ℝ → ℝ) (b : NormalReciprocalBasis) {m : ℝ} (hm : 0<m) (g : Shape) :
    ∃ C : ℝ, 0≤C ∧ ∀ (R : Routing g b) (σ r : ℝ), 0<σ → 0<r →
      Summable (fun z => ‖R.termAtWidths m (w σ) σ r z‖) ∧
      (∑' z, ‖R.termAtWidths m (w σ) σ r z‖) ≤ C*σ^g.extraMarks*
        (((min σ 1)^4)⁻¹)^g.cycles*(((min r 1)^2)⁻¹)^g.photons := by
  classical
  obtain ⟨B,hB,HB⟩ := photon_all b
  choose O hO HO using fun i => open_bound_at_widths w b hm (g.openOrder i)
  choose D hD HD using fun i => cycle_sampling_at_widths w b hm (g.anchorOrder i) (g.cycleOrder i)
  let C := B^g.photons*(∏ i,O i)*(∏ i,D i)
  have hOC := Finset.prod_nonneg (s := Finset.univ) (fun i _ => hO i)
  have hDC := Finset.prod_nonneg (s := Finset.univ) (fun i _ => hD i)
  refine ⟨C,mul_nonneg (mul_nonneg (pow_nonneg hB _) hOC) hDC,?_⟩
  intro R σ r hσ hr
  let X := g.PhotonModes b
  let f := fun k : NormalReciprocalLattice b => photon r k
  have hf (k) : 0≤f k := div_nonneg (exp_pos _).le (sq_nonneg _)
  obtain ⟨hI,hIB⟩ := HB r hr
  let op := ∏ i, O i*σ^(∑ j, g.openOrder i j)
  have hop : 0≤op := Finset.prod_nonneg (fun i _ => mul_nonneg (hO i) (pow_nonneg hσ.le _))
  let U := fun p : X => (∏ e, f (p e))*op
  have hPi : Integrable (fun p : X => ∏ e, f (p e)) count := by
    rw [←pi_count_eq]; exact Integrable.fintype_prod (fun _ => hI)
  have hU : Integrable U count := hPi.mul_const op
  have hpt (p : X) : ‖R.outerAtWidths m (w σ) σ r p‖ ≤ U p := by
    simp only [Routing.outerAtWidths,norm_mul,norm_prod,Complex.norm_real,Real.norm_eq_abs]
    apply mul_le_mul _ _ (Finset.prod_nonneg fun _ _ => norm_nonneg _) (Finset.prod_nonneg fun _ _ => hf _)
    · apply Finset.prod_le_prod (fun _ _ => mul_nonneg (abs_nonneg _) (abs_nonneg _))
      intro e _
      rw [abs_of_nonneg (hf (p e))]
      exact mul_le_of_le_one_left (hf _) (wilson_transverse_entry_bound ..)
    · exact Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun i _ => HO i σ hσ ..)
  have ho := hU.mono' (measurable_of_countable (R.outerAtWidths m (w σ) σ r)).aestronglyMeasurable (ae_of_all _ hpt)
  have hbouter : (∫ p, ‖R.outerAtWidths m (w σ) σ r p‖ ∂count) ≤ (B*((min r 1)^2)⁻¹)^g.photons*op := by
    apply (integral_mono ho.norm hU hpt).trans
    dsimp only [U]
    rw [integral_mul_const,←pi_count_eq,integral_fintype_prod_eq_prod]
    simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (integral_nonneg hf) hIB _) hop
  let M := fun i => D i*σ^(g.anchorOrder i + ∑ j, g.cycleOrder i j)*((min σ 1)^4)⁻¹
  have hM (i) : 0≤M i := by dsimp [M]; have := hD i; have := lt_min hσ zero_lt_one; positivity
  have HG := wilson_joint_factors_measure (fun _ : Fin g.cycles => (count : Measure (NormalReciprocalLattice b)))
    (count : Measure X) (measurable_of_countable _) ho (F := fun i (p : X) (k : NormalReciprocalLattice b) =>
    cycleAtWidths (R.anchor i p) (R.tails i p) m (w σ) σ k) (fun _ => measurable_of_countable _)
    (fun i p => (HD i σ hσ (R.anchor i p) (R.tails i p)).1) M
    (fun i p => (HD i σ hσ (R.anchor i p) (R.tails i p)).2)
  dsimp only at HG
  rw [pi_count_eq,prod_count_eq] at HG
  change Integrable (R.termAtWidths m (w σ) σ r) count ∧ _ at HG
  refine ⟨integrable_count_iff.mp HG.1,?_⟩
  have he := integral_countable' HG.1.norm
  simp only [measureReal_def, count_singleton, ENNReal.toReal_one,one_smul] at he
  rw [←he]
  apply HG.2.trans
  apply (mul_le_mul_of_nonneg_right hbouter (Finset.prod_nonneg fun i _ => hM i)).trans_eq
  simp only [op,M,C,Shape.extraMarks,Finset.sum_add_distrib,pow_add,Finset.prod_mul_distrib,
    Finset.prod_const,Finset.card_univ,Fintype.card_fin,Finset.prod_pow_eq_pow_sum,mul_pow]
  ring

theorem routed_graph_absolute (b : NormalReciprocalBasis) {m : ℝ} (hm : 0<m) (g : Shape) :
    ∃ C : ℝ, 0≤C ∧ ∀ (R : Routing g b) (σ r : ℝ), 0<σ → 0<r →
      Summable (fun z => ‖R.term m σ r z‖) ∧
      (∑' z, ‖R.term m σ r z‖) ≤ C*σ^g.extraMarks*
        (((min σ 1)^4)⁻¹)^g.cycles*(((min r 1)^2)⁻¹)^g.photons :=
  routed_graph_absolute_at_widths id b hm g

end UV.HeatLinkMarks
