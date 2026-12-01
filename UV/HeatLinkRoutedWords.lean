import UV.HeatLinkMarkSampling
import UV.ContinueTwoBandGaussianMarks
import UV.ContinueNormalCircleWord

/-! Products of the actual free inverse and the cube-averaged spin
vertices, with one independent reciprocal momentum per charged cycle. -/

noncomputable section
open MeasureTheory Real Filter UV.SectorPlane
open scoped Matrix.Norms.L2Operator
namespace UV.HeatLinkMarks
local instance : MeasurableSpace DiracMatrix := borel _
local instance : BorelSpace DiracMatrix := ⟨rfl⟩

/-- All four-vectors are in the same orthonormal locked-plane chart.
A contact always has at least one labelled photon endpoint. -/
structure Vertex (n : ℕ) where
  directions : Fin (n+1) → UnitVector OSFourSpace
  transfers : Fin (n+1) → OSFourSpace
  incoming : OSFourSpace

def Vertex.contact {n : ℕ} (v : Vertex n) (σ : ℝ) :=
  contactAverage (twoBandPathFractions (n+1)) σ v.directions (chordShift v.incoming v.transfers)

def propagator (m σ : ℝ) (k : OSFourSpace) : DiracMatrix :=
  ((m:ℂ) • (1:DiracMatrix) + kinetic σ k)⁻¹

theorem propagator_norm {m : ℝ} (hm : 0<m) (σ : ℝ) (k : OSFourSpace) :
    ‖propagator m σ k‖ ≤ m⁻¹ := by
  simpa only [propagator,LinearIsometryEquiv.apply_symm_apply] using
    (locked_free_inverse hm σ (UV.HeatMaxwell.heatSectorCoordinates.symm k)).2

def Vertex.blockAtWidths {n : ℕ} (v : Vertex n) (m ζ σ : ℝ) (k : OSFourSpace) :=
  propagator m ζ (k+v.incoming) * v.contact σ k

def Vertex.block {n : ℕ} (v : Vertex n) (m σ : ℝ) (k : OSFourSpace) :=
  propagator m σ (k+v.incoming) * v.contact σ k

/-- Uniform block bounds include both the inverse on its incoming leg
and the positive number of averaged marks on the vertex. -/
theorem block_sampling_at_widths (w : ℝ → ℝ) (b : NormalReciprocalBasis) {m : ℝ} (hm : 0<m) (n : ℕ) :
    ∃ C D : ℝ, 0≤C ∧ 0≤D ∧ ∀ σ : ℝ, 0<σ → ∀ v : Vertex n,
      (∀ k, ‖v.blockAtWidths m (w σ) σ k‖ ≤ C*σ^n) ∧
      Integrable (fun k : NormalReciprocalLattice b => v.blockAtWidths m (w σ) σ k) Measure.count ∧
      (∫ k : NormalReciprocalLattice b, ‖v.blockAtWidths m (w σ) σ k‖ ∂Measure.count) ≤ D*σ^n*((min σ 1)^4)⁻¹ := by
  obtain ⟨C,D,hC,hD,H⟩ := contact_sampling b n
  have hm' := inv_nonneg.mpr hm.le
  refine ⟨m⁻¹*C,m⁻¹*D,mul_nonneg hm' hC,mul_nonneg hm' hD,fun σ hσ v => ?_⟩
  obtain ⟨hM,hU,hI,hB⟩ := H σ hσ v.directions (twoBandPathFractions (n+1))
    (chordShift v.incoming v.transfers) (chordShift_measurable ..)
  have hpt (k : OSFourSpace) : ‖v.blockAtWidths m (w σ) σ k‖ ≤ m⁻¹*‖v.contact σ k‖ :=
    (norm_mul_le ..).trans (mul_le_mul_of_nonneg_right (propagator_norm hm (w σ) _) (norm_nonneg _))
  have hMc : Measurable (v.contact σ) := hM
  have hLc := (integrable_map_measure hMc.aestronglyMeasurable measurable_subtype_coe.aemeasurable).mp hI
  have hMaj := hLc.norm.const_mul m⁻¹
  have hi : Integrable (fun k : NormalReciprocalLattice b => v.blockAtWidths m (w σ) σ k) Measure.count :=
    hMaj.mono' (measurable_of_countable _).aestronglyMeasurable (ae_of_all _ fun k => hpt k)
  refine ⟨fun k => ((hpt k).trans (mul_le_mul_of_nonneg_left (hU k) hm')).trans_eq (by ring),
    hi,(integral_mono hi.norm hMaj (fun k => hpt k)).trans ?_⟩
  rw [integral_const_mul]
  have he := integral_map (μ := (Measure.count : Measure (NormalReciprocalLattice b)))
    measurable_subtype_coe.aemeasurable hMc.norm.aestronglyMeasurable
  exact (mul_le_mul_of_nonneg_left (he.symm.trans_le hB) hm').trans_eq (by ring)

theorem block_sampling (b : NormalReciprocalBasis) {m : ℝ} (hm : 0<m) (n : ℕ) :
    ∃ C D : ℝ, 0≤C ∧ 0≤D ∧ ∀ σ : ℝ, 0<σ → ∀ v : Vertex n,
      (∀ k, ‖v.block m σ k‖ ≤ C*σ^n) ∧
      Integrable (fun k : NormalReciprocalLattice b => v.block m σ k) Measure.count ∧
      (∫ k : NormalReciprocalLattice b, ‖v.block m σ k‖ ∂Measure.count) ≤ D*σ^n*((min σ 1)^4)⁻¹ :=
  block_sampling_at_widths id b hm n

def chainAtWidths {l : ℕ} {n : Fin l → ℕ} (v : (i : Fin l) → Vertex (n i)) (m ζ σ : ℝ) (k : OSFourSpace) :=
  normalOrderedWord (fun i => (v i).blockAtWidths m ζ σ k)

def chain {l : ℕ} {n : Fin l → ℕ} (v : (i : Fin l) → Vertex (n i)) (m σ : ℝ) (k : OSFourSpace) :=
  normalOrderedWord (fun i => (v i).block m σ k)

/-- The constants depend only on the finite list of mark counts, the
mass and the torus. No bound on the routed transfers is required. -/
theorem chain_uniform_at_widths (w : ℝ → ℝ) (b : NormalReciprocalBasis) {m : ℝ} (hm : 0<m) {l : ℕ} (n : Fin l → ℕ) :
    ∃ C : ℝ, 0≤C ∧ ∀ σ : ℝ, 0<σ → ∀ (v : (i : Fin l) → Vertex (n i)) (k : OSFourSpace),
      ‖chainAtWidths v m (w σ) σ k‖ ≤ C*σ^(∑ i, n i) := by
  choose C D hC _ h using fun i => block_sampling_at_widths w b hm (n i)
  refine ⟨∏ i, C i,Finset.prod_nonneg (fun i _ => hC i),fun σ hσ v k => ?_⟩
  have hb := (List.ofFn (fun i => (v i).blockAtWidths m (w σ) σ k)).norm_prod_le
  simp only [List.map_ofFn,List.prod_ofFn,Function.comp_def] at hb
  apply hb.trans
  calc
    _ ≤ ∏ i, C i*σ^(n i) := Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun i _ => (h i σ hσ (v i)).1 k)
    _ = _ := by rw [Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum]

theorem chain_uniform (b : NormalReciprocalBasis) {m : ℝ} (hm : 0<m) {l : ℕ} (n : Fin l → ℕ) :
    ∃ C : ℝ, 0≤C ∧ ∀ σ : ℝ, 0<σ → ∀ (v : (i : Fin l) → Vertex (n i)) (k : OSFourSpace),
      ‖chain v m σ k‖ ≤ C*σ^(∑ i, n i) :=
  chain_uniform_at_widths id b hm n

def cycleAtWidths {a l : ℕ} {n : Fin l → ℕ} (v₀ : Vertex a) (v : (i : Fin l) → Vertex (n i))
    (m ζ σ : ℝ) (k : OSFourSpace) : ℂ := (v₀.blockAtWidths m ζ σ k * chainAtWidths v m ζ σ k).trace

def cycle {a l : ℕ} {n : Fin l → ℕ} (v₀ : Vertex a) (v : (i : Fin l) → Vertex (n i))
    (m σ : ℝ) (k : OSFourSpace) : ℂ := (v₀.block m σ k * chain v m σ k).trace

/-- The marked anchor may be a contact with both ends of a photon.
The other factors keep their actual order inside the spin trace. -/
theorem cycle_sampling_at_widths (w : ℝ → ℝ) (b : NormalReciprocalBasis) {m : ℝ} (hm : 0<m) (a : ℕ) {l : ℕ} (n : Fin l → ℕ) :
    ∃ D : ℝ, 0≤D ∧ ∀ σ : ℝ, 0<σ → ∀ (v₀ : Vertex a) (v : (i : Fin l) → Vertex (n i)),
      let F := fun k : NormalReciprocalLattice b => cycleAtWidths v₀ v m (w σ) σ k
      Integrable F Measure.count ∧ (∫ k, ‖F k‖ ∂Measure.count) ≤ D*σ^(a+∑ i, n i)*((min σ 1)^4)⁻¹ := by
  obtain ⟨_,D,_,hD,H⟩ := block_sampling_at_widths w b hm a
  obtain ⟨C,hC,ht⟩ := chain_uniform_at_widths w b hm n
  refine ⟨4*C*D,by positivity,fun σ hσ v₀ v => ?_⟩
  let K := 4*(C*σ^(∑ i,n i))
  have hK : 0≤K := by dsimp [K]; positivity
  have hb (k : NormalReciprocalLattice b) : ‖cycleAtWidths v₀ v m (w σ) σ k‖ ≤ K*‖v₀.blockAtWidths m (w σ) σ k‖ := by
    apply (wilson_trace_le_opnorm _).trans
    apply (mul_le_mul_of_nonneg_left ((norm_mul_le ..).trans (mul_le_mul_of_nonneg_left (ht σ hσ v k)
      (norm_nonneg (v₀.blockAtWidths m (w σ) σ k)))) (by norm_num : (0:ℝ)≤4)).trans_eq
    dsimp [K]; ring
  obtain ⟨_,hI,hB⟩ := H σ hσ v₀
  have hMaj := hI.norm.const_mul K
  have hi := hMaj.mono' (measurable_of_countable (fun k : NormalReciprocalLattice b =>
    cycleAtWidths v₀ v m (w σ) σ k)).aestronglyMeasurable (ae_of_all _ hb)
  refine ⟨hi,(integral_mono hi.norm hMaj hb).trans ?_⟩
  rw [integral_const_mul,pow_add]
  exact (mul_le_mul_of_nonneg_left hB hK).trans_eq (by dsimp [K]; ring)

theorem cycle_sampling (b : NormalReciprocalBasis) {m : ℝ} (hm : 0<m) (a : ℕ) {l : ℕ} (n : Fin l → ℕ) :
    ∃ D : ℝ, 0≤D ∧ ∀ σ : ℝ, 0<σ → ∀ (v₀ : Vertex a) (v : (i : Fin l) → Vertex (n i)),
      let F := fun k : NormalReciprocalLattice b => cycle v₀ v m σ k
      Integrable F Measure.count ∧ (∫ k, ‖F k‖ ∂Measure.count) ≤ D*σ^(a+∑ i, n i)*((min σ 1)^4)⁻¹ :=
  cycle_sampling_at_widths id b hm a n

end UV.HeatLinkMarks
