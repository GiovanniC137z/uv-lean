import UV.ZeroKuboVacVertices
import UV.ContinueTwoBandFourierRawCells

/-! Exact product-measure unfolding of the independent spatial lifts while retaining every real carrier time. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Vacuum

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.SectorPlane.OrderedTwoBandPath Real
open scoped RealInnerProductSpace ComplexConjugate ENNReal


variable {n : ℕ} {R : ℝ}

def region (R : ℝ) : Set Step := univ ×ˢ cube R
def layer (R : ℝ) (n : ℕ) := Set.univ.pi (fun _ : Fin n => region R)
def traceLaw (μ : Measure Step) (n : ℕ) := Measure.pi (fun _ : Fin n => μ)

instance (R : ℝ) : SigmaFinite (full R) := by unfold full;infer_instance

theorem product_layer (R : ℝ) (n : ℕ) :
    traceLaw (full R) n=volume.restrict (layer R n) := by
  have he : full R=volume.restrict (region R) := by
    rw [full,box,region,Measure.volume_eq_prod,←Measure.prod_restrict,Measure.restrict_univ]
  rw [he,layer,volume_pi,Measure.restrict_pi_pi];rfl

theorem product_le (L R : ℝ) (n : ℕ) : traceLaw (slab L R) n ≤ traceLaw (full R) n := by
  let E := Icc (-L) L ×ˢ cube R
  rw [product_layer]
  have he : traceLaw (slab L R) n = volume.restrict (univ.pi fun _ : Fin n => E) := by
    rw [volume_pi,Measure.restrict_pi_pi]
    rfl
  rw [he]
  apply Measure.restrict_mono _ le_rfl
  exact fun z hz i hi => ⟨mem_univ _,(hz i hi).2⟩

def cellMap (R : ℝ) (z : Walk n) (i : Fin n) (j : Fin 3) : ℤ :=
  ⌊(z i).2 j / side R⌋

def stripSet (R : ℝ) (h : Fin n → Wind) : Set (Walk n) := cellMap R ⁻¹' {h}

theorem strip_measurable (R : ℝ) (h : Fin n → Wind) : MeasurableSet (stripSet R h) := by
  apply MeasurableSet.preimage (measurableSet_singleton h)
  apply measurable_pi_lambda;intro i
  apply measurable_pi_lambda;intro j
  exact Int.measurable_floor.comp
    (((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) j).comp
      (continuous_snd.comp (continuous_apply i))).div_const _).measurable

theorem translated_strip (hr : 0<R) (h : Fin n → Wind) :
    (fun x : Walk n => x + fun i => lifts R (h i)) ⁻¹' stripSet R h=layer R n := by
  ext z
  have hp := side_pos hr
  have he (i j) : ((z i).2 j+side R*(h i j:ℝ))/side R=(z i).2 j/side R+(h i j:ℝ) :=
    by field_simp
  change (fun i j => ⌊((z i).2 j+side R*(h i j:ℝ))/side R⌋)=h ↔ _
  simp only [he,funext_iff,Int.floor_add_intCast,add_eq_right,Int.floor_eq_zero_iff,mem_Ico,
    show ∀ x : ℝ, 0≤x/side R ↔ 0≤x from fun x =>
      by simpa using (le_div_iff₀ hp : (0:ℝ)≤x/side R ↔ _),
    div_lt_one hp]
  simp [layer,region,cube,twoBandTorusCell,Fin.forall_fin_succ]

theorem unfold_lifts (hr : 0<R) (F : Walk n → ℝ≥0∞) :
    (∑' h : Fin n → Wind,∫⁻ z,F (fun i => z i+lifts R (h i)) ∂traceLaw (full R) n)=∫⁻ z,F z := by
  have hU : ⋃ h : Fin n → Wind,stripSet R h=univ :=
    eq_univ_of_forall fun z => mem_iUnion.mpr ⟨cellMap R z,rfl⟩
  have hD : Pairwise (fun h k : Fin n → Wind => Disjoint (stripSet R h) (stripSet R k)) :=
    fun h k hne => Set.disjoint_left.mpr fun _ hh hk => hne (hh.symm.trans hk)
  have hl := lintegral_iUnion (μ:=volume) (strip_measurable R) hD F
  rw [hU,Measure.restrict_univ] at hl
  rw [product_layer]
  refine Eq.trans ?_ hl.symm
  apply tsum_congr
  intro h
  let T := fun i => lifts R (h i)
  letI : (volume : Measure Step).IsAddRightInvariant := by
    rw [Measure.volume_eq_prod];infer_instance
  letI : (volume : Measure (Fin n → Step)).IsAddRightInvariant :=
    Measure.pi.isAddRightInvariant (fun _ : Fin n => (volume : Measure Step))
  have he := (measurePreserving_add_right (volume : Measure (Fin n → Step)) T).setLIntegral_comp_preimage_emb
    (Homeomorph.addRight T).measurableEmbedding F (stripSet R h)
  rw [translated_strip hr h] at he
  exact he

end UV.SlabPhoton.Vacuum
