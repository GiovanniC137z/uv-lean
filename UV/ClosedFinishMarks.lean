import UV.ClosedFinishModel
import UV.NeutralTipPreparedTilt
import UV.SeamResummedPhysicalSlab
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
/-! Common source of all odd and even hop histories. The initial active
and spectator positions have normalized cell volume. A single radial
history is used for all visits, independently of the Gaussian steps. -/
noncomputable section
namespace UV.SeamResummed
open UV.OpticalPairVolume UV.ClosedReturn UV.RevisionSpectrum UV.MarkedRoot.OrderedAction
open UV.NeutralTipMaxwell UV.SectorPlane UV.NeutralTipCharge
open MeasureTheory Real Set Filter ProbabilityTheory
open scoped RealInnerProductSpace ENNReal NNReal Topology Asymptotics

abbrev SlabMarks (T : ℝ) := RadialHistory T × (ℕ→Spatial) × Spatial × Spatial
def cellUniform (d : ℝ) : Measure Spatial :=
  (MeasureTheory.FiniteMeasure.normalize (⟨returnCellLaw d,inferInstance⟩:MeasureTheory.FiniteMeasure Spatial) : Measure Spatial)

instance (d : ℝ) : IsProbabilityMeasure (cellUniform d) := by unfold cellUniform;infer_instance

variable {T d κ : ℝ} {h : ℕ}

def heatTape (hk : 0<κ) : Measure (ℕ→Spatial) :=
  letI := heat_step_probability hk
  Measure.infinitePi fun _:ℕ => heatStepLaw κ

instance (hk : 0<κ) : IsProbabilityMeasure (heatTape hk) := by
  letI := heat_step_probability hk
  unfold heatTape
  infer_instance

def slabMarksLaw (hT : 0<T) (hk : 0<κ) (d:ℝ) :=
  (neutralContinuousRadialLaw hT).prod
    ((heatTape hk).prod ((cellUniform d).prod (cellUniform d)))

instance (hT : 0<T) (hk : 0<κ) (d : ℝ) : IsProbabilityMeasure (slabMarksLaw hT hk d) := by
  letI := neutral_continuous_radial_probability hT
  unfold slabMarksLaw
  infer_instance

def hopMark (τ:Fin h→ℝ) (i:Fin h) (q:SlabMarks T) : ℝ×Spatial :=
  (q.1.val (τ i),q.2.1 i.val)

theorem map_radial_marks (hT : 0<T) (hk : 0<κ) (d:ℝ) :
    (slabMarksLaw hT hk d).map Prod.fst = neutralRadialLaw (neutralReferenceLaw hT) := by
  letI := neutral_continuous_radial_probability hT
  rw [neutral_reference_retilt,slabMarksLaw,Measure.map_fst_prod]
  simp

private theorem tape_one (hk : 0<κ) (i:ℕ) :
    (heatTape hk).map (fun w=>w i)=heatStepLaw κ := by
  letI := heat_step_probability hk
  exact (measurePreserving_eval_infinitePi (fun _:ℕ => heatStepLaw κ) i).map_eq

private theorem tape_two (hk : 0<κ) {i j:ℕ} (hij : i≠j) :
    (heatTape hk).map (fun w=>(w i,w j))=(heatStepLaw κ).prod (heatStepLaw κ) := by
  letI := heat_step_probability hk
  have ind : iIndepFun (fun (k:ℕ) (w:ℕ→Spatial) => w k) (heatTape hk) :=
    iIndepFun_infinitePi (μ:=fun _:ℕ => heatStepLaw κ) (X:=fun _ => id) (fun _ => measurable_id)
  have eq := (indepFun_iff_map_prod_eq_prod_map_map (measurable_pi_apply i).aemeasurable
      (measurable_pi_apply j).aemeasurable).mp (ind.indepFun hij)
  simpa only [tape_one] using eq

private theorem mark_law {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    (hT : 0<T) (hk : 0<κ) (d:ℝ) {r : RadialHistory T→X} {y : (ℕ→Spatial)→Y}
    (mr : Measurable r) (my : Measurable y) :
    (slabMarksLaw hT hk d).map (fun q=>(r q.1,y q.2.1))=
      ((neutralContinuousRadialLaw hT).map r).prod ((heatTape hk).map y) := by
  letI := neutral_continuous_radial_probability hT
  have e : ((heatTape hk).prod ((cellUniform d).prod (cellUniform d))).map (y ∘ Prod.fst) =
      (heatTape hk).map y := by rw [←Measure.map_map my measurable_fst,Measure.map_fst_prod];simp
  conv_rhs => rw [←e,Measure.map_prod_map _ _ mr (my.comp measurable_fst)]
  rfl

theorem hop_mark_stationary (hT : 0<T) (hk : 0<κ) (d:ℝ) (τ:Fin h→ℝ) (i:Fin h) :
    (slabMarksLaw hT hk d).map (hopMark τ i)=
      (quarticRadiusLaw neutralChargeDensity).prod (heatStepLaw κ) := by
  have m : Measurable (fun p:RadialHistory T => p.val (τ i)) :=
    ((continuous_eval_const _).comp continuous_subtype_val).measurable
  simpa only [neutral_continuous_radial_marginal,tape_one] using
    mark_law hT hk d m (measurable_pi_apply (X:=fun _:ℕ => Spatial) i.val)

private theorem symmetric_pair (hT : 0<T) {s t:ℝ} (hs:s∈Icc 0 T) (ht:t∈Icc 0 T) (hne : s≠t) :
    ∃ C:ℝ≥0, (neutralContinuousRadialLaw hT).map (fun p => (p.val s,p.val t)) ≤
      C • (quarticRadiusLaw flatProfile).prod (quarticRadiusLaw flatProfile) := by
  rcases hne.lt_or_gt with h|h
  · obtain ⟨C,b⟩ := neutral_radial_pair_domination hT (sub_pos.mpr h)
    exact ⟨C,b _ hs _ ht le_rfl⟩
  obtain ⟨C,b⟩ := neutral_radial_pair_domination hT (sub_pos.mpr h)
  have e := Measure.map_mono (b _ ht _ hs le_rfl) measurable_swap
  have m (x) : Measurable (fun p:RadialHistory T => p.val x) :=
    ((continuous_eval_const _).comp continuous_subtype_val).measurable
  rw [Measure.map_map measurable_swap ((m t).prodMk (m s)),Measure.map_smul,Measure.prod_swap] at e
  exact ⟨C,e⟩

theorem hop_mark_pair (hT : 0<T) (hk : 0<κ) (d:ℝ) (τ:Fin h→ℝ) (i j:Fin h)
    (hij:i≠j) (hi:τ i∈Icc 0 T) (hj:τ j∈Icc 0 T) (ne : τ i≠τ j) :
    ∃ (radii : Measure (ℝ × ℝ)) (k : ℝ≥0),
      radii ≤ k • (quarticRadiusLaw flatProfile).prod (quarticRadiusLaw flatProfile) ∧
      (slabMarksLaw hT hk d).map (fun q => (hopMark τ i q,hopMark τ j q)) =
        (radii.prod ((heatStepLaw κ).prod (heatStepLaw κ))).map (fun z => ((z.1.1,z.2.1),(z.1.2,z.2.2))) := by
  obtain ⟨k,b⟩ := symmetric_pair hT hi hj ne
  refine ⟨_,k,b,?_⟩
  have m (x) : Measurable (fun p:RadialHistory T => p.val x) :=
    ((continuous_eval_const _).comp continuous_subtype_val).measurable
  have a (i:Fin h) := measurable_pi_apply (X:=fun _:ℕ => Spatial) i.val
  have eq := mark_law hT hk d ((m (τ i)).prodMk (m (τ j))) ((a i).prodMk (a j))
  rw [tape_two hk (fun v => hij (Fin.ext v))] at eq
  rw [←eq,Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

end UV.SeamResummed
