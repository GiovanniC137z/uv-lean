import UV.ClosedFinishTrack
import UV.SelectionFinishDyson
import UV.SelectionFinishCell

/-! Instantiation of the marked source on each strict time chamber.
No independence of different radial times or Maxwell currents is imposed. -/
noncomputable section
namespace UV.SeamResummed
open UV.OpticalPairVolume UV.ClosedReturn UV.RevisionSpectrum UV.MarkedRoot.OrderedAction
open UV.NeutralTipMaxwell UV.SectorPlane UV.NeutralTipCharge
open MeasureTheory Real Set Filter ProbabilityTheory
open scoped RealInnerProductSpace ENNReal NNReal Topology Asymptotics

variable {d T κ:ℝ} {h:ℕ}

theorem slab_mark_meas (τ:Fin h→ℝ) (i:Fin h) : Measurable (@hopMark T h τ i) := by
  exact ((continuous_eval_const (τ i)).comp
    (continuous_subtype_val.comp continuous_fst)).measurable.prodMk
      ((measurable_pi_apply i.val).comp measurable_snd.fst)

theorem slab_sep_meas (τ:Fin h→ℝ) :
    Measurable (fun p:SlabMarks T × ℝ=>slabSeparation (τ,p.1) p.2) := by
  simpa only [Function.comp_def] using (separation_meas (T:=T) (h:=h)).comp
    ((measurable_const (a:=τ) |>.prodMk measurable_fst).prodMk measurable_snd)

theorem slab_cost_meas (hT:0<T) (hd:0<d) (τ:Fin h→ℝ) : Measurable (@pathCost d T h hd τ) := by
  simpa only [Function.comp_def] using (path_cost_meas hT hd).comp (measurable_prodMk_left (x:=τ))

theorem marks_preparation (hT:0<T) (hd:0<d) (hk:0<κ) (τ:Fin h→ℝ)
    (mono:StrictMono τ) (inside:∀ i,τ i∈Icc 0 T) :
    Nonempty (PhysicalCubicHopPreparation (SlabMarks T) CurrentSpace d κ T
        neutralChargeDensity (neutralReferenceLaw hT) τ (pathKernel hT hd hk h τ)) := by
  refine ⟨{
    law := slabMarksLaw hT hk d
    probability := inferInstance
    sample := hopMark τ
    measurable_sample := slab_mark_meas τ
    stationary := hop_mark_stationary hT hk d τ
    pairs := fun i j ne => hop_mark_pair hT hk d τ i j ne (inside _) (inside _)
      (mono.injective.ne ne)
    current := pathCurrent hd τ
    chord := fun i q => current_chord hd (slabVisit i (τ,q))
    radial := Prod.fst
    measurable_radial := measurable_fst
    radial_marginal := map_radial_marks hT hk d
    marked_radius := fun _ _ => rfl
    separation := fun p => slabSeparation (τ,p.1) p.2
    measurable_separation := slab_sep_meas τ
    measurable_total := slab_cost_meas hT hd τ
    observed_cost := (path_kernel_eq hT hd hk τ).symm
  }⟩

theorem marks_prepared (hT:0<T) (hd:0<d) (hk:0<κ) (h:ℕ) :
    ∀ᵐ τ ∂hopTimes T h, Nonempty (PhysicalCubicHopPreparation (SlabMarks T) CurrentSpace d κ T
      neutralChargeDensity (neutralReferenceLaw hT) τ (pathKernel hT hd hk h τ)) := by
  have a : ∀ᵐ t ∂simplexLaw h,t∈directionalOrderedSet h :=
    Measure.smul_absolutelyContinuous.ae_le (ae_restrict_mem (directionalOrderedSet_open _).measurableSet)
  have m : Measurable (fun t:Fin h→ℝ => T • t) := by fun_prop
  let D := {t:Fin h→ℝ | StrictMono t ∧ ∀ i,t i ∈ Ioo (0:ℝ) T}
  have md : MeasurableSet D := by
    have q : {t:Fin h→ℝ|StrictMono t}=⋂ (i:Fin h),⋂ j∈Ioi i,{t:Fin h→ℝ|t i<t j} := by
      ext t;simp [StrictMono]
    have l : MeasurableSet {t:Fin h→ℝ|StrictMono t} := by
      rw [q];exact MeasurableSet.iInter fun i => MeasurableSet.biInter (Set.to_countable _) fun j _ =>
        measurableSet_lt (measurable_pi_apply i) (measurable_pi_apply j)
    have i : MeasurableSet {t:Fin h→ℝ | ∀ i, t i∈Ioo (0:ℝ) T} := by
      simp_rw [setOf_forall]
      exact MeasurableSet.iInter fun j => measurable_pi_apply j measurableSet_Ioo
    exact l.inter i
  have g : ∀ᵐ t ∂hopTimes T h,t∈D := by
    apply (ae_map_iff m.aemeasurable md).mpr
    filter_upwards [a] with t ht
    obtain ⟨mono,inside⟩ := (directionalOrderedSet_mem_iff t).mp ht
    refine ⟨fun _ _ le => mul_lt_mul_of_pos_left (mono le) hT,?_⟩
    intro i
    exact ⟨mul_pos hT (inside i).1,mul_lt_of_lt_one_right hT (inside i).2⟩
  exact g.mono fun τ h => marks_preparation hT hd hk τ h.1 (fun i => Ioo_subset_Icc_self (h.2 i))

/-- The kernel integrates precisely the signed-current Gaussian and
the integrated Gauss weight. This holds before the time average. -/
theorem path_gaussian_identity (hT:0<T) (hd:0<d) (hk:0<κ) (τ:Fin h→ℝ) (e:ℝ) :
    (∫ q,selectionGaussian (pathCurrent hd τ) (pathGauss d τ) e q ∂slabMarksLaw hT hk d) =
    costTransform (e^2) (pathKernel hT hd hk h τ) := by
  letI := neutral_reference_probability hT
  have nn := (physical_gauss_moments hT.le hd (neutralReferenceLaw hT) (slabMarksLaw hT hk d)
    Prod.fst measurable_fst (map_radial_marks hT hk d) _ (slab_sep_meas τ) 1).1
  exact selection_gaussian_transfer _ _ _ nn (slab_cost_meas hT hd τ)
    (path_kernel_eq hT hd hk τ).symm e

end UV.SeamResummed
