import UV.CriticalWilsonMixedNormShift
import UV.CriticalWilsonFract

/-! Continuous families of smooth periodic shifts on compact parameter sets have a common global bound on the fields and their first derivatives. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace RealInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.CriticalWilson.MixedNorm

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.HeatLinkMarks UV.RelativeSoft UV.BoundedHop
open UV.WilsonCharge ProbabilityTheory
open UV.HeatLinkMaxwell UV.ContinueCurvatureGaussian UV.ResumeCurvatureRawBounds
open UV.NextCurvatureLaw UV.HeatLinkGround UV.ContinueCurvatureModes UV.ResumeCurvatureRawIdentity
open UV.RelativeSoft.FlatPhoton
open scoped NNReal
local notation "V" => OSFourSpace
local notation "μ₄" => commonGaussian 4
variable (D : ChordFrame)

theorem compact_bounds {T : Type} [TopologicalSpace T] {S : Set T} (h : IsCompact S)
    (G : T → V → V) (a : ∀ t ∈ S, ContDiff ℝ ∞ (G t))
    (b : ∀ t ∈ S, LatticePeriodic D.basis (G t))
    (c : ContinuousOn (Function.uncurry G) (S ×ˢ (univ : Set V)))
    (d : ContinuousOn (fun p : T × V => fderiv ℝ (G p.1) p.2) (S ×ˢ (univ : Set V))) :
    ∃ U : ℝ, 0 ≤ U ∧ ∀ t ∈ S, ShiftBound (G t) U := by
  have h' := h.prod (ZSpan.fundamentalDomain_isBounded D.basis).isCompact_closure
  obtain ⟨U,up⟩ := h'.exists_bound_of_continuousOn
    (c.mono (prod_mono (Subset.refl _) (subset_univ _)))
  obtain ⟨W,w⟩ := h'.exists_bound_of_continuousOn
    (d.mono (prod_mono (Subset.refl _) (subset_univ _)))
  refine ⟨max 0 (max U W),le_max_left ..,fun t ht => ⟨a t ht,fun x => ?_,fun x => ?_⟩⟩
  · have j := b t ht (ZSpan.floor D.basis x) (ZSpan.fract D.basis x)
    rw [ZSpan.fract_apply,add_sub_cancel] at j
    rw [j]
    exact (up (t,ZSpan.fract D.basis x) ⟨ht,subset_closure
      (ZSpan.fract_mem_fundamentalDomain D.basis x)⟩).trans ((le_max_left ..).trans (le_max_right ..))
  · have j := periodic_derivative (b t ht) (a t ht)
      (ZSpan.floor D.basis x) (ZSpan.fract D.basis x)
    rw [ZSpan.fract_apply,add_sub_cancel] at j
    rw [j]
    exact (w (t,ZSpan.fract D.basis x) ⟨ht,subset_closure
      (ZSpan.fract_mem_fundamentalDomain D.basis x)⟩).trans ((le_max_right ..).trans (le_max_right ..))

theorem uniform {A : V → V} (a : ContDiff ℝ ∞ A) (b : LatticePeriodic D.basis A) :
    ∃ U, ShiftBound A U := by
  obtain ⟨U,_,k⟩ := compact_bounds D (S:=({()} : Set Unit)) isCompact_singleton
    (fun _ => A) (fun _ _ => a) (fun _ _ => b)
    (a.continuous.comp continuous_snd).continuousOn
    ((a.continuous_fderiv (by simp)).comp continuous_snd).continuousOn
  exact ⟨U,k () rfl⟩


end UV.CriticalWilson.MixedNorm
