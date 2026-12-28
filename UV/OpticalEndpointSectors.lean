import UV.OpticalEndpointNumerator

/-! Uniform estimates for each conserved integer, then joint absolute integrability with counting measure in the angular variable, including zero. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.SectorPlane UV.NeutralTipPair UV.MovingChargedDepth

open Product
namespace Model
variable {cal : Bool} (M : Model cal)
variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {n : ℕ} {l r : List (Fin n)} {ν : Measure Y}

theorem one_channel (M : Model) {F : M.Base X n × Y→ℂ} (h : M.Diagram l r ν F)
    (u : exactList l) (z : exactList r) (μ : Measure X) [IsFiniteMeasure μ] (N : ℕ) :
    ∃ D : ℝ,0≤D ∧ ∀ φ : M.Phase X,∀ v w : RadialL2,∀ j : ℤ,
      Integrable (M.integrand (M.weight N φ v w j) F) (M.ensemble n μ ν) ∧
      (∫ q,‖M.integrand (M.weight N φ v w j) F q‖ ∂M.ensemble n μ ν)≤‖v‖*(D*‖w‖) := by
  obtain ⟨D,e,b⟩:=M.integrated h u z μ N
  refine ⟨D,e,?_⟩
  intro φ v w j
  have i : Integrable (M.integrand (M.weight N φ v w j) F) (M.ensemble n μ ν) :=
    ⟨(M.integrand_m (M.weight_m _ _ _ _ _) h.1).aestronglyMeasurable,
      (b φ v w j).trans_lt ENNReal.ofReal_lt_top⟩
  have a:=b φ v w j
  rw [←ofReal_integral_norm_eq_lintegral_enorm i,ENNReal.ofReal_le_ofReal_iff (by positivity)] at a
  exact ⟨i,a⟩

abbrev angularInput (X Y : Type) (n : ℕ) := ℤ × M.Input X Y n
abbrev fullLaw (n : ℕ) (μ : Measure X) (ν : Measure Y) :=
  (Measure.count : Measure ℤ).prod (M.ensemble n μ ν)

def superposition (N : ℕ) (φ : M.Phase X) (v w : ℤ→RadialL2)
    (F : M.Base X n × Y→ℂ) (q : M.angularInput X Y n) :=
  M.integrand (M.weight N φ (v q.1) (w q.1) q.1) F q.2

def packet (v : ℤ→RadialL2) := Summable (fun j=>‖v j‖^2)

theorem all_channels (M : Model) [SFinite ν] {F : M.Base X n × Y→ℂ} (h : M.Diagram l r ν F)
    (u : exactList l) (z : exactList r) (μ : Measure X) [IsFiniteMeasure μ]
    (N : ℕ) (φ : M.Phase X) {v w : ℤ→RadialL2} (f : packet v) (g : packet w) :
    Integrable (M.superposition N φ v w F) (M.fullLaw n μ ν) := by
  letI : IsProbabilityMeasure M.law := neutral_continuous_radial_probability M.ht
  have m : Measurable (M.superposition N φ v w F) := by
    apply measurable_from_prod_countable_right
    intro j
    exact M.integrand_m (M.weight_m N φ (v j) (w j) j) h.1
  obtain ⟨D,e,b⟩:=M.one_channel h u z μ N
  refine (integrable_prod_iff m.aestronglyMeasurable).mpr
    ⟨ae_of_all _ fun j=>(b φ (v j) (w j) j).1,integrable_count_iff.mpr ?_⟩
  refine Summable.of_nonneg_of_le (fun _=>norm_nonneg _) ?_ ((f.add g).mul_left D)
  intro j
  rw [Real.norm_of_nonneg (integral_nonneg fun _=>norm_nonneg _)]
  refine (b φ (v j) (w j) j).2.trans ?_
  have k : ‖v j‖*‖w j‖≤‖v j‖^2+‖w j‖^2 := by nlinarith [sq_nonneg (‖v j‖-‖w j‖)]
  exact (show ‖v j‖*(D*‖w j‖)=D*(‖v j‖*‖w j‖) by ring).trans_le
    (mul_le_mul_of_nonneg_left k e)

end Model

end UV.OpticalMoment
