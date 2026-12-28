import UV.OpticalEndpointHopIntegrate
import UV.OpticalEndpointHopTilt

/-! The mixed-cut estimate is joint in all retained variables. Its charged free ground specialization uses the actual reversible law rather than estimates postulated for that law. -/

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
variable (M : Model false)
open Hopping
open Gap
variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {n : ℕ} {l r : List (Fin n)} {ν : Measure Y}

theorem wide_if {F : M.Base X n × Y→ℂ} (h : M.Wide l r ν F)
    (u : exactList l) (z : exactList r) (μ : Measure X) [IsFiniteMeasure μ]
    (A D:ℝ) {ε:ℝ} (he:0<ε) :
    ∃ L:ℝ,0≤L ∧ ∀ v w:RadialL2,∀ V:M.Path × X→ℂ, Measurable V →
      (∀ p:M.Path,M.inside p → ∀ x:X,‖V (p,x)‖≤
        M.radialMajor (endpoint v) (endpoint w) A D ε p) →
      Integrable (M.integrand V F) (M.ensemble n μ ν) ∧
      (∫ q,‖M.integrand V F q‖ ∂M.ensemble n μ ν)≤‖v‖*(L*‖w‖) := by
  obtain ⟨P,t,b⟩:=M.wide_cost h u z
  obtain ⟨L,e,d⟩:=M.controlled_radial t A D he
  refine ⟨μ.real univ*L,mul_nonneg measureReal_nonneg e,?_⟩
  intro v w V m c
  have a : (∫⁻ q,‖M.integrand V F q‖ₑ ∂M.ensemble n μ ν)≤
      ENNReal.ofReal (‖v‖*(μ.real univ*L*‖w‖)) := by
    refine (lintegral_prod_le _).trans ?_
    calc
      _ ≤ ∫⁻ p,(ENNReal.ofReal (M.radialMajor (endpoint v) (endpoint w) A D ε p)*
          ENNReal.ofReal (P p))*μ univ ∂M.law := by
        apply lintegral_mono_ae
        filter_upwards [M.good,Gap.finite_ae M.ht] with p hp gp
        refine (lintegral_prod_le _).trans ?_
        rw [←lintegral_const]
        apply lintegral_mono
        intro x
        refine (b V p hp gp x).trans (mul_le_mul' ?_ le_rfl)
        rw [←ofReal_norm]
        exact ENNReal.ofReal_le_ofReal (c p hp x)
      _ ≤ _ := by
        rw [lintegral_mul_const' _ _ (measure_ne_top μ univ)]
        refine (mul_le_mul' (d v w) le_rfl).trans_eq ?_
        rw [← ENNReal.ofReal_toReal (measure_ne_top μ univ),← ENNReal.ofReal_mul (by positivity)]
        unfold Measure.real
        congr 1;ring
  have i : Integrable (M.integrand V F) (M.ensemble n μ ν) :=
    ⟨(M.integrand_m m h.1).aestronglyMeasurable,a.trans_lt ENNReal.ofReal_lt_top⟩
  rw [←ofReal_integral_norm_eq_lintegral_enorm i,ENNReal.ofReal_le_ofReal_iff (by positivity)] at a
  exact ⟨i,a⟩

theorem wide_nonzero {F : M.Base X n × Y→ℂ} (h : M.Wide l r ν F)
    (u : exactList l) (z : exactList r) (μ : Measure X) [IsFiniteMeasure μ] (N : ℕ) :
    ∃ D : ℝ,0≤D ∧ ∀ φ : M.Phase X,∀ v w : RadialL2,∀ j : ℤ,j≠0 →
      Integrable (M.integrand (M.weight N φ v w j) F) (M.ensemble n μ ν) ∧
      (∫ q,‖M.integrand (M.weight N φ v w j) F q‖ ∂M.ensemble n μ ν)≤‖v‖*(D*‖w‖) := by
  obtain ⟨C,_,b⟩:=M.nonzero_weight (X:=X) N
  obtain ⟨D,e,a⟩:=M.wide_if h u z μ C 0 zero_lt_one
  exact ⟨D,e,fun φ v w j hj=>a v w _ (M.weight_m ..) (b φ v w j hj)⟩

open ProbabilityTheory RadialCut
variable {j:Gap.Sector} {a:Free j} (f:Hopping.Profile a)

theorem ground_joint [SFinite ν] {F : M.Base X n × Y→ℂ} (d : M.Wide l r ν F)
    (u : exactList l) (z : exactList r) (μ : Measure X) [IsFiniteMeasure μ]
    (N:ℕ) (φ:M.Phase X) :
    Integrable (M.integrand (M.attached N φ) F)
      ((f.charged M.ht).prod (μ.prod (carriers n ν))) := by
  obtain ⟨_,_,h⟩:=M.wide_nonzero d u z μ N
  rw [Hopping.Profile.charged,prod_withDensity_left (f.density_m M.ht).ennreal_ofReal,
    integrable_withDensity_iff_integrable_smul'
      (show Measurable (fun z:M.Input X Y n=>ENNReal.ofReal (f.density z.1))
        from (f.density_m M.ht).ennreal_ofReal.comp measurable_fst)
      (ae_of_all _ fun _=>ENNReal.ofReal_lt_top)]
  apply ((h φ a.v a.v j.val j.property).1.const_mul (exp (a.e*M.T):ℂ)).congr
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (M.external_density f)] with q e
  rw [ENNReal.toReal_ofReal (f.density_nn M.ht _),Complex.real_smul,e]
  unfold integrand attached weight
  ring

end Model

end UV.OpticalMoment
