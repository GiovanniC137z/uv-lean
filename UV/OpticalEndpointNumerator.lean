import UV.OpticalEndpointBudget

/-! Joint measure of a single graph. There is no truncation in any photon or matter frequency. The finite auxiliary measure includes every integration over chord parameters. -/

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

abbrev Input (X Y : Type) (n : ℕ) := M.Path × X × Modes4 n × Y
abbrev ensemble (n : ℕ) (μ : Measure X) (ν : Measure Y) :=
  M.law.prod (μ.prod (carriers n ν))

def integrand (A : M.Path × X→ℂ) (F : M.Base X n × Y→ℂ) (q : M.Input X Y n) :=
  A (q.1,q.2.1) * F ((q.1,q.2.1,q.2.2.1),q.2.2.2)

theorem integrand_m {F : M.Base X n × Y→ℂ} {A : M.Path × X→ℂ}
    (a : Measurable A) (b : Measurable F) :
    Measurable (M.integrand A F) :=
  (a.comp (measurable_fst.prodMk measurable_snd.fst)).mul (b.comp
    ((measurable_fst.prodMk (measurable_snd.fst.prodMk measurable_snd.snd.fst)).prodMk
      measurable_snd.snd.snd))

theorem charged_cost {F : M.Base X n × Y→ℂ} (h : M.Diagram l r ν F)
    (u : exactList l) (v : exactList r) :
    ∃ P : Power,∀ A : M.Path × X→ℂ,∀ p : M.Path,M.inside p→∀ x : X,
      (∫⁻ q,‖M.integrand A F (p,x,q)‖ₑ ∂carriers n ν)≤‖A (p,x)‖ₑ*M.pay P p := by
  obtain ⟨P,b⟩:=M.paired_cost h u v
  refine ⟨P,?_⟩
  intro A p hp x
  simp only [integrand,enorm_mul]
  rw [lintegral_const_mul' _ _ enorm_ne_top]
  exact mul_le_mul' le_rfl (b p hp x)

theorem integrated (M : Model) {F : M.Base X n × Y→ℂ} (h : M.Diagram l r ν F)
    (u : exactList l) (z : exactList r) (μ : Measure X) [IsFiniteMeasure μ] (N : ℕ) :
    ∃ D : ℝ,0≤D ∧ ∀ φ : M.Phase X,∀ v w : RadialL2,∀ j : ℤ,
      (∫⁻ q,‖M.integrand (M.weight N φ v w j) F q‖ₑ ∂M.ensemble n μ ν)≤
        ENNReal.ofReal (‖v‖*(D*‖w‖)) := by
  obtain ⟨P,b⟩:=M.charged_cost h u z
  obtain ⟨C,_,c⟩:=M.weight_bound (X:=X) N
  obtain ⟨D,e,d⟩:=M.reserve P C
  refine ⟨μ.real univ*D,mul_nonneg measureReal_nonneg e,?_⟩
  intro φ v w j
  let A:=M.weight N φ v w j
  refine (lintegral_prod_le _).trans ?_
  calc
    _ ≤ ∫⁻ p,(ENNReal.ofReal (M.major v w C p)*M.pay P p)*μ univ ∂M.law := by
      apply lintegral_mono_ae
      filter_upwards [M.good] with p hp
      refine (lintegral_prod_le _).trans ?_
      rw [←lintegral_const]
      apply lintegral_mono
      intro x
      refine (b A p hp x).trans (mul_le_mul' ?_ le_rfl)
      rw [←ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (c φ v w j p hp x)
    _ ≤ _ := by
      rw [lintegral_mul_const' _ _ (measure_ne_top μ univ)]
      refine (mul_le_mul' (d v w) le_rfl).trans_eq ?_
      rw [← ENNReal.ofReal_toReal (measure_ne_top μ univ),← ENNReal.ofReal_mul (by positivity)]
      unfold Measure.real
      congr 1
      ring

end Model

end UV.OpticalMoment
