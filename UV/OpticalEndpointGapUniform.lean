import UV.OpticalEndpointGapRadial
import UV.OpticalEndpointSectors

/-! Pay the determinant and endpoint insertions before summing the graph. The same constant applies to both signs and every magnitude of the conserved nonzero integer. -/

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
open Gap
variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {n : ℕ} {l r : List (Fin n)} {ν : Measure Y}

theorem sector_gap {j:ℤ} (h:j≠0) : 1≤(j:ℝ)^2 := by
  have s:0<j^2:=sq_pos_of_ne_zero h
  have a:1≤j^2:=by omega
  exact_mod_cast a

theorem sector_control {j:ℤ} (hj:j≠0) (p:M.Path) :
    M.angular j p ≤ exp (-M.clock p M.T) := by
  apply exp_le_exp.mpr
  exact neg_le_neg ((le_mul_of_one_le_left (M.clock_pos _) (sector_gap hj)).trans
    (le_add_of_nonneg_left (mul_nonneg (sq_nonneg _) M.ht.le)))

theorem nonzero_weight (N:ℕ) :
    ∃ C:ℝ,0≤C ∧ ∀ φ:M.Phase X,∀ v w:RadialL2,∀ j:ℤ,j≠0 → ∀ p:M.Path,
      M.inside p → ∀ x:X, ‖M.weight N φ v w j (p,x)‖ ≤
        M.radialMajor (endpoint v) (endpoint w) C 0 1 p := by
  obtain ⟨C,h,q⟩:=M.determinant_band N
  refine ⟨C,h,fun φ v w j hj p hp x=>?_⟩
  unfold weight relative external
  simp only [if_pos hp,norm_mul,Complex.norm_conj,read_norm,Complex.norm_real,
    Real.norm_of_nonneg (M.angular_bound j p).1.le]
  have b:=(q p hp (φ.value (p,x)) (φ.c _) (φ.unit _)).2
  have f:=ratio_nn v (p.val 0)
  have g:=ratio_nn w (p.val M.T)
  refine (mul_le_mul (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (M.sector_control hj p) f) g) b (norm_nonneg _)
    (by positivity)).trans_eq ?_
  change _=ratio v (p.val 0)*ratio w (p.val M.T)*exp (M.ledger C 0 1 p)
  rw [ledger,zero_mul,add_zero,one_mul,sub_eq_add_neg,exp_add]
  ring

theorem joint_if {F : M.Base X n × Y→ℂ} (h : M.Diagram l r ν F)
    (u : exactList l) (z : exactList r) (μ : Measure X) [IsFiniteMeasure μ]
    (A D:ℝ) {ε:ℝ} (he:0<ε) :
    ∃ L:ℝ,0≤L ∧ ∀ v w:RadialL2,∀ V:M.Path × X→ℂ, Measurable V →
      (∀ p:M.Path,M.inside p → ∀ x:X,‖V (p,x)‖≤
        M.radialMajor (endpoint v) (endpoint w) A D ε p) →
      Integrable (M.integrand V F) (M.ensemble n μ ν) ∧
      (∫ q,‖M.integrand V F q‖ ∂M.ensemble n μ ν)≤‖v‖*(L*‖w‖) := by
  obtain ⟨P,b⟩:=M.charged_cost h u z
  obtain ⟨L,e,d⟩:=M.arbitrary_radial P A D he
  refine ⟨μ.real univ*L,mul_nonneg measureReal_nonneg e,?_⟩
  intro v w V m c
  have a : (∫⁻ q,‖M.integrand V F q‖ₑ ∂M.ensemble n μ ν)≤
      ENNReal.ofReal (‖v‖*(μ.real univ*L*‖w‖)) := by
    refine (lintegral_prod_le _).trans ?_
    calc
      _ ≤ ∫⁻ p,(ENNReal.ofReal (M.radialMajor (endpoint v) (endpoint w) A D ε p)*
          M.pay P p)*μ univ ∂M.law := by
        apply lintegral_mono_ae
        filter_upwards [M.good] with p hp
        refine (lintegral_prod_le _).trans ?_
        rw [←lintegral_const]
        apply lintegral_mono
        intro x
        refine (b V p hp x).trans (mul_le_mul' ?_ le_rfl)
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

theorem joint_nonzero {F : M.Base X n × Y→ℂ} (h : M.Diagram l r ν F)
    (u : exactList l) (z : exactList r) (μ : Measure X) [IsFiniteMeasure μ] (N : ℕ) :
    ∃ D : ℝ,0≤D ∧ ∀ φ : M.Phase X,∀ v w : RadialL2,∀ j : ℤ,j≠0 →
      Integrable (M.integrand (M.weight N φ v w j) F) (M.ensemble n μ ν) ∧
      (∫ q,‖M.integrand (M.weight N φ v w j) F q‖ ∂M.ensemble n μ ν)≤‖v‖*(D*‖w‖) := by
  obtain ⟨C,_,b⟩:=M.nonzero_weight (X:=X) N
  obtain ⟨D,e,a⟩:=M.joint_if h u z μ C 0 zero_lt_one
  exact ⟨D,e,fun φ v w j hj=>a v w _ (M.weight_m ..) (b φ v w j hj)⟩

end Model

end UV.OpticalMoment
