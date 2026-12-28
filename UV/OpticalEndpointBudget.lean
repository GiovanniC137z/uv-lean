import UV.OpticalEndpointClosed
import UV.OpticalEndpointAngular

/-! Integrate every carrier and photon in a paired graph while the common history is fixed. Rules are uniform in all auxiliary chord parameters. -/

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
    {n : ℕ} {l r : List (Fin n)} {ν : Measure Y} [SFinite ν]

abbrev carriers (n : ℕ) (ν : Measure Y) := (tuples beamLaw n).prod ν

omit [SFinite ν] in
theorem paired_cost {F : M.Base X n × Y→ℂ} (h : M.Diagram l r ν F)
    (u : exactList l) (v : exactList r) :
    ∃ P : Power, ∀ p : M.Path,M.inside p→∀ x : X,
      (∫⁻ q,‖F ((p,x,q.1),q.2)‖ₑ ∂carriers n ν)≤M.pay P p := by
  obtain ⟨_,Q,b⟩:=h
  refine ⟨(Power.const 2 (by norm_num)).times (Q.times (M.lineCost.raise n)),?_⟩
  intro p hp x
  rw [pay_times,pay_times,pay_const,pay_raise,ENNReal.ofReal_ofNat]
  exact (b p hp x).close u v

def major (v w : RadialL2) (C : ℝ) (p : M.Path) :=
  ratio v (p.val 0)*exp (C*M.B p)*ratio w (p.val M.T)
theorem major_nn (v w : RadialL2) (C : ℝ) (p : M.Path) : 0≤M.major v w C p :=
  mul_nonneg (mul_nonneg (ratio_nn _ _) (exp_nonneg _)) (ratio_nn _ _)

theorem reserve (M : Model) (P : Power) (C : ℝ) :
    ∃ D : ℝ,0≤D ∧ ∀ v w : RadialL2,
      (∫⁻ p,ENNReal.ofReal (M.major v w C p)*M.pay P p ∂M.law)≤
        ENNReal.ofReal (‖v‖*(D*‖w‖)) := by
  obtain ⟨D,d,b⟩:=polynomial_moments M.E.cost M.ht P.n C
  refine ⟨P.c*D,mul_nonneg P.nn d.le,?_⟩
  intro v w
  let f:=volumePay M.E.cost P.n C v w (T:=M.T)
  have e (p : M.Path) : ENNReal.ofReal (M.major v w C p)*M.pay P p=ENNReal.ofReal (P.c*f p) := by
    rw [pay,←ENNReal.ofReal_mul (M.major_nn _ _ _ _)]
    unfold f volumePay major price size
    rw [if_pos rfl,show M.B p=occupy M.E.cost p from rfl]
    congr 1
    ring
  have a (p : M.Path) : 0≤f p :=
    mul_nonneg (mul_nonneg (ratio_nn _ _) (mul_nonneg (pow_nonneg (M.size_nn p) _)
      (exp_nonneg _))) (ratio_nn _ _)
  obtain ⟨i,q⟩:=b v w
  rw [lintegral_congr e,←ofReal_integral_eq_lintegral_ofReal (i.const_mul P.c)
    (ae_of_all _ fun p=>mul_nonneg P.nn (a p)),integral_const_mul]
  exact ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left q P.nn).trans_eq (by ring))

structure Phase (X : Type) [MeasurableSpace X] where
  value : M.Path × X→ℝ→ℂ
  m : Measurable (Function.uncurry value)
  c : ∀ q,Continuous (value q)
  unit : ∀ q t,‖value q t‖=1

def constantPhase (X : Type) [MeasurableSpace X] : M.Phase X where
  value _ _:=1
  m:=measurable_const
  c _:=continuous_const
  unit _ _:=norm_one

def weight (N : ℕ) (φ : M.Phase X) (v w : RadialL2) (j : ℤ) (q : M.Path × X) :=
  M.external v w j q.1*M.relative N q.1 (φ.value q)

theorem weight_m (N : ℕ) (φ : M.Phase X) (v w : RadialL2) (j : ℤ) :
    Measurable (M.weight N φ v w j) :=
  ((M.external_m v w j).comp measurable_fst).mul
    (M.relative_m N (φ:=φ.value) measurable_fst φ.m φ.c φ.unit)

theorem weight_bound (N : ℕ) :
    ∃ C : ℝ,0≤C ∧ ∀ φ : M.Phase X,∀ v w : RadialL2,∀ j : ℤ,∀ p : M.Path,
      M.inside p→∀ x : X, ‖M.weight N φ v w j (p,x)‖ ≤ M.major v w C p := by
  obtain ⟨C,h,q⟩:=M.determinant_band N
  refine ⟨C,h,?_⟩
  intro φ v w j p hp x
  unfold weight relative
  simp only [if_pos hp,norm_mul]
  have b:=(q p hp (φ.value (p,x)) (φ.c _) (φ.unit _)).2
  exact (mul_le_mul (M.external_bound v w j p) b (norm_nonneg _)
    (mul_nonneg (ratio_nn _ _) (ratio_nn _ _))).trans_eq (by unfold major;ring)

end Model

end UV.OpticalMoment
