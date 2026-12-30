import UV.CriticalWilsonMixedNormQuotient
import UV.CriticalWilsonMixedNormRandom

/-! The squared L² norm of the differentiated input endpoint, including the four real coordinate directions and both spin indices. -/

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
variable (D : ChordFrame) {r σ : ℝ} (hr : 0<r) (r1 : r≤1) (hs : 0<σ) (s : ℝ)
variable {p : ℝ} (hp : 1 ≤ p)
variable (h1 : σ≤1) (u : UnitVector V) (x z : V)
open UV.RelativeSoft.Chord
variable (X : Sample) {A : V → V} {U : ℝ}
variable {K : ℝ} (n : 0 ≤ U) (k : 0 ≤ K)

open private pair_integral from UV.CriticalWilsonSpin

def gradientSquare (D : ChordFrame) (σ e : ℝ) (A : V → V) :=
  ∑ i : Fin 4, axisSquare D σ e A i

theorem axis_cost {f : Sample → V → V → ℝ≥0∞} {E : SpinPoint → SpinPoint → ℂ}
    (j : Measurable fun b : Sample × V × V => spread D f b.1 b.2.1 b.2.2)
    (c : ∀ x y : SpinPoint, ‖E x y‖ₑ ≤ spread D f X x.1 y.1) :
    (∫⁻ a : SpinPoint × SpinPoint, ‖E a.1 a.2‖ₑ^2
      ∂(spinVolume D.basis).prod (spinVolume D.basis)) ≤ (major D f X)^2 := by
  have m : Measurable (fun q : SpinPoint × SpinPoint => spread D f X q.1.1 q.2.1) :=
    j.comp (measurable_const.prodMk ((measurable_fst.comp measurable_fst).prodMk
      (measurable_fst.comp measurable_snd)))
  rw [major_sq]
  apply (lintegral_mono (μ:=(spinVolume D.basis).prod (spinVolume D.basis))
    (fun q => pow_le_pow_left' (c q.1 q.2) 2)).trans_eq
  rw [pair_integral D.basis (m.pow_const 2),solid]
  rw [←lintegral_const_mul' _ _ (by finiteness)]
  apply lintegral_congr
  intro x
  dsimp only
  rw [←lintegral_const_mul' _ _ (by finiteness)]
  apply lintegral_congr
  intro y
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
  ring

include hr r1 hs h1 in
theorem axis_bound {e : ℝ} (he : |e| ≤ K) (a : ShiftBound A U) (i : Fin 4) :
    axisSquare D σ e (field D s r X + A) i ≤
      ENNReal.ofReal (capAxis D s r σ U K (osAxis i) X)^2 := by
  let f := front D s r σ U K (osAxis i)
  have j := (front_cap D hr r1 hs s (p:=1) le_rfl h1 (osAxis i) a.nn
    ((abs_nonneg e).trans he)).periodic D
  have c (x y : SpinPoint) :
      ‖axisDerivative D.basis σ e (field D s r X + A) i x y‖ₑ ≤ spread D f X x.1 y.1 := by
    apply enorm_tsum_le_tsum_enorm.trans
    exact ENNReal.tsum_le_tsum (fun w =>
      front_cover D hr r1 hs s h1 (osAxis i) x.1 ((w:V)+(y.1-x.1)) X he a x.2 y.2)
  rw [axis_exact D hr r1 hs s h1]
  exact axis_cost D X (E:=axisDerivative D.basis σ e (field D s r X + A) i) j c

include hr r1 hs h1 in
theorem gradient (U K : ℝ) {e : ℝ} (he : |e| ≤ K) (a : ShiftBound A U) :
    gradientSquare D σ e (field D s r X + A) ≤ ENNReal.ofReal (capY D s r σ U K X)^2 := by
  apply (Finset.sum_le_sum (s:=Finset.univ)
    (fun i _ => axis_bound D hr r1 hs s h1 X he a i)).trans
  simp_rw [← ENNReal.ofReal_pow (axis_nn _ _ _ _ _ _)]
  rw [←ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _),
    ← ENNReal.ofReal_pow (y_nn _ _ _ _ _)]
  exact ENNReal.ofReal_le_ofReal (Finset.sum_sq_le_sq_sum_of_nonneg
    (fun _ _ => axis_nn _ _ _ _ _ _))


end UV.CriticalWilson.MixedNorm
