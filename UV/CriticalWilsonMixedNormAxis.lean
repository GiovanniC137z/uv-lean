import UV.CriticalWilsonMixedNormCover

/-! Finiteness at each sample permits a real-valued common majorant. No exceptional set is chosen separately for individual charges or backgrounds. -/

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

theorem solid_finite {f : Sample → V → V → ℝ≥0∞}
    (a : ∃ L : ℝ≥0∞, L ≠ ⊤ ∧ ∀ x z, f X x z ≤ ENNReal.ofReal (shell σ z)*L)
    (hs : 0<σ) (h1 : σ ≤ 1) : solid D f X ≠ ⊤ := by
  obtain ⟨L,l,h⟩ := a
  obtain ⟨C,_,b⟩ := coat_sup D.basis
  have one (x y : V) : spread D f X x y ≤ ENNReal.ofReal (C/σ^5)*L := by
    refine le_trans ?_ (mul_le_mul_right' (b hs h1 (y-x)) L)
    rw [coat,←ENNReal.tsum_mul_right]
    exact ENNReal.tsum_le_tsum (fun _ => h x _)
  apply ne_top_of_le_ne_top (b:=(ENNReal.ofReal (C/σ^5)*L)^2*cellVolume D.basis univ*
    cellVolume D.basis univ)
  · exact ENNReal.mul_ne_top (ENNReal.mul_ne_top
      (ENNReal.pow_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top l))
      (measure_ne_top _ _)) (measure_ne_top _ _)
  rw [←lintegral_const]
  apply lintegral_mono
  intro x
  dsimp only
  rw [←lintegral_const]
  exact lintegral_mono (fun y => pow_le_pow_left' (one x y) _)

def capAxis (D : ChordFrame) (s r σ U K : ℝ) (u : UnitVector V) (X : Sample) :=
  (major D (front D s r σ U K u) X).toReal

theorem axis_nn (U K : ℝ) : 0 ≤ capAxis D s r σ U K u X := ENNReal.toReal_nonneg

include hr r1 hs h1 in
theorem axis_exact (U K : ℝ) : ENNReal.ofReal (capAxis D s r σ U K u X) =
    major D (front D s r σ U K u) X := by
  rw [capAxis,ENNReal.ofReal_toReal]
  exact ENNReal.rpow_ne_top_of_nonneg (by norm_num)
    (ENNReal.mul_ne_top (by norm_num) (solid_finite D X
      (front_bdd D hr r1 hs s h1 u X U K) hs h1))

def capY (D : ChordFrame) (s r σ U K : ℝ) (X : Sample) :=
  ∑ i, capAxis D s r σ U K (osAxis i) X

theorem y_nn (U K : ℝ) : 0 ≤ capY D s r σ U K X :=
  Finset.sum_nonneg (fun _ _ => ENNReal.toReal_nonneg)


end UV.CriticalWilson.MixedNorm
