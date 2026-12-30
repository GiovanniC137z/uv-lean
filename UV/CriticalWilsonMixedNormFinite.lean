import UV.CriticalWilsonMixedNormLine

/-! Pointwise finiteness of the random envelope, proved separately from its sharper probabilistic rate. A coarse pathwise bound suffices here. -/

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

include hr in
theorem ray_upper :
    ray D s r X x z ≤ ENNReal.ofReal (baseField D hr s X).M := by
  apply (lintegral_mono (μ:=volume.restrict (Ioc (0:ℝ) 1)) (g:=fun _ =>
    ENNReal.ofReal (baseField D hr s X).M) (f:=fun t => ‖field D s r X (x+t • z)‖ₑ)
    (fun t => ?_)).trans_eq
  · simp
  dsimp only
  rw [←ofReal_norm_eq_enorm]
  exact ENNReal.ofReal_le_ofReal ((baseField D hr s X).hb _)

include hr hs h1 in
theorem weighted_upper {R : ℝ} (a : Coarse (field D s r X) R) (j : Fin 4) :
    ENNReal.ofReal (√(σ/r^3))*‖normalizedBend D s r σ u X x z j‖ₑ ≤ ENNReal.ofReal R := by
  rw [←ofReal_norm_eq_enorm,←ENNReal.ofReal_mul (sqrt_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  have g := gauge_pos hr hs z
  rw [normalizedBend,norm_mul,Real.norm_of_nonneg (by positivity : 0 ≤ ‖z‖ / gauge r σ z),
    Real.norm_eq_abs,←mul_assoc]
  apply (mul_le_of_le_one_left (abs_nonneg _) _).trans (bend_le a x z u j)
  rw [←mul_div_assoc,div_le_iff₀ g,one_mul,gauge]
  exact mul_le_mul_of_nonneg_left (norm_le_grow z hs h1) (sqrt_nonneg _)

include hr r1 hs h1 in
theorem variation_bdd (U : ℝ) :
    ∃ W : ℝ≥0∞, W ≠ ⊤ ∧ ∀ x z, variation D s r σ U u X x z ≤ W := by
  have a := physical_coarse D s ⟨r,hr,r1⟩ X
  let R := errorCost D s * chordSize X/r^12
  refine ⟨ENNReal.ofReal (baseField D hr s X).M +
      (∑ _ : Fin 4, ENNReal.ofReal R) + ENNReal.ofReal (2*U),by simp;constructor <;> finiteness,?_⟩
  intro x z
  rw [variation,Finset.mul_sum]
  exact add_le_add (add_le_add (ray_upper D hr s x z X)
    (Finset.sum_le_sum (fun j _ => weighted_upper D hr hs s h1 u x z X a j))) le_rfl


end UV.CriticalWilson.MixedNorm
