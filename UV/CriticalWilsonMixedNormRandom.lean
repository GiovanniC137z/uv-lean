import UV.CriticalWilsonMixedNormAxis
import UV.CriticalWilsonMixedNormScale
import UV.CriticalWilsonMixedNormCharge

/-! All real moment exponents at least two for one random majorant. The same random variable bounds all sources in the prescribed set. -/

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

include hr r1 hs h1 n k in
theorem y_meas : Measurable (capY D s r σ U K) := by
  obtain ⟨C,_,b⟩ := major_bound D
  apply Finset.measurable_sum
  intro i _
  have a := front_cap D hr r1 hs s (p:=2) (by norm_num) h1 (osAxis i) n k
  exact (b hs h1 le_rfl (front_nn D hr hs s n k) a).meas.ennreal_toReal

include n in
theorem y_moments :
    ∃ C : ℝ, 0<C ∧ ∀ {r σ K p : ℝ}, 0<r → r≤1 → 0<σ → σ≤1 → 0≤K → 2≤p →
      Cap μ₄ p (fun X => ‖capY D s r σ U K X‖ₑ)
        (ENNReal.ofReal (C*√p*scale r σ K/σ^3)) := by
  obtain ⟨C,c,b⟩ := major_bound D
  have sc := scale_pos D s n
  refine ⟨4*(C+1)*scalePrice D s U,by positivity,?_⟩
  intro r σ K p hr r1 hs h1 k hp
  have ep : 1 ≤ p := by linarith
  have m := front_nn D (p:=p) hr hs s n k
  have g (i : Fin 4) : Cap μ₄ p (fun X => ‖capAxis D s r σ U K (osAxis i) X‖ₑ)
      (ENNReal.ofReal (C*frontPrice D s r σ U K p/σ^3)) := by
    simp_rw [Real.enorm_of_nonneg (axis_nn D s _ _ _ _),axis_exact D hr r1 hs s h1]
    exact b hs h1 hp m (front_cap D hr r1 hs s ep h1 _ n k)
  have lo := zero_le_one.trans ep
  have a := four (f:=fun X i => capAxis D s r σ U K (osAxis i) X)
    (c:=C*frontPrice D s r σ U K p/σ^3) (by positivity) g ep
  apply (a.dom (y_meas D hr r1 hs s h1 n k).enorm
    (fun X => enorm_sum_le _ _) lo).upper _ lo
  apply ENNReal.ofReal_le_ofReal
  apply le_trans (b:=4*((C+1)*(scalePrice D s U*√p*scale r σ K)/σ^3))
  · have u : C ≤ C+1 := by linarith
    have l := front_scale D hr r1 hs s ep n k
    gcongr
  · exact le_of_eq (by ring)


end UV.CriticalWilson.MixedNorm
