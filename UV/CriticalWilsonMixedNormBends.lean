import UV.CriticalWilsonMixedNormVector
import UV.CriticalWilsonEndpoint

/-! The normalized bending variables are jointly measurable and have square-root moment bounds, uniformly in the position, displacement and direction. -/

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

def normalizedBend (D : ChordFrame) (s r σ : ℝ) (u : UnitVector V)
    (X : Sample) (x z : V) (j : Fin 4) :=
  ‖z‖ / gauge r σ z * bend (field D s r X) x z u j

include hr hs in
theorem continuous_bend (X : Sample) (j : Fin 4) :
    Continuous fun p : V × V => normalizedBend D s r σ u X p.1 p.2 j := by
  have t := (FlatPhoton.smooth D s hr X).continuous_fderiv (by simp)
  have b : Continuous (fun p : V × V => bend (field D s r X) p.1 p.2 u j) := by
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    simp only [Function.uncurry_def]
    have c : Continuous (fun a : (V × V) × ℝ =>
        fderiv ℝ (field D s r X) (a.1.1+a.2 • a.1.2)) :=
      t.comp (show Continuous (fun a : (V × V) × ℝ => a.1.1+a.2 • a.1.2) by fun_prop)
    exact continuous_snd.mul ((PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) j).comp
      (c.clm_apply continuous_const))
  have g : Continuous (fun p : V × V => gauge r σ p.2) := by
    unfold gauge grow
    fun_prop
  exact ((continuous_snd.norm.div g (fun p => (gauge_pos hr hs p.2).ne')).mul b)

theorem measured_space {X : Type} [MeasurableSpace X] (g : X → V → V → ℝ)
    (h : ∀ X, Continuous (fun a : V × V => g X a.1 a.2))
    (m : ∀ x z, Measurable (fun X => g X x z)) :
    Measurable (fun a : X × V × V => g a.1 a.2.1 a.2.2) :=
  (measurable_uncurry_of_continuous_of_measurable
    (u:=fun (a : V × V) X => g X a.1 a.2) h (fun a => m a.1 a.2)).comp measurable_swap

include hr r1 hs h1 in
theorem measurable_bend (j : Fin 4) :
    Measurable fun p : Sample × V × V => normalizedBend D s r σ u p.1 p.2.1 p.2.2 j := by
  exact measured_space (fun X x z => normalizedBend D s r σ u X x z j)
    (fun X => continuous_bend D hr hs s u X j)
    (fun x z => (chord_normal D hr r1 s j x z u hs h1).meas)

include hr r1 hs h1 hp in
theorem bend_cap :
    Cap μ₄ p (fun X => ∑ j, ‖normalizedBend D s r σ u X x z j‖ₑ)
      (ENNReal.ofReal (4*(cost (chordCost D s)*√p))) := by
  have := cost_pos (chordCost D s)
  exact four (f:=fun X j => normalizedBend D s r σ u X x z j) (by positivity)
    (fun j => gaussian hp (chord_normal D hr r1 s j x z u hs h1)) hp


end UV.CriticalWilson.MixedNorm
