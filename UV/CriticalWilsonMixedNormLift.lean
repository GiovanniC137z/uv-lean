import UV.CriticalWilsonMixedNormDomination
import UV.CriticalWilsonMixedNormVariation
import UV.CriticalWilsonLipschitz

/-! A single lifted envelope for the endpoint derivative. Only the chord contribution carries the electric charge factor. -/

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

def front (D : ChordFrame) (s r σ U K : ℝ) (u : UnitVector V)
    (X : Sample) (x z : V) :=
  ENNReal.ofReal (shell σ z) * (ENNReal.ofReal slopePrice *
    (ENNReal.ofReal σ⁻¹ + ENNReal.ofReal K * variation D s r σ U u X x z))

def frontPrice (D : ChordFrame) (s r σ U K p : ℝ) :=
  slopePrice*(σ⁻¹+K*readPrice D s r σ U p)

include hr hs n k in
theorem front_nn : 0 ≤ frontPrice D s r σ U K p :=
  mul_nonneg slope_price_pos.le (add_nonneg (by positivity)
    (mul_nonneg k (read_nn D hr s n)))

include hr r1 hs h1 in
theorem front_meas (U K : ℝ) :
    Measurable fun a : Sample × V × V => front D s r σ U K u a.1 a.2.1 a.2.2 := by
  have co : Continuous (fun z => shell σ z) := by simp only [shell,density_eq];fun_prop
  exact (co.measurable.comp (measurable_snd.comp measurable_snd)).ennreal_ofReal.mul
    (measurable_const.mul (measurable_const.add
      (measurable_const.mul (variation_meas D hr r1 hs s h1 u U))))

include hr r1 hs h1 hp n k in
theorem front_cap : LiftCap p σ (ENNReal.ofReal (frontPrice D s r σ U K p))
    (front D s r σ U K u) := by
  refine ⟨front_meas D hr r1 hs s h1 u U K,fun x z => ?_⟩
  have ep := zero_le_one.trans hp
  have rn := read_nn D hr (σ:=σ) s (p:=p) n
  rw [mul_comm,frontPrice,ENNReal.ofReal_mul slope_price_pos.le,
    ENNReal.ofReal_add (by positivity) (by positivity),ENNReal.ofReal_mul k]
  exact (((Cap.const _ _).add
    ((variation_cap D hr r1 hs s hp h1 u x z n).mul _ ep) hp).mul _ ep).mul _ ep

include hs in
theorem entry_local {e S : ℝ} (i j : Fin 4) (a : σ⁻¹ ≤ S)
    (b : |e| * |slopeChord A x z u| ≤ S*grow σ z) :
    ‖entrySlope σ e A x z i j u‖ ≤ shell σ z * (slopePrice*S) := by
  have p := (inv_pos.mpr hs).trans_le a
  apply (norm_add_le ..).trans
  rw [norm_mul,norm_mul,chordPhase_norm,one_mul,chord_slope_size]
  have g := grow_pos σ z
  apply (add_le_add (mul_le_mul b (spin_size hs i j z) (norm_nonneg _) (by positivity))
    ((spin_slope_le hs i j u z).trans (mul_le_mul_of_nonneg_right a
      (add_nonneg (shape_pos hs _ _) (shape_pos hs _ _))))).trans
  have id : grow σ z*shape σ z 1 = shape σ z 1+shape σ z 3 := by unfold shape grow;ring
  rw [mul_assoc,id,←mul_add]
  have h := shape_price hs (v:=z) (z:=z) (by simpa using hs.le)
  exact (mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add (h 1) (h 3)) (add_le_add (h 2) (h 0))) p.le).trans_eq
    (by unfold slopePrice;ring)


end UV.CriticalWilson.MixedNorm
