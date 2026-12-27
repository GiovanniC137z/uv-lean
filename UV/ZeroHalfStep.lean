import UV.ZeroShiftedBlock
import UV.ContinueWilsonFreeDecay
import UV.ContinueWilsonSpinNorm

/-! Interpolate the free inverse at a half step. Two complete
periodic grids give the leading terms. The exact remainder contains
three free propagators, sufficient for a square-summable spin trace. -/

noncomputable section
open MeasureTheory Filter Matrix UV.SectorPlane UV.RelativeSoft UV.HeatLinkMarks
open UV.CellSpectrum UV.FurtherCurvatureShell UV.FurtherOptical UV.WilsonCharge
open scoped ComplexInnerProductSpace ComplexConjugate Matrix.Norms.L2Operator Topology ContDiff
namespace UV.RelativeSpectrum.Twist

set_option maxHeartbeats 1600000

local notation "V" => OSFourSpace
variable (D : ChordFrame) {σ : ℝ} (hs : σ ∈ Set.Ioc (0:ℝ) 1) (a : V) (e : ℝ)
  {A : V → V} (ha : Continuous A)

def shiftSymbol (a : V) : DiracMatrix := Complex.I • diracSlash a

def tail (m : ℝ) (q a : V) : DiracMatrix :=
  freeDiracPropagator m q * shiftSymbol a * freeDiracPropagator m (q+a+a) *
    shiftSymbol a * freeDiracPropagator m (q+a)

theorem symbol_add (m : ℝ) (q a : V) :
    freeDiracSymbol m (q+a) = freeDiracSymbol m q + shiftSymbol a := by
  rw [freeDiracSymbol,freeDiracSymbol,diracSlash_add,smul_add,shiftSymbol]
  abel

theorem inverse_step {m : ℝ} (hm : 0 < m) (q a : V) :
    freeDiracPropagator m q - freeDiracPropagator m (q+a) =
      freeDiracPropagator m q * shiftSymbol a * freeDiracPropagator m (q+a) ∧
    freeDiracPropagator m q - freeDiracPropagator m (q+a) =
      freeDiracPropagator m (q+a) * shiftSymbol a * freeDiracPropagator m q := by
  have hs : shiftSymbol a = freeDiracSymbol m (q+a) - freeDiracSymbol m q := by
    rw [symbol_add,add_sub_cancel_left]
  rw [hs]
  constructor
  · rw [mul_sub,sub_mul,mul_assoc,freeDiracSymbol_mul_propagator hm,
      freeDiracPropagator_mul_symbol hm,mul_one,one_mul]
  · rw [mul_sub,sub_mul,freeDiracPropagator_mul_symbol hm,mul_assoc,
      freeDiracSymbol_mul_propagator hm,mul_one,one_mul]

theorem half_step {m : ℝ} (hm : 0 < m) (q a : V) :
    freeDiracPropagator m (q+a) = ((2:ℂ)⁻¹) •
      (freeDiracPropagator m q + freeDiracPropagator m (q+a+a)) - tail m q a := by
  let R := freeDiracPropagator m
  let H := shiftSymbol a
  have d : R q - R (q+a+a) = R q * H * R (q+a+a) + R q * H * R (q+a+a) := by
    have h := (inverse_step hm q (a+a)).1
    rw [←add_assoc,show shiftSymbol (a+a) = H+H by
      rw [shiftSymbol,diracSlash_add,smul_add]; rfl,mul_add,add_mul] at h
    exact h
  have g : R q - R (q+a) - (R (q+a) - R (q+a+a)) = tail m q a + tail m q a := by
    rw [show R q - R (q+a) = R q * H * R (q+a) from (inverse_step hm q a).1,
      show R (q+a) - R (q+a+a) = R (q+a+a) * H * R (q+a) from (inverse_step hm (q+a) a).2,
      ←sub_mul,←sub_mul,d,add_mul,add_mul]
    rfl
  have h : R q + R (q+a+a) = (2:ℂ) • (R (q+a) + tail m q a) := by
    rw [two_smul]
    calc
      _ = (R q - R (q+a) - (R (q+a) - R (q+a+a))) + R (q+a) + R (q+a) := by abel
      _ = _ := by rw [g]; abel
  rw [eq_sub_iff_add_eq,show freeDiracPropagator m q + freeDiracPropagator m (q+a+a) =
    (2:ℂ) • (freeDiracPropagator m (q+a) + tail m q a) from h,smul_smul,
    inv_mul_cancel₀ (by norm_num : (2:ℂ) ≠ 0),one_smul]

end UV.RelativeSpectrum.Twist