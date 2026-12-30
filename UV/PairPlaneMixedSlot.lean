import UV.PairPlaneTime
import UV.WindingDiracCoefficients
import UV.PairDiracEstimate
import UV.PairDiracMatrixElements
import UV.ContinueWilsonSpinRotation
import UV.ZeroBoxDerivedCube
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-! An interval momentum is an independent coordinate until the transfers are inserted. The projection costs at most one in the product sup norm. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace RealInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.PairPlane.Rooted

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.ThermalPair.Duhamel UV.BoxLimit.Source
open UV.ChargedWord hiding degree heat cost term weight
open scoped Matrix.Norms.L2Operator
variable {j n d : ℕ}

abbrev Row (j : ℕ) := Fin (j+1) → Momentum
abbrev Times (j : ℕ) := Fin j → ℝ

def atom (e : ℕ) (a : UnitPol) (u : ℝ) (p : Momentum) :=
  ⟪a.val,p⟫^e * Real.exp (-(u*‖p‖^2))

def coord (i : Fin (j+1)) : Row j →L[ℝ] Momentum := ContinuousLinearMap.proj i

theorem coord_contract (i : Fin (j+1)) : ‖coord i‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun p => by
    rw [one_mul]
    exact norm_le_pi_norm p i

theorem atom_smooth (e : ℕ) (a : UnitPol) (u : ℝ) : ContDiff ℝ ∞ (atom e a u) := by
  have f : ContDiff ℝ ∞ (fun y : Momentum => ⟪a.val,y⟫^e) :=
    (innerSL ℝ a.val).contDiff.pow _
  exact f.mul (Real.contDiff_exp.comp ((contDiff_const.mul (contDiff_norm_sq ℝ)).neg))

theorem atom_bound (a : UnitPol) {e : ℕ} (he : e ≤ 1) {v t : ℝ}
    (hv : 0 < v) (l : v ≤ t) (i : Fin (j+1)) (x : Row j) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (atom e a v ∘ coord i) x‖ ≤
      C n * (√t)^n / (√v)^e * Real.exp (-(v*‖x i‖^2)/2) := by
  rw [(coord i).iteratedFDeriv_comp_right (atom_smooth e a v) x
    (i := n) (by exact_mod_cast le_top)]
  apply (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
  apply (mul_le_of_le_one_right (norm_nonneg _)
    (Finset.prod_le_one (fun _ _ => norm_nonneg _) (fun _ _ => coord_contract i))).trans
  have h := orbital_sqrt a he (sqrt_pos.mpr hv) (x i) n
  unfold G at h
  rw [sq_sqrt hv.le,←mul_div_assoc] at h
  have z := C_nn n
  apply h.trans
  gcongr

end UV.PairPlane.Rooted
