import UV.ContinuationSectorPlane
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! The boundary Hessian for a transverse coefficient on the normal
interval. Both endpoints are varied and both outward normals are retained. -/
noncomputable section
namespace UV.TraceInterval
open Real MeasureTheory Matrix
open scoped Matrix

abbrev Endpoints := Fin 2 → ℝ
abbrev Block := Matrix (Fin 2) (Fin 2) ℝ

def mode (L k:ℝ) (v:Endpoints) (y:ℝ) :=
  (v 0*sinh ((L-y)*k)+v 1*sinh (y*k))/sinh (L*k)
def slope (L k:ℝ) (v:Endpoints) (y:ℝ) :=
  k*(-v 0*cosh ((L-y)*k)+v 1*cosh (y*k))/sinh (L*k)

theorem mode_equation (L k:ℝ) (v:Endpoints) (y:ℝ) :
    HasDerivAt (mode L k v) (slope L k v y) y ∧
    HasDerivAt (slope L k v) (k^2 * mode L k v y) y := by
  have a := ((hasDerivAt_id' y).const_sub L).mul_const k
  have b := (hasDerivAt_id' y).mul_const k
  constructor
  · convert (((a.sinh.const_mul (v 0)).add (b.sinh.const_mul (v 1))).div_const (sinh (L*k))) using 1
    unfold slope
    ring
  · convert ((((a.cosh.const_mul (-v 0)).add (b.cosh.const_mul (v 1))).const_mul k).div_const
      (sinh (L*k))) using 1
    unfold mode
    ring

variable {L k:ℝ}

theorem endpoints (hL:0<L) (hk:0<k) (v:Endpoints) :
    mode L k v 0=v 0 ∧ mode L k v L=v 1 := by
  have h := (sinh_pos_iff.mpr (mul_pos hL hk)).ne'
  simp [mode,h]

def diagonal (L k:ℝ) := k/L*(cosh (L*k)/sinh (L*k))
def hop (L k:ℝ) := (cosh (L*k))⁻¹
def marked (L k z:ℝ) : Block :=
  diagonal L k • !![(1:ℝ),-z*hop L k;-z*hop L k,1]
def hessian (L k:ℝ) := marked L k 1

theorem flux_map (hL:0<L) (hk:0<k) (v:Endpoints) :
    hessian L k *ᵥ v = ![-slope L k v 0/L,slope L k v L/L] := by
  have h := sinh_pos_iff.mpr (mul_pos hL hk)
  have c := cosh_pos (L*k)
  ext i
  fin_cases i <;> simp [hessian,marked,mulVec,dotProduct,Fin.sum_univ_two,diagonal,hop,slope] <;>
    field_simp
  all_goals ring

def density (L k:ℝ) (v:Endpoints) (y:ℝ) :=
  slope L k v y ^2 + k^2 * mode L k v y ^2

def energy (L k:ℝ) (v:Endpoints) := (∫ y in (0:ℝ)..L,density L k v y)/(2*L)

theorem integral_flux (L k:ℝ) (v:Endpoints) :
    (∫ y in (0:ℝ)..L,density L k v y) =
      mode L k v L*slope L k v L-mode L k v 0*slope L k v 0 := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f:=fun y=>mode L k v y*slope L k v y)
  · intro y _
    obtain ⟨p,q⟩ := mode_equation L k v y
    convert p.mul q using 1
    unfold density
    ring
  · apply Continuous.intervalIntegrable
    unfold density mode slope
    fun_prop

theorem boundary_energy (hL:0<L) (hk:0<k) (v:Endpoints) :
    energy L k v = (v ⬝ᵥ (hessian L k *ᵥ v))/2 := by
  rw [energy,integral_flux,(endpoints hL hk v).1,(endpoints hL hk v).2,flux_map hL hk,
    dotProduct,Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero,Matrix.cons_val_one]
  ring

theorem marked_determinant (L k z:ℝ) :
    (marked L k z).det = diagonal L k ^2*(1-z^2*hop L k ^2) := by
  rw [det_fin_two]
  simp [marked]
  ring

end UV.TraceInterval
