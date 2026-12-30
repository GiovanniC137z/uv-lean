import UV.PairPlaneMixedWord
import UV.PairDiracBasepoint

/-! Algebraic source operators on all Fourier rows. No norm or boundedness hypothesis on the kinetic multiplication is needed. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace RealInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.PairPlane.Rooted

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.ThermalPair.Duhamel UV.BoxLimit.Source
open UV.ChargedWord hiding degree heat cost term weight
open scoped Matrix.Norms.L2Operator
variable {j n d : ℕ}

abbrev SpinRow := Momentum → DiracMatrix
abbrev Op := SpinRow →ₗ[ℂ] SpinRow
abbrev Modes (n : ℕ) := Fin n → Op
abbrev Family (n : ℕ) := Finset (Fin n) → SpinRow
abbrev Amplitude (n : ℕ) := Fin n → ℂ

def momentumOp (A : Momentum → DiracMatrix) (q : Momentum) : Op where
  toFun F k := A k * F (k + q)
  map_add' F G := by ext1 k; simp [mul_add]
  map_smul' c F := by ext1 k; simp

def scalarOp (a : Momentum → ℂ) : Op where
  toFun F k := a k • F k
  map_add' F G := by ext1 k; simp [smul_add]
  map_smul' c F := by ext1 k; simp [smul_comm (a k) c]

def kinetic := momentumOp diracSlash 0
def laplace := scalarOp (fun k => ((‖k‖^2 : ℝ) : ℂ))
def diffuse (t : ℝ) := scalarOp (fun k => (exp (-(t*‖k‖^2)) : ℂ))
def pulse (a : UnitPol) (q : Momentum) := momentumOp (fun _ => diracSlash a.val) q

def modes (a : Axes n) (q : Wave n) : Modes n := fun i => pulse (a i) (q i)

def applied (P : Modes n) (z : Amplitude n) (F : SpinRow) :=
  kinetic F + ∑ i, z i • P i F

theorem applied_eq (a : Axes n) (q : Wave n) (z : Amplitude n) (F : SpinRow) :
    applied (modes a q) z F = coupled a q z F := by
  ext1 k
  simp only [applied,Pi.add_apply,Finset.sum_apply,Pi.smul_apply,coupled]
  change diracSlash k * F (k+0) + _ = _
  rw [add_zero]
  rfl

def propagation (P : Modes n) (z : Amplitude n) :
    (j : ℕ) → (Fin (j+1) → ℝ) → SpinRow
  | 0, u => diffuse (u 0) 1
  | j+1, u =>
    let g := propagation P z j (Fin.tail u)
    diffuse (u 0) (applied P z (applied P z g) - laplace g)

theorem propagation_eq (a : Axes n) (q : Wave n) (z : Amplitude n) (j : ℕ)
    (u : Fin (j+1) → ℝ) :
    propagation (modes a q) z j u = evolve a q z 1 (fun _ => 1) j u := by
  induction j with
  | zero =>
    ext1 k
    rw [propagation,evolve,neg_one_mul]
    rfl
  | succ j ih =>
    rw [propagation,ih,applied_eq,applied_eq]
    ext1 k
    rw [evolve,neg_one_mul]
    rfl

end UV.PairPlane.Rooted
