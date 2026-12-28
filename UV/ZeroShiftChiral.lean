import UV.ZeroShiftedBlock
import UV.ChordPositive

/-! The massive chiral lower estimate applies on each finite
section. The character changes the real kinetic momentum and
subtracts the same reference character in the interaction. -/

noncomputable section
open MeasureTheory Filter Matrix UV.SectorPlane UV.RelativeSoft UV.HeatLinkMarks
open UV.CellSpectrum UV.FurtherCurvatureShell UV.FurtherOptical UV.WilsonCharge
open scoped ComplexInnerProductSpace ComplexConjugate Matrix.Norms.L2Operator Topology ContDiff
namespace UV.RelativeSpectrum.Twist

set_option maxHeartbeats 1600000

local notation "V" => OSFourSpace
variable (D : ChordFrame) {σ : ℝ} (hs : σ ∈ Set.Ioc (0:ℝ) 1) (a : V) (e : ℝ)
  {A : V → V} (ha : Continuous A)

open private gamma_same from UV.HeatLinkChiralKernel
open Chiral

def gradingSign (i : Fin 4) : ℂ := if i=0 ∨ i=3 then 1 else -1

theorem grading_flip (D : DiracMatrix) (h : ∀ u i j,D (spinSlot u i) (spinSlot u j)=0)
    (i j : Fin 4) : gradingSign i * D i j * gradingSign j = -D i j := by
  have a := h true 0 0
  have b := h true 0 1
  have c := h true 1 0
  have d := h true 1 1
  have e := h false 0 0
  have f := h false 0 1
  have g := h false 1 0
  have k := h false 1 1
  simp [spinSlot] at a b c d e f g k
  have cases4 (r : Fin 4) : r=0 ∨ r=1 ∨ r=2 ∨ r=3 := by omega
  rcases cases4 i with rfl|rfl|rfl|rfl <;> rcases cases4 j with rfl|rfl|rfl|rfl <;>
    simp [gradingSign,a,b,c,d,e,f,g,k,show (1:Fin 4) ≠ 3 by decide,show (2:Fin 4) ≠ 3 by decide]

def kineticShift (s : Finset TorusMode) : Matrix (Fin 4 × s) (Fin 4 × s) ℂ :=
  blockDiagonal fun k => Complex.I • diracSlash (D.mom k.val+a)

def perturbation (s : Finset TorusMode) : Matrix (Fin 4 × s) (Fin 4 × s) ℂ :=
  fun i j => block D hs a e ha i.2.val j.2.val i.1 j.1

theorem shifted_kinetic (s : Finset TorusMode) :
    (kineticShift D a s)ᴴ = -kineticShift D a s ∧
    handed s * kineticShift D a s * handed s = -kineticShift D a s := by
  constructor
  · simp [kineticShift,diracSlash_conjTranspose,←blockDiagonal_neg]
    rfl
  · ext i j
    rw [handed,mul_diagonal,diagonal_mul,neg_apply,kineticShift,blockDiagonal_apply]
    split
    · apply grading_flip
      intro u x y
      simp [diracSlash,Matrix.sum_apply,gamma_same]
    · simp

theorem shifted_perturbation (s : Finset TorusMode) (hp : LatticePeriodic D.basis A) :
    let Y := perturbation D hs a e ha s
    Yᴴ = -Y ∧ handed s * Y * handed s = -Y := by
  intro Y
  let B := fun r => interaction D hs 1 (phaseField_cont a r ha) s
  have hc (r : ℝ) : (B r)ᴴ = -B r ∧ handed s * B r * handed s = -B r :=
    interaction_chiral D hs 1 (phaseField_cont a r ha) s (phaseField_periodic D a r hp)
  have h : Y = B e - B 0 := rfl
  rw [h,conjTranspose_sub,mul_sub,sub_mul,(hc e).1,(hc 0).1,(hc e).2,(hc 0).2]
  constructor <;> abel

theorem shifted_factor (s : Finset TorusMode) {m : ℝ} (hm : 0<m) :
    spinCut (spin D hs a e ha m) s * shift m (kineticShift D a s) = perturbation D hs a e ha s := by
  have eq : shift m (kineticShift D a s) =
      blockDiagonal (fun k : s => freeDiracSymbol m (D.mom k.val+a)) := by
    ext ⟨i,l⟩ ⟨j,k⟩
    simp [shift,kineticShift,freeDiracSymbol,blockDiagonal_apply,one_apply]
    split_ifs <;> simp_all [add_comm]
  rw [eq]
  ext ⟨i,l⟩ ⟨j,k⟩
  rw [Matrix.mul_apply,Fintype.sum_prod_type]
  simp [blockDiagonal_apply,spinCut,spin,divided,perturbation]
  exact congrArg (fun Z : DiracMatrix => Z i j)
    (show (block D hs a e ha l.val k.val*freeDiracPropagator m (D.mom k.val+a)) *
        freeDiracSymbol m (D.mom k.val+a) = _ by rw [Matrix.mul_assoc,freeDiracPropagator_mul_symbol hm,mul_one])

end UV.RelativeSpectrum.Twist