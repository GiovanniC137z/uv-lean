import UV.ChordAdjoint
import UV.ChordLower

noncomputable section
namespace UV.RelativeSoft
open Filter MeasureTheory Set Real Matrix UV.HeatLinkMarks UV.FurtherCurvatureShell UV.FurtherOptical UV.WilsonCharge
open scoped ENNReal Topology ComplexConjugate Matrix.Norms.L2Operator


open private gamma_same from UV.HeatLinkChiralKernel
namespace Chiral
private def sign (i : Fin 4) : ℂ := if i=0 ∨ i=3 then 1 else -1

private theorem odd (D : DiracMatrix) (h : ∀ u i j,D (spinSlot u i) (spinSlot u j)=0)
    (i j : Fin 4) : sign i * D i j * sign j = -D i j := by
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
    simp [sign,a,b,c,d,e,f,g,k,show (1:Fin 4) ≠ 3 by decide,show (2:Fin 4) ≠ 3 by decide]

variable {σ : ℝ} (hd : ChordFrame) (hs : σ∈Ioc (0:ℝ) 1) (e : ℝ)
    {A : OSFourSpace → OSFourSpace} (hA : Continuous A)
    (s : Finset TorusMode)
local notation "Mat" => Matrix (Fin 4 × s) (Fin 4 × s) ℂ

def kinetic (hd : ChordFrame) (s : Finset TorusMode) : Matrix (Fin 4 × s) (Fin 4 × s) ℂ :=
  blockDiagonal fun k => Complex.I • diracSlash (hd.mom k.val)

def handed (s : Finset TorusMode) : Matrix (Fin 4 × s) (Fin 4 × s) ℂ :=
  diagonal fun k => sign k.1

def interaction {σ : ℝ} (hd : ChordFrame) (hs : σ∈Ioc (0:ℝ) 1) (e : ℝ)
    {A : OSFourSpace → OSFourSpace} (hA : Continuous A) (s : Finset TorusMode) :
    Matrix (Fin 4 × s) (Fin 4 × s) ℂ :=
  fun i j => relativeFourierBlock hd hs e hA i.2.val j.2.val i.1 j.1

theorem kinetic_chiral (hd : ChordFrame) (s : Finset TorusMode) :
    (kinetic hd s)ᴴ = -kinetic hd s ∧ handed s*handed s=1 ∧
    handed s * kinetic hd s * handed s = -kinetic hd s := by
  refine ⟨?_,?_,?_⟩
  · simp [kinetic,diracSlash_conjTranspose,←blockDiagonal_neg]
    rfl
  · ext i j
    simp [handed,diagonal_apply,one_apply,sign]
    split_ifs <;> simp_all
  · ext i j
    rw [handed,mul_diagonal,diagonal_mul,neg_apply,kinetic,blockDiagonal_apply]
    split
    · apply odd
      intro u a b
      simp [diracSlash,Matrix.sum_apply,gamma_same]
    · simp

theorem interaction_chiral (hp : LatticePeriodic (hd.basis) A) :
    let Y := interaction hd hs e hA s
    Yᴴ = -Y ∧ handed s * Y * handed s = -Y := by
  intro Y
  constructor
  · ext i j
    exact adjoint hd hs e hA hp _ _ _ _
  · ext i j
    rw [handed,mul_diagonal,diagonal_mul,neg_apply]
    unfold Y interaction
    apply odd
    intro u a b
    rw [relative_chord_fourier_entry]
    simp [relativeChordEndpoint,PiLp.sub_apply,endpoint_same _ hs.1]

theorem factor {m : ℝ} (hm : 0<m) :
    spinCut (relativeSpinMatrix hd hs e m hA) s * shift m (kinetic hd s) = interaction hd hs e hA s := by
  have eq : shift m (kinetic hd s) =
      blockDiagonal (fun k : s => freeDiracSymbol m (hd.mom k.val)) := by
    ext ⟨i,l⟩ ⟨j,k⟩
    simp [shift,kinetic,freeDiracSymbol,blockDiagonal_apply,one_apply]
    split_ifs <;> simp_all [add_comm]
  rw [eq]
  ext ⟨i,l⟩ ⟨j,k⟩
  rw [Matrix.mul_apply,Fintype.sum_prod_type]
  simp [blockDiagonal_apply,spinCut,relativeSpinMatrix,interaction]
  exact congrArg (fun Z : DiracMatrix => Z i j)
    (show (relativeFourierBlock hd hs e hA l.val k.val*freeDiracPropagator m (hd.mom k.val)) *
        freeDiracSymbol m (hd.mom k.val) = _ by rw [Matrix.mul_assoc,freeDiracPropagator_mul_symbol hm,mul_one])

end Chiral
end UV.RelativeSoft
