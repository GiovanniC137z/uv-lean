import UV.ZeroSpinShift

/-! The zeroth outgoing spin component of the chosen unit vector
sees precisely columns 0 and 2, with the same nonzero coefficient.
The comparison is pointwise almost everywhere on the actual cell. -/

noncomputable section
open MeasureTheory Filter UV.SectorPlane UV.RelativeSoft UV.HeatLinkMarks
open UV.CellSpectrum Matrix
open scoped Topology ComplexInnerProductSpace ComplexConjugate Matrix.Norms.L2Operator
namespace UV.RelativeSpectrum

set_option maxHeartbeats 1300000


open UV.RelativeSoft.Chord UV.FurtherCurvatureShell

local notation "V" => OSFourSpace
variable (D : ChordFrame) (a : V) (b : Background) (e : ℝ) (k : TorusMode)

def imagePair (i : Fin 4) := twistedHop D a b.hs.1 e b.ha.continuous
    (spinBasis D 4 (i,k))

def entryPair (n : ℕ) (σ e : ℝ) (A : V → V) (x q : V) :=
  fourierMark n σ e A x q 0 0 + fourierMark n σ e A x q 0 2

theorem imagePair_eq :
    twistedHop D a b.hs.1 e b.ha.continuous (vector (spinBasis D 4) k restSpin) =
    ((Real.sqrt 2/2:ℝ):ℂ) • (imagePair D a b e k 0 + imagePair D a b e k 2) := by
  simp [vector,Fin.sum_univ_four,restSpin,imagePair,smul_add]

theorem imagePair_read :
    ∀ᵐ x ∂cellVolume D.basis,
      (imagePair D a b e k 0 + imagePair D a b e k 2) (x,0) =
        normalizedWave D.basis (D.mom k) x * entryPair 0 b.σ e b.A x (D.mom k+a) := by
  filter_upwards [at_spin D (Lp.coeFn_add (imagePair D a b e k 0) (imagePair D a b e k 2)) 0,
    project_coe D (imagePair D a b e k 0) 0,project_coe D (imagePair D a b e k 2) 0,
    shifted_column D a b.hs.1 e b.ha.continuous k 0 0,
    shifted_column D a b.hs.1 e b.ha.continuous k 0 2] with x h h₁ h₂ h₃ h₄
  rw [h,Pi.add_apply,←h₁,←h₂,imagePair,imagePair,h₃,h₄,entryPair,mul_add]

theorem rest_read_eq (h : (twistedHop D a b.hs.1 e b.ha.continuous -
    twistedHop D a b.hs.1 0 b.ha.continuous) (vector (spinBasis D 4) k restSpin) = 0) :
    ∀ᵐ x ∂cellVolume D.basis, entryPair 0 b.σ e b.A x (D.mom k+a) =
      entryPair 0 b.σ 0 b.A x (D.mom k+a) := by
  have hc : ((Real.sqrt 2/2:ℝ):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  rw [ContinuousLinearMap.sub_apply,sub_eq_zero,imagePair_eq,imagePair_eq] at h
  have he := (smul_right_injective _ hc) h
  filter_upwards [imagePair_read D a b e k,imagePair_read D a b 0 k] with x h₁ h₂
  have hw : normalizedWave D.basis (D.mom k) x ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr (inv_ne_zero (Real.sqrt_pos.mpr
      (cellSize_pos D.basis)).ne')) (Complex.exp_ne_zero _)
  rw [he,h₂] at h₁
  exact mul_left_cancel₀ hw h₁.symm

end UV.RelativeSpectrum