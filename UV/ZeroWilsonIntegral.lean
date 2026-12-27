import UV.RelativeChordSoftLimit
import Mathlib.Tactic
import UV.HeatLinkSourceContact

/-! From the mixed derivatives of a single Wilson exponential at the
straight chord to the Fourier blocks on the charged line.
The transfer of a photon port is the negative of its Fourier momentum.
All four unit directions use the same locked chart. -/

noncomputable section
open MeasureTheory UV.SectorPlane UV.WilsonCharge UV.HeatLinkMarks UV.RelativeSoft
open scoped Matrix.Norms.L2Operator
namespace UV.MarkedRay

set_option maxHeartbeats 1200000

/-- One independent real source variable for each exponential direction. -/
def markDeriv : (n : ℕ) → (Fin n → ℂ) → ℂ → ℂ
  | 0, _, x => Complex.exp x
  | n + 1, a, x => deriv (fun t : ℝ =>
      markDeriv n (fun j => a j.succ) (x + (t : ℂ) * a 0)) 0

theorem exponential_marks (n : ℕ) (a : Fin n → ℂ) (x : ℂ) :
    markDeriv n a x = (∏ j, a j) * Complex.exp x := by
  induction n generalizing x with
  | zero => simp [markDeriv]
  | succ n ih =>
    rw [markDeriv]
    simp_rw [ih]
    have h : HasDerivAt (fun t : ℝ => (t : ℂ) * a 0) (a 0) 0 := by
      simpa using (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_id (0 : ℝ))).mul_const (a 0)
    rw [((h.const_add x).cexp.const_mul _).deriv, Fin.prod_univ_succ]
    simp only [Complex.ofReal_zero, zero_mul, add_zero]
    ring

/-- The massive leg has zero heat width. Only the marked displacement
density has positive width. The phase is read at the other endpoint. -/
def positionBlock {n : ℕ} (v : Vertex n) (m σ : ℝ) (k : OSFourSpace) : DiracMatrix :=
  let p := fun j => -v.transfers j
  let q := k + v.incoming
  propagator m 0 q * ∫ z, (phase (q - ∑ j, p j) z *
    markDeriv (n+1) (fun j => chordLeg (v.directions j) (p j) 0 z) 0) • spinKernel σ z

theorem position_block {n : ℕ} {σ : ℝ} (hσ : 0 < σ) (v : Vertex n) (m : ℝ) (k : OSFourSpace) :
    positionBlock v m σ k = v.blockAtWidths m 0 σ k := by
  let p := fun j => -v.transfers j
  have ph (l : OSFourSpace) : phase l 0 = 1 := by simp [phase]
  have read := straight_chord_fourier hσ v.directions p (k + v.incoming - ∑ j, p j) 0
  simp only [sub_add_cancel, zero_add, ph, one_smul] at read
  simp only [positionBlock, exponential_marks, Complex.exp_zero, mul_one,
    Vertex.blockAtWidths, Vertex.contact]
  congr 1
  refine read.trans ?_
  apply integral_congr_ae
  apply ae_of_all
  intro t
  simp only [p, chordShift, neg_neg, zero_add, add_assoc]

def positionPolarization (m σ : ℝ) (u : ConeUnitDirection) (p k : OSFourSpace) : ℝ :=
  let A := positionBlock (transferVertex u 0 (fun _ : Fin 1 => 1) p) m σ k
  let B := positionBlock (transferVertex u 1 (fun _ : Fin 1 => -1) p) m σ k
  let C := positionBlock (transferVertex u 0 ![1,-1] p) m σ k
  (C.trace - (A * B).trace).re

theorem position_polarization {σ : ℝ} (hσ : 0 < σ) (m : ℝ) (u : ConeUnitDirection)
    (p k : OSFourSpace) :
    positionPolarization m σ u p k = relativePolarization m σ 1 u p k := by
  simp only [positionPolarization,position_block hσ,relativePolarization,one_pow,one_mul]

end UV.MarkedRay
