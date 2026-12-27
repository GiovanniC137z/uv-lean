import UV.ZeroWilsonIntegral
import UV.ZeroMarkedKernel

/-! Fourth labelled coefficient with all the Wilson contacts. -/
noncomputable section
open UV.SectorPlane UV.HeatLinkMarks UV.RelativeSoft
namespace UV.MarkedRay

def positionStep (m σ : ℝ) (u : Probes) (p : Transfers) (k : OSFourSpace) : Step :=
  fun i s => if h : s.Nonempty then positionBlock (vertex u p i s h) m σ k else 0

def positionLog (N : ℕ) (m σ : ℝ) (u : Probes) (p : Transfers) (k : OSFourSpace) : ℝ :=
  readTrace ((UV.finiteLogPolynomial
    (1 + markedChordPolynomial (lift (positionStep m σ u p k)) 1) N) fourMarkExponent)

/-- Any truncation at order at least four gives the very same derivative.
In particular the single four-mark block is present. -/
theorem position_log {N : ℕ} (hN : 4 ≤ N) {σ : ℝ} (hσ : 0 < σ) (m : ℝ)
    (u : Probes) (p : Transfers) (k : OSFourSpace) :
    positionLog N m σ u p k = fourth (blocks m σ u p k) := by
  have he : positionStep m σ u p k = blocks m σ u p k := by
    funext i s
    by_cases hs : s.Nonempty <;> simp [positionStep, blocks, hs, position_block hσ]
  rw [positionLog, he, fourth, markedFourthTraceLog_eq_finiteLog _ _ _ _ hN, inv_one, one_mul]

end UV.MarkedRay
