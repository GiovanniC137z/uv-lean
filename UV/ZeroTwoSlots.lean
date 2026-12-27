import UV.ZeroMixedTrace
import UV.ZeroChargeJets

/-! One- and two-slot trace coefficients and the ordered placements
of two labelled probes. A nonzero single shift cannot close a cycle.
Cyclicity supplies both orders of the two singletons in the logarithm. -/

noncomputable section
open UV.HeatLinkMarks UV.SectorPlane UV.RelativeSoft
namespace UV.MarkedRay

def oneSlot (m σ : ℝ) (u : UnitVector OSFourSpace) (p k : OSFourSpace) :=
  if k + p = k then (singleAt m σ u p k).trace else 0

theorem linear_mode_zero (m σ : ℝ) (u : UnitVector OSFourSpace)
    {p : OSFourSpace} (hp : p ≠ 0) (k : OSFourSpace) : oneSlot m σ u p k = 0 := by
  simp [oneSlot,hp]

def traceTwo (A B C : DiracMatrix) :=
  C.trace - ((A * B).trace + (B * A).trace) / 2

theorem mixed_trace_log (m σ : ℝ) (u v : UnitVector OSFourSpace) (p k : OSFourSpace) :
    traceTwo (singleAt m σ u p k) (singleAt m σ v (-p) (k+p)) (pairAt m σ u v p k) =
      mixedTrace m σ u v p k := by
  unfold traceTwo mixedTrace
  rw [Matrix.trace_mul_comm (singleAt m σ v (-p) (k+p))]
  ring

theorem second_log (m σ : ℝ) (u : ConeUnitDirection) (p k : OSFourSpace) :
    (traceTwo (singleAt m σ (lockedUnit u) p k)
      (singleAt m σ (lockedUnit u) (-p) (k+p))
      (pairAt m σ (lockedUnit u) (lockedUnit u) p k)).re =
        positionPolarization m σ u p k := by
  rw [mixed_trace_log, diagonal_trace]

/-- The ordered injections of the two external probe labels. -/
def probeAssignments (n : ℕ) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p => p.1 ≠ p.2

theorem count_assignments (n : ℕ) : (probeAssignments n).card = n * (n-1) := by
  have he : probeAssignments n =
      (Finset.univ : Finset (Fin n)).offDiag := by
    ext p
    simp [probeAssignments, Finset.mem_offDiag]
  rw [he, Finset.offDiag_card, Finset.card_univ, Fintype.card_fin, Nat.mul_sub, Nat.mul_one]

theorem two_external_slots {n : ℕ} (hn : 0 < n) (V T : ℝ) :
    V / (Nat.factorial n : ℝ) * (∑ _ ∈ probeAssignments n, T) = V * probeWeight n * T := by
  rw [Finset.sum_const, nsmul_eq_mul, count_assignments, Nat.cast_mul,
    Nat.cast_sub (show 1 ≤ n from hn), Nat.cast_one]
  unfold probeWeight
  ring

/-- Extracting a single slot on each of the quadratic factors or
both slots on the same factor exhausts the mixed coefficient, even
in the presence of higher powers of either individual variable. -/
def jointXY (f g : ℕ → ℕ → ℝ) :=
  ∑ i ∈ Finset.range 2, ∑ j ∈ Finset.range 2, f i j * g (1-i) (1-j)

theorem joint_xy (f g : ℕ → ℕ → ℝ) :
    jointXY f g = f 0 0 * g 1 1 + f 0 1 * g 1 0 + f 1 0 * g 0 1 + f 1 1 * g 0 0 := by
  norm_num [jointXY, Finset.sum_range_succ]
  ring

theorem shifted_log_product (f g : ℕ → ℕ → ℝ) :
    g 1 1 + (1/2:ℝ) * jointXY f f =
      extractSlots (fun x y => linearSlots (g 0 0) (g 1 0) (g 0 1) (g 1 1) x y +
        (1/2:ℝ) * linearSlots (f 0 0) (f 1 0) (f 0 1) (f 1 1) x y ^ 2) := by
  rw [joint_xy, shifted_product]
  ring

end UV.MarkedRay
