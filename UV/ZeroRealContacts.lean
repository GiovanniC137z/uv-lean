import UV.ZeroSpinReality
import UV.ZeroRayMark
import UV.ZeroCyclicWords

/-! The real scalar traces retain the full complex coefficient. The
fixed space of the spin involution contains every signed derivative
and its cube average, and is closed under the ordered products. -/

noncomputable section
open MeasureTheory UV.SectorPlane UV.HeatLinkMarks UV.RelativeSoft UV.RayDifference
open scoped Matrix.Norms.L2Operator
namespace UV.MarkedRay

set_option maxHeartbeats 900000

theorem real_kinetic (σ : ℝ) (k : OSFourSpace) : reality (kinetic σ k) = kinetic σ k := by
  rw [kinetic, map_smul]
  have h : reality (compressedCliffordVertex k) = compressedCliffordVertex k := by
    change reflectSpin (Complex.I • diracSlash k) = Complex.I • diracSlash k
    rw [spin_smul, spin_slash, Complex.conj_I, neg_smul, smul_neg, neg_neg]
  rw [h]

theorem real_mark {n : ℕ} (σ : ℝ) (u : Fin n → UnitVector OSFourSpace) (k : OSFourSpace) :
    reality (mark σ u k) = mark σ u k := by
  induction n generalizing k with
  | zero =>
    simpa only [mark, iteratedFDeriv_zero_apply] using real_kinetic σ k
  | succ n ih =>
    have h := moving_mark σ (Fin.tail u) (u 0) k 1 0
    simp only [one_mul, zero_smul, add_zero, one_smul, Fin.cons_self_tail] at h
    have h' := reality.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 h
    have he : (reality.toContinuousLinearMap ∘ (fun t : ℝ =>
        mark σ (Fin.tail u) (k + t • (u 0).val))) =
        (fun t : ℝ => mark σ (Fin.tail u) (k + t • (u 0).val)) := by
      funext t
      exact ih _ _
    rw [he] at h'
    exact h'.unique h

theorem real_contact {n : ℕ} (v : Vertex n) (σ : ℝ) (k : OSFourSpace) :
    reflectSpin (v.contact σ k) = v.contact σ k := by
  change reality (v.contact σ k) = v.contact σ k
  unfold Vertex.contact contactAverage
  rw [← reality.integral_comp_comm]
  simp only [real_mark]

theorem real_block {m : ℝ} (hm : 0 < m) {n : ℕ} (v : Vertex n) (σ : ℝ) (k : OSFourSpace) :
    reflectSpin (v.blockAtWidths m 0 σ k) = v.blockAtWidths m 0 σ k := by
  rw [Vertex.blockAtWidths, spin_mul, relative_chord_free_leg hm, spin_massive, real_contact]

theorem real_quadratic {m : ℝ} (hm : 0 < m) (σ : ℝ) (u : ConeUnitDirection) (p k : OSFourSpace) :
    let A := (transferVertex u 0 (fun _ : Fin 1 => 1) p).blockAtWidths m 0 σ k
    let B := (transferVertex u 1 (fun _ : Fin 1 => -1) p).blockAtWidths m 0 σ k
    let C := (transferVertex u 0 ![1,-1] p).blockAtWidths m 0 σ k
    (relativePolarization m σ 1 u p k : ℂ) = C.trace - (A*B).trace := by
  intro A B C
  have hC := spin_real_trace (real_block hm (transferVertex u 0 ![1,-1] p) σ k)
  have hAB : reflectSpin (A * B) = A * B := by
    unfold A B
    rw [spin_mul, real_block hm, real_block hm]
  simp only [relativePolarization, one_pow, one_mul, Complex.sub_re, Complex.ofReal_sub,
    hC, spin_real_trace hAB, A, B, C]

theorem real_walk {m : ℝ} (hm : 0 < m) (σ : ℝ) (u : Probes) (p : Transfers)
    (k : OSFourSpace) (w : List Slots) (i : Slots) :
    reflectSpin (walk (blocks m σ u p k) i w) = walk (blocks m σ u p k) i w := by
  induction w generalizing i with
  | nil => exact spin_one
  | cons s w ih =>
    have h : reflectSpin (blocks m σ u p k i s) = blocks m σ u p k i s := by
      by_cases hs : s.Nonempty
      · simp only [blocks, dif_pos hs, real_block hm]
      · simp only [blocks, dif_neg hs]
        exact map_zero reality
    rw [walk, spin_mul, h, ih]

theorem real_ordered_trace {m : ℝ} (hm : 0 < m) (σ : ℝ) (u : Probes) (p : Transfers)
    (k : OSFourSpace) (w : List Slots) :
    (realTrace (walk (blocks m σ u p k) ∅ w) : ℂ) = (walk (blocks m σ u p k) ∅ w).trace :=
  spin_real_trace (real_walk hm σ u p k w ∅)

end UV.MarkedRay
