import UV.ZeroWilsonSymmetry

/-! The ordered two-leg contact and the trace of the two singly marked
insertions transform with the same pair of polarization signs. -/

noncomputable section
open MeasureTheory UV.SectorPlane UV.WilsonCharge UV.HeatLinkMarks UV.RelativeSoft
open UV.FurtherCurvatureShell
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace UV.MarkedRay

set_option maxHeartbeats 1400000

def singleAt (m σ : ℝ) (u : UnitVector OSFourSpace) (p k : OSFourSpace) :=
  physicalIntegral m σ k fun z => phase (k + p) z * chordLeg u (-p) 0 z

def pairAt (m σ : ℝ) (u v : UnitVector OSFourSpace) (p k : OSFourSpace) :=
  physicalIntegral m σ k fun z => phase k z * (chordLeg u (-p) 0 z * chordLeg v p 0 z)

def mixedTrace (m σ : ℝ) (u v : UnitVector OSFourSpace) (p k : OSFourSpace) :=
  (pairAt m σ u v p k).trace -
    (singleAt m σ u p k * singleAt m σ v (-p) (k+p)).trace

theorem diagonal_trace (m σ : ℝ) (u : ConeUnitDirection) (p k : OSFourSpace) :
    (mixedTrace m σ (lockedUnit u) (lockedUnit u) p k).re =
      positionPolarization m σ u p k := by
  simp [mixedTrace, singleAt, pairAt, physicalIntegral, positionPolarization,
    positionBlock, transferVertex, exponential_marks, Fin.sum_univ_succ, Fin.prod_univ_succ,
    sub_eq_add_neg]

variable {L : Motion} (S : SpinAction L) {m : ℝ}
  {u v u' v' : UnitVector OSFourSpace} {a b : ℝ}

theorem single_action (hm : 0 < m) (hu : u'.val = a • L u.val) (σ : ℝ)
    (p k : OSFourSpace) :
    singleAt m σ u' (L p) (L k) = (a : ℂ) • rotate S (singleAt m σ u p k) := by
  apply rotate_integral S hm
  intro z
  simp only [← map_add, ← map_neg, rotate_phase, rotate_mark hu]
  ring

theorem pair_action (hm : 0 < m) (hu : u'.val = a • L u.val)
    (hv : v'.val = b • L v.val) (σ : ℝ) (p k : OSFourSpace) :
    pairAt m σ u' v' (L p) (L k) = ((a : ℂ) * b) • rotate S (pairAt m σ u v p k) := by
  apply rotate_integral S hm
  intro z
  simp only [← map_neg, rotate_phase, rotate_mark hu, rotate_mark hv]
  ring

theorem mixed_action (hm : 0 < m) (hu : u'.val = a • L u.val)
    (hv : v'.val = b • L v.val) (σ : ℝ) (p k : OSFourSpace) :
    mixedTrace m σ u' v' (L p) (L k) = ((a : ℂ) * b) * mixedTrace m σ u v p k := by
  obtain ⟨T⟩ := spin_action L
  rw [mixedTrace, mixedTrace, pair_action T hm hu hv, single_action T hm hu,
    ← map_neg, ← map_add, single_action T hm hv, smul_mul_smul, ← rotate_mul,
    Matrix.trace_smul, Matrix.trace_smul, rotate_trace, rotate_trace, mul_sub]
  rfl

/-- Both photon legs use the same depth and there is one charged
momentum per cycle. This definition is bilinear in the unit tests. -/
def mixedBox (d r m σ z : ℝ) (u v : UnitVector OSFourSpace) (p : OSFourSpace) :=
  z ^ 2 * (Real.exp (-(2*r*‖p‖)) *
    ((∑' k, (mixedTrace m σ u v p (boxMomentum d k)).re)/(2*Real.pi/d)^4))

theorem mixed_diagonal {σ : ℝ} (hσ : 0 < σ) (d r m z : ℝ) (u : ConeUnitDirection)
    (p : OSFourSpace) :
    mixedBox d r m σ z (lockedUnit u) (lockedUnit u) p =
      z ^ 2 * boxPolarization d r m σ 1 u p := by
  simp only [mixedBox, diagonal_trace, position_polarization hσ, boxPolarization]

theorem grid_action (hm : 0 < m) (hu : u'.val = a • L u.val)
    (hv : v'.val = b • L v.val) (d r σ z : ℝ) {p : OSFourSpace} (hp : L p = p)
    (e : TorusMode ≃ TorusMode) (he : ∀ k, boxMomentum d (e k) = L (boxMomentum d k)) :
    mixedBox d r m σ z u' v' p = (a * b) * mixedBox d r m σ z u v p := by
  have ht (k : TorusMode) :
      (mixedTrace m σ u' v' p (boxMomentum d (e k))).re =
        (a * b) * (mixedTrace m σ u v p (boxMomentum d k)).re := by
    have h := mixed_action hm hu hv σ p (boxMomentum d k)
    rw [hp] at h
    rw [he,h,← Complex.ofReal_mul,Complex.re_ofReal_mul]
  unfold mixedBox
  rw [← e.tsum_eq (fun k => (mixedTrace m σ u' v' p (boxMomentum d k)).re)]
  simp_rw [ht]
  rw [tsum_mul_left]
  ring

end UV.MarkedRay
