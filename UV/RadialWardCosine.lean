import UV.RadialWardPair

/-! The fixed-transfer identity uses the same arbitrary profile at both
ends. The positive reference scale cancels in the difference. -/
noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology Matrix.Norms.Elementwise RealInnerProductSpace
namespace UV.SectorPlane.RadialWard

def energy (m : ℝ) (k : DiracMomentum) := sqrt (‖k‖^2+m^2)
def angle (m : ℝ) (k l : DiracMomentum) := (⟪k,l⟫+m^2)/(energy m k * energy m l)
def potential (F : ℝ → ℝ) (m b r : ℝ) := log (sqrt (r^2+m^2)/(b*F (r^2)))

variable {m b : ℝ} {F : ℝ → ℝ} {k l : DiracMomentum}

theorem energy_sq (m : ℝ) (k : DiracMomentum) :
    energy m k ^ 2 = ‖k‖^2 + m^2 := sq_sqrt (by positivity)

theorem energy_pos (hm : 0 < m) (k : DiracMomentum) : 0 < energy m k :=
  sqrt_pos.mpr (by positivity)

theorem inverse (hm : 0 < m) (hk : 0 < F (‖k‖^2)) :
    invLine F m k * line F m k = 1 := by
  rw [invLine,line,smul_mul_smul,inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hk.ne'),
    one_smul,freeDiracSymbol_mul_propagator hm]

theorem trace_ratio (hm : 0 < m) (hb : 0 < b) (hk : 0 < F (‖k‖^2))
    (hl : 0 < F (‖l‖^2)) :
    Matrix.trace (invLine F m l * line F m k) =
      ((4*angle m k l * exp (potential F m b ‖l‖ - potential F m b ‖k‖) : ℝ) : ℂ) := by
  have hu (p : DiracMomentum) (hp : 0 < F (‖p‖^2)) :
      exp (potential F m b ‖p‖) = energy m p / (b * F (‖p‖^2)) :=
    exp_log (div_pos (energy_pos hm _) (mul_pos hb hp))
  rw [exp_sub,hu _ hk,hu _ hl,invLine,line,smul_mul_smul,Matrix.trace_smul,
    freeDirac_mixed_trace,smul_eq_mul,←Complex.ofReal_inv,←Complex.ofReal_mul,
    ←Complex.ofReal_mul,Complex.ofReal_inj,← energy_sq]
  have := energy_pos hm k
  have := energy_pos hm l
  unfold angle
  field_simp

theorem cosine_probe {G : Vertex} (hw : Compatible F m G)
    (hm : 0 < m) (hb : 0 < b) (hk : k ≠ 0) (hl : l ≠ 0)
    (hf : 0 < F (‖k‖^2)) (hg : 0 < F (‖l‖^2)) (e : ℝ) :
    probe F m e G (l-k) k l =
      ((8*e^2*(1-angle m k l * cosh (potential F m b ‖l‖ - potential F m b ‖k‖)) : ℝ) : ℂ) := by
  have rev : transferVertexContraction G (l-k) k l = invLine F m l - invLine F m k := by
    rw [← neg_sub k l]
    simp only [transferVertexContraction,PiLp.neg_apply,Complex.ofReal_neg,neg_smul,Finset.sum_neg_distrib]
    change -transferVertexContraction G (k-l) k l = _
    rw [hw _ _ hk hl,neg_sub]
  rw [probe_trace,hw _ _ hl hk,rev,doubleWard_matrix_identity _ _ _ _
    (inverse hm hf) (Matrix.mul_eq_one_comm.mp (inverse hm hf)) (inverse hm hg)]
  simp only [Matrix.trace_sub,Matrix.trace_add,Matrix.trace_smul,Matrix.trace_one,
    Fintype.card_fin,smul_eq_mul,trace_ratio hm hb hf hg,trace_ratio hm hb hg hf]
  have he : angle m l k = angle m k l := by unfold angle; rw [real_inner_comm l k,mul_comm]
  rw [he,cosh_eq,neg_sub]
  push_cast
  ring

theorem angle_deficit (hm : 0 < m) (k P : DiracMomentum) :
    1 - angle m k (k+P) =
    (‖P‖^2 - (energy m (k+P) - energy m k)^2)/(2*energy m k*energy m (k+P)) := by
  have hi := energy_pos hm k
  have ho := energy_pos hm (k+P)
  unfold angle
  rw [sub_sq,energy_sq,energy_sq,norm_add_sq_real,inner_add_right,real_inner_self_eq_norm_sq]
  field_simp
  ring

end UV.SectorPlane.RadialWard
