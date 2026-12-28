import UV.PairDiracRepairReturn
import UV.PairDiracRepairVariationSeries

/-! The hole boundary signal is the genuine evolved signal. Its determinant is the background determinant times the full finite-source determinant, for every real background hopping. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff RealInnerProductSpace
namespace UV.FixedShell
open UV.SectorPlane UV.FurtherOptical Real

set_option maxHeartbeats 1600000

open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate

open Matrix

theorem compress_back (p : Fibre) {T : ℝ} (hT : 0≤T) (s : ℝ) :
    compressed p T * ((closing p T:ℂ)⁻¹ • (hole * evol p (T-s))) =
      hole * evol p (T-s) := by
  have hh : hole * evol p T * hole = (closing p T:ℂ) • hole :=
    (repair_slab_hole_endpoint p.hm p.ht.le hT p.g p.k).1
  have hn : (closing p T:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
    (zero_lt_one.trans_le (closing_pos p hT).1).ne'
  rw [compressed,hh,mul_smul_comm,←mul_assoc,add_mul,particle_hole,zero_add,
    smul_mul_assoc,hole_sq,smul_mul_assoc,inv_smul_smul₀ hn]

namespace Grid
variable {I J : Type} [DecidableEq J] [Fintype J] (r : Grid I J) {T : ℝ}

theorem finish_eq (ht : 0≤T) : r.base T * r.back T = r.finish T := by
  ext i j
  rw [Matrix.mul_apply,Fintype.sum_prod_type]
  rw [Finset.sum_eq_single i.1]
  · by_cases he : r.site j = i.1
    · rw [finish,Matrix.of_apply,if_pos he,←compress_back _ ht,Matrix.mul_apply]
      exact Finset.sum_congr rfl fun k _ => by simp [base,back,he]
    simp [base,back,finish,he]
  · intro k _ hk
    simp [base,Ne.symm hk]
  · simp

variable [Fintype I] [DecidableEq I]

theorem transfer_det (ht : 0≤T) {V : Sq I} (hv : LocalTime r.time V) :
    (boundaryMatrix (r.base T) r.past V r.start (r.finish T)).det =
      (r.base T).det * (1+r.kernel T*V).det := by
  rw [←r.finish_eq ht,pulse_determinant r.past_retarded hv,r.kernel_eq T ht]

end Grid

end UV.FixedShell
