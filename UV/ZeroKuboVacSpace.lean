import UV.ContinueOrderedTorusShell
import UV.ContinueTwoBandFourierVertexCell
import UV.ContinueOrderedCurrent
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! Spatial modes on the actual half-open physical cell. Both signs of the lattice and both real quadratures will be used with Lebesgue normalization. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Vacuum

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.SectorPlane.OrderedTwoBandPath Real
open scoped RealInnerProductSpace ComplexConjugate ENNReal


abbrev Mode := {n : OrderedHopWinding // n ≠ 0}
def side (R : ℝ) := 2*π*R
def cube (R : ℝ) := twoBandTorusCell (side R) (side R) (side R)
def box (R : ℝ) : Measure Spatial := volume.restrict (cube R)
def vol (R : ℝ) := (box R).real univ
def unitMass (R : ℝ) := (√(vol R))⁻¹
def full (R : ℝ) := (volume : Measure ℝ).prod (box R)
def slab (L R : ℝ) := twoBandSlabMeasure L (side R) (side R) (side R)
def p (R : ℝ) (k : Mode) := orderedTorusMomentum (fun _ => 1/R) k.val
def freq (R : ℝ) (k : Mode) := ‖p R k‖
def gain (R a : ℝ) (k : Mode) := exp (-a*freq R k)
def harmonic (R : ℝ) (k : Mode) := spatialWave (p R k)

variable {R : ℝ} (hr : 0<R)
theorem slab_prod (L R : ℝ) :
    slab L R=(volume.restrict (Icc (-L) L)).prod (box R) := by
  rw [box,Measure.prod_restrict]
  rfl

theorem mass (R : ℝ) : volume (cube R)=ENNReal.ofReal (side R)^3 := by
  let A := Set.univ.pi (fun _ : Fin 3 => Ico (0:ℝ) (side R))
  have he : cube R = (@WithLp.ofLp 2 (Fin 3 → ℝ)) ⁻¹' A := by
    ext x
    simp [cube,twoBandTorusCell,A,Fin.forall_fin_succ]
  have hm : MeasurableSet A := MeasurableSet.univ_pi (fun _ => measurableSet_Ico)
  rw [he,(PiLp.volume_preserving_ofLp (Fin 3)).measure_preimage hm.nullMeasurableSet]
  simp [A,Real.volume_pi_Ico]

instance (R : ℝ) : IsFiniteMeasure (box R) := by
  apply isFiniteMeasure_restrict.mpr
  rw [mass]
  finiteness

instance (R : ℝ) : SFinite (full R) := by unfold full;infer_instance
instance (L R : ℝ) : IsFiniteMeasure (slab L R) := by unfold slab;infer_instance

include hr
theorem side_pos : 0<side R := by unfold side;positivity
theorem vol_eq : vol R=side R ^ 3 := by
  rw [vol,measureReal_def,box,Measure.restrict_apply_univ,mass,ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (side_pos hr).le]

theorem vol_pos : 0<vol R := by rw [vol_eq hr];exact pow_pos (side_pos hr) _

theorem normalize : unitMass R^2 * vol R=1 := by
  rw [unitMass,inv_pow,Real.sq_sqrt (vol_pos hr).le,inv_mul_cancel₀ (vol_pos hr).ne']

theorem freq_gap (k : Mode) : 1/R ≤ freq R k :=
  ordered_torus_gap (one_div_pos.mpr hr) (fun _ => le_rfl) k.property

theorem freq_pos (k : Mode) : 0<freq R k :=
  (one_div_pos.mpr hr).trans_le (freq_gap hr k)

theorem freq_inv (k : Mode) : 1/freq R k ≤ R := by
  rw [div_le_iff₀ (freq_pos hr _),mul_comm,←div_le_iff₀ hr]
  exact freq_gap hr k

omit hr in
theorem gain_le {a : ℝ} (ha : 0<a) (k : Mode) : gain R a k≤1 :=
  exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha.le) (norm_nonneg _))

end UV.SlabPhoton.Vacuum
