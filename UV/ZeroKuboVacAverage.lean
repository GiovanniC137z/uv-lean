import UV.ZeroKuboVacMeanWord

/-! Removing projections in one closed word in L¹ of the white noise. The weight remains at its original finite charge and includes every winding. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Vacuum

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.SectorPlane.OrderedTwoBandPath Real
open scoped RealInnerProductSpace ComplexConjugate ENNReal


variable {m σ g R a : ℝ} (hr : 0<R) (ha : 0<a) (hs : 0<σ)
    (hg : 2*|g|<m) (hR : 1≤R) (L q : ℝ) (k : ℕ)

def gap (hr : 0<R) (ha : 0<a) (m σ g L q : ℝ) (n k : ℕ) (x : Sample) :=
  seriesTerm (limited hr a n) m σ g R L q k x - seriesTerm (actual hr ha) m σ g R L q k x

include hs hg hR
theorem gap_int (n : ℕ) : Integrable (gap hr ha m σ g L q n k) (white Key) :=
  (term_int (limited_good hr a n) hs hg hR L q k).sub
    (term_int (exact_meas hr ha) hs hg hR L q k)

theorem gap_le (n : ℕ) (x : Sample) :
    ‖gap hr ha m σ g L q n k x‖ ≤ 2*capacity L R * price m σ g R k := by
  unfold gap
  apply (norm_sub_le ..).trans
  rw [mul_assoc,two_mul]
  exact add_le_add (term_bound (limited_good hr a n) hs hg hR L q k x)
    (term_bound (exact_meas hr ha) hs hg hR L q k x)

theorem gap_limit :
    Tendsto (fun n => ∫ x,‖gap hr ha m σ g L q n k x‖ ∂white Key) atTop (𝓝 0) := by
  apply squeeze_zero (fun _ => integral_nonneg fun _ => norm_nonneg _) _
    (disc_limit hr ha hs hg hR L q k)
  intro n
  apply integral_mono (gap_int hr ha hs hg hR L q k n).norm
    (disc_int hr ha hs hg hR L q k n).integral_prod_right
  intro x
  let u := atSample (limited hr a n) x k
  let v := atSample (actual hr ha) x k
  have hu : Measurable u := at_meas (limited_good hr a n) x k
  have hv : Measurable v := at_meas (exact_meas hr ha) x k
  change ‖contribution m σ g R L q u-contribution m σ g R L q v‖≤_
  rw [contribution,contribution,←sub_div,←integral_sub (real_int hs hg hR L q hu)
    (real_int hs hg hR L q hv)]
  apply (divide_down ..).trans
  apply (norm_integral_le_integral_norm _).trans_eq
  apply integral_congr_ae
  apply ae_of_all
  intro P
  change ‖realPart m σ g R q u P-realPart m σ g R q v P‖=discrepancy hr ha m σ g q k n P x
  simp only [realPart,←mul_sub,Real.norm_eq_abs,abs_mul]
  rfl

end UV.SlabPhoton.Vacuum
