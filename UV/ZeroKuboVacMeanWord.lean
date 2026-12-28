import UV.ZeroKuboVacReadout
import UV.ZeroKuboVacLipschitz

/-! For each word, take the mean over white coordinates of the absolute error. Tonelli and the integrable signed-path envelope reduce this bound to pointwise convergence on each lifted polygon. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Vacuum

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.SectorPlane.OrderedTwoBandPath Real
open scoped RealInnerProductSpace ComplexConjugate ENNReal


variable {m σ g R a : ℝ} (hr : 0<R) (ha : 0<a) (hs : 0<σ)
    (hg : 2*|g|<m) (hR : 1≤R) (L q : ℝ) (k : ℕ)

def discrepancy (hr : 0<R) (ha : 0<a) (m σ g q : ℝ) (k n : ℕ) (P : Path k) (x : Sample) :=
  |signed m σ g R P| * oscillation hr ha q n P x

theorem disc_meas (m σ g : ℝ) (n : ℕ) :
    Measurable (Function.uncurry (discrepancy hr ha m σ g q k n)) :=
  ((signed_meas m σ g R _).abs.comp measurable_fst).mul (osc_meas hr ha q k n)

theorem disc_nn (m σ g : ℝ) (n : ℕ) (P : Path k) (x : Sample) :
    0≤discrepancy hr ha m σ g q k n P x := mul_nonneg (abs_nonneg _) (abs_nonneg _)

theorem disc_le (m σ g : ℝ) (n : ℕ) (P : Path k) (x : Sample) :
    ‖discrepancy hr ha m σ g q k n P x‖ ≤ |signed m σ g R P| * 2 := by
  rw [discrepancy,norm_mul,Real.norm_eq_abs,abs_abs,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (osc_bound ..) (abs_nonneg _)

include hs hg hR
theorem disc_int (n : ℕ) :
    Integrable (Function.uncurry (discrepancy hr ha m σ g q k n))
      ((words L R k).prod (white Key)) :=
  (((absolute hs hg hR L (2*k+1)).1.mul_const 2).comp_fst _).mono'
    (disc_meas hr ha q k m σ g n).aestronglyMeasurable (ae_of_all _ fun _ => disc_le ..)

theorem disc_limit :
    Tendsto (fun n => ∫ x,∫ P,discrepancy hr ha m σ g q k n P x ∂words L R k ∂white Key)
      atTop (𝓝 0) := by
  have he (n) := integral_integral_swap (f:=discrepancy hr ha m σ g q k n)
    (disc_int hr ha hs hg hR L q k n)
  simp_rw [←he]
  rw [show (0:ℝ)=(∫ _ : Path k,(0:ℝ) ∂words L R k) by simp]
  apply tendsto_integral_of_dominated_convergence (fun P => |signed m σ g R P| * 2)
  · exact fun n => (disc_int hr ha hs hg hR L q k n).integral_prod_left.aestronglyMeasurable
  · exact (absolute hs hg hR L (2*k+1)).1.mul_const _
  · intro n
    apply ae_of_all
    intro P
    simpa [measureReal_def] using norm_integral_le_of_norm_le_const
      (ae_of_all (white Key) (disc_le hr ha q k m σ g n P))
  apply ae_of_all
  intro P
  simp only [discrepancy,integral_const_mul]
  simpa only [mul_zero] using (osc_limit hr ha q P).const_mul |signed m σ g R P|

end UV.SlabPhoton.Vacuum
