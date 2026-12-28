import UV.ZeroBackgroundMarks

/-! All directional derivatives of the ordinary vacuum are
bounded independently of the original real Wilson field. -/

noncomputable section
open MeasureTheory Filter Real UV.SectorPlane UV.HeatLinkMarks UV.RelativeSoft.Chord
open UV.BoundedHop UV.WilsonCharge UV.CellSpectrum
open scoped RealInnerProductSpace ContDiff Topology
namespace UV.PhysicalShift

set_option maxHeartbeats 1400000

local notation "V" => OSFourSpace
variable (b : NormalReciprocalBasis) {σ : ℝ} (hs : 0 < σ) (F G : UV.BoundedHop.Field) (w : ℝ)

variable {I : Type} [Countable I] (d : HilbertBasis I ℂ (SpinSpace b)) (m : ℝ)

def dressedTable (n : ℕ) (e : ℝ) : TraceKernel I :=
  (0,(m:ℂ)⁻¹ • table (spinVolume b) d (fieldKernel b hs F G w n e))

theorem dressed_deriv (n : ℕ) (e : ℝ) :
    HasDerivAt (dressedTable b hs F G w d m n) (dressedTable b hs F G w d m (n+1) e) e := by
  have ht := differentiate (table (spinVolume b) d) ((spinVolume b).real Set.univ)
    (fun K => table_bound (spinVolume b) d K)
    (table_difference (spinVolume b) d) (fieldKernel b hs F G w n) (fieldKernel b hs F G w (n+1) e) e
    (3 * F.M^(n+2) * UV.BoundedHop.cost b hs (n+2))
    (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg F.hm _)) (UV.BoundedHop.cost_nonneg ..))
    (fun a x y => field_error b hs F G w n e a x.1 y.1 x.2 y.2)
  exact (hasDerivAt_const e (0:ℂ)).prodMk (ht.const_smul (m:ℂ)⁻¹)


theorem dressed_jet_bound (n : ℕ) (e : ℝ) :
    ‖dressedTable b hs F G w d m n e‖ ≤ tableCost b hs m n * F.M^n := by
  rw [dressedTable,Prod.norm_def,norm_zero,max_eq_right (norm_nonneg _),norm_smul]
  exact (mul_le_mul_of_nonneg_left (table_bound (spinVolume b) d (fieldKernel b hs F G w n e))
    (norm_nonneg _)).trans_eq (by simp only [fieldKernel,tableCost]; ring)

theorem dressed_smooth :
    ContDiff ℝ ∞ (dressedTable b hs F G w d m 0) ∧
    ∀ n, iteratedDeriv n (dressedTable b hs F G w d m 0) = dressedTable b hs F G w d m n :=
  iterated_family _ (dressed_deriv b hs F G w d m)


variable [DecidableEq I]

def shiftedValue := restoredHS ∘ dressedTable b hs F G w d m 0

def probeCost (M : ℝ) (n : ℕ) :=
  responseConstant (tableCost b hs m 0) n *
    markScale (fun k => tableCost b hs m k * M^k) n ^ n

theorem value_smooth :
    ContDiff ℝ ∞ (shiftedValue b hs F G w d m) :=
  (smooth_restored_weight (dressed_smooth b hs F G w d m).1).1

theorem value_bound (n : ℕ) (t : ℝ) :
    ‖iteratedDeriv n (shiftedValue b hs F G w d m) t‖ ≤ probeCost b hs m F.M n := by
  obtain ⟨hd,hj⟩ := dressed_smooth b hs F G w d m
  have H (k : ℕ) : ‖iteratedDeriv k (dressedTable b hs F G w d m 0) t‖ ≤
      tableCost b hs m k * F.M^k := by
    rw [hj]
    exact dressed_jet_bound b hs F G w d m k t
  simpa only [shiftedValue,probeCost,pow_zero,mul_one] using (real_charge_cauchy_bound hd t n H).2

end UV.PhysicalShift