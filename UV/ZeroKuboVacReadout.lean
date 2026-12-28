import UV.ZeroKuboVacJoint
import UV.ZeroKuboVacFinite

/-! Observable versions and boundedness of the real closed-word logarithm for the full free sample and for each projection. The absolute word estimate depends only on the matter parameters and the volume. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Vacuum

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.SectorPlane.OrderedTwoBandPath Real
open scoped RealInnerProductSpace ComplexConjugate ENNReal


abbrev View := ∀ k : ℕ,Path k × Sample → ℝ
def good (V : View) := ∀ k,Measurable (V k)
def atSample (V : View) (x : Sample) : Lines := fun k P => V k (P,x)
def view (V : View) (m σ g R L q : ℝ) (x : Sample) := logAt m σ g R L q (atSample V x)
def seriesTerm (V : View) (m σ g R L q : ℝ) (k : ℕ) (x : Sample) :=
  contribution m σ g R L q (atSample V x k)
def limited {R : ℝ} (hr : 0<R) (a : ℝ) (n : ℕ) : View := fun _ => truncated hr a n
def matter {R a : ℝ} (hr : 0<R) (ha : 0<a) (m σ g L q : ℝ) (x : Sample) :=
  exp (view (actual hr ha) m σ g R L q x)

variable {V : View} (hv : good V)
    {m σ g R a : ℝ} (hr : 0<R) (ha : 0<a) (hs : 0<σ)
    (hg : 2*|g|<m) (hR : 1≤R) (L q : ℝ)

theorem limited_good (a : ℝ) (n : ℕ) : good (limited hr a n) :=
  fun k => partial_meas hr a k n

theorem restore (m σ g a : ℝ) (n : ℕ) (x : Sample) :
    view (limited hr a n) m σ g R L q x = logProj hr m σ g a L q n x := by
  have he : atSample (limited hr a n) x = observed hr a (cut (panels n) x) := by
    funext k P
    exact (cut_read hr a x n P).symm
  rw [view,he];rfl

include hv
theorem at_meas (x : Sample) : phases (atSample V x) :=
  fun k => (hv k).comp (measurable_id.prodMk measurable_const)

theorem term_meas (m σ g R : ℝ) (k : ℕ) : Measurable (seriesTerm V m σ g R L q k) := by
  have hm : Measurable (fun p : Path k × Sample =>
      signed m σ g R p.1 * cos (q * V k p)) :=
    ((signed_meas m σ g R _).comp measurable_fst).mul ((measurable_const.mul (hv k)).cos)
  exact (hm.stronglyMeasurable.integral_prod_left' (μ:=words L R k)).measurable.div_const _

include hs hg hR
theorem view_meas : Measurable (view V m σ g R L q) := by
  apply Measurable.neg
  apply measurable_of_tendsto_metrizable' (atTop : Filter (Finset ℕ))
    (f:=fun s x => ∑ i∈s,seriesTerm V m σ g R L q i x)
    (fun s => Finset.measurable_sum _ fun i _ => term_meas hv L q m σ g R i)
  exact tendsto_pi_nhds.mpr fun x => (series_sum hs hg hR L q (at_meas hv x)).hasSum

theorem view_bound (x : Sample) :
    |view V m σ g R L q x| ≤ radius m σ g R L :=
  log_abs hs hg hR L q (at_meas hv x)

theorem view_int : Integrable (view V m σ g R L q) (white Key) :=
  (integrable_const _).mono' (view_meas hv hs hg hR L q).aestronglyMeasurable
    (ae_of_all _ fun x => (Real.norm_eq_abs _).le.trans (view_bound hv hs hg hR L q x))

theorem term_bound (k : ℕ) (x : Sample) :
    ‖seriesTerm V m σ g R L q k x‖ ≤ capacity L R * price m σ g R k :=
  cycle_le hs hg hR L q (at_meas hv x k)

theorem term_int (k : ℕ) : Integrable (seriesTerm V m σ g R L q k) (white Key) :=
  (integrable_const _).mono' (term_meas hv L q m σ g R k).aestronglyMeasurable
    (ae_of_all _ (term_bound hv hs hg hR L q k))

end UV.SlabPhoton.Vacuum
