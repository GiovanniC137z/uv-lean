import UV.ZeroKuboMarkCost

/-! The full marked winding sum exists at every shift. The rough bound involving the background amplitude is used only to justify summation and integration on a fixed torus. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton.Periodic

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.HeatLinkMarks
open scoped ENNReal RealInnerProductSpace


open UV.BoundedHop UV.RelativeSoft.Chord
variable {R a : ℝ} {hr : 0<R} (B : Connection (frame hr)) (e : ℝ) (o x u : V)

def price (a : ℝ) (v : Net (frame hr)) (y : V) :=
  liftSize a (path x u v) * (e*link R B.A o x u (path x u v) y)^2

def toll (a : ℝ) (y : V) := ∑' v,price B e o x u a v y

theorem price_nn (v : Net (frame hr)) (y : V) : 0≤price B e o x u a v y :=
  mul_nonneg (lift_nn ..) (sq_nonneg _)

def armLimit (R : ℝ) (o x u : V) := ‖arm R (x-o)‖+‖arm R (u-o)‖

theorem link_size (z y : V) :
    |link R B.A o x u z y| ≤ B.M*‖z‖+B.M*armLimit R o x u := by
  have h (p : V) : |anchor R B.A o p y| ≤ ‖arm R (p-o)‖*B.M :=
    (abs_real_inner_le_norm ..).trans (mul_le_mul_of_nonneg_left (B.hb _) (norm_nonneg _))
  apply (abs_add_le ..).trans
  refine add_le_add (line_size B.hb (x+y) z) ?_
  apply (abs_sub ..).trans
  exact (add_le_add (h x) (h u)).trans_eq (by unfold armLimit;ring)

theorem link_series (hb : Spaced (frame hr)) (ha : 0<a) :
    ∃ g : Net (frame hr) → ℝ,Summable g ∧
      ∀ v y,‖price B e o x u a v y‖≤g v := by
  let D := armLimit R o x u
  let K := fun v : Net (frame hr) => liftSize a (path x u v)
  let C := 2*e^2*B.M^2
  have ht : Summable K := lift_sum _ ha (u-x)
  have h := ((folded_moment hb ha x u 2).1.add (ht.mul_left (D^2))).mul_left C
  refine ⟨_,h,?_⟩
  intro v y
  let z := path x u v
  rw [Real.norm_of_nonneg (price_nn ..)]
  have hh : link R B.A o x u z y ^ 2 ≤ 2*B.M^2*(‖z‖^2+D^2) := by
    rw [←sq_abs]
    refine (pow_le_pow_left₀ (abs_nonneg _) (link_size B o x u z y) 2).trans ?_
    change (B.M*‖z‖+B.M*D)^2 ≤ _
    nlinarith [sq_nonneg (B.M*(‖z‖-D))]
  change K v * (e*link R B.A o x u z y)^2 ≤ C * (‖z‖^2*K v+D^2*K v)
  rw [mul_pow]
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hh (sq_nonneg e))
    (show 0≤K v from lift_nn ..)).trans_eq
  unfold C;ring

theorem price_sum (hb : Spaced (frame hr)) (ha : 0<a) (y : V) :
    Summable (fun v => price B e o x u a v y) := by
  obtain ⟨g,hg,h⟩ := link_series B e o x u hb ha
  exact hg.of_norm_bounded (fun v => h v y)

theorem toll_int (hb : Spaced (frame hr)) (ha : 0<a) :
    Integrable (toll B e o x u a) (cellVolume (frame hr)) := by
  obtain ⟨g,hg,h⟩ := link_series B e o x u hb ha
  have hc (v) : Continuous (price B e o x u a v) :=
    continuous_const.mul ((continuous_const.mul (link_cont B o x u _)).pow 2)
  have ht : Continuous (toll B e o x u a) := continuous_tsum hc hg h
  apply bounded_int _ ht.aestronglyMeasurable (B:=∑' v,g v)
  intro y
  rw [← Real.norm_eq_abs]
  exact (norm_tsum_le_tsum_norm (price_sum B e o x u hb ha y).norm).trans
    ((price_sum B e o x u hb ha y).norm.tsum_le_tsum (fun v => h v y) hg)

end UV.SlabPhoton.Periodic
