import UV.PairDiracRepairLattice
import Mathlib.MeasureTheory.Integral.Pi

/-! Smooth charged endpoints need only square-summable Fourier amplitudes. Either endpoint may have its own transfer-dependent reciprocal-lattice translation. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff RealInnerProductSpace
namespace UV.FixedShell
open UV.SectorPlane UV.FurtherOptical Real

set_option maxHeartbeats 1600000

open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate

structure Test where
  val : Site → ℂ
  square : Summable (fun j => ‖val j‖^2)

def Test.cost (f : Test) := ∑' j,‖f.val j‖^2

theorem Test.nonneg (f : Test) : 0≤f.cost := tsum_nonneg fun j => sq_nonneg ‖f.val j‖

def cover (f g : Test) (p q j : Site) := ‖f.val (j+p)‖^2 + ‖g.val (j+q)‖^2

theorem cover_bound (f g : Test) (p q j : Site) :
    ‖f.val (j+p)‖*‖g.val (j+q)‖ ≤ cover f g p q j := by
  unfold cover
  nlinarith [sq_nonneg (‖f.val (j+p)‖-‖g.val (j+q)‖),sq_nonneg ‖f.val (j+p)‖,
    sq_nonneg ‖g.val (j+q)‖]

theorem cover_sum (f g : Test) (p q : Site) :
    Summable (cover f g p q) ∧ (∑' j, cover f g p q j) = f.cost + g.cost := by
  have h : Summable (fun j => ‖f.val (j+p)‖^2) :=
    f.square.comp_injective (Equiv.addRight p).injective
  have k : Summable (fun j => ‖g.val (j+q)‖^2) :=
    g.square.comp_injective (Equiv.addRight q).injective
  refine ⟨h.add k, (h.tsum_add k).trans ?_⟩
  exact congrArg₂ (· + ·) ((Equiv.addRight p).tsum_eq (fun j => ‖f.val j‖^2))
    ((Equiv.addRight q).tsum_eq (fun j => ‖g.val j‖^2))

def lastVertex (X : Type) [MeasurableSpace X] (T : ℝ) : Vertex X T where
  val _ _ _ := 1
  mass _ _ := 1
  nonneg _ _ := zero_le_one
  bound _ _ _ _ := (norm_one : ‖(1:Spin)‖ = 1).le
  meas _ := measurable_const

theorem last_bound (X : Type) [MeasurableSpace X] (T : ℝ) :
    BoundedSite (lastVertex X T) (fun _ => 1) := fun _ _ => le_rfl

variable {Y : Type} [MeasurableSpace Y] {ν : Measure Y} [IsFiniteMeasure ν]

theorem absolute_finite {f : Y → ℂ} {B : ℝ} (h : Measurable f)
    (hb : ∀ y, ‖f y‖ ≤ B) : Absolute ν f (ν.real univ * B) := by
  have hi : Integrable f ν := (integrable_const B).mono' h.aestronglyMeasurable
    (ae_of_all _ hb)
  refine ⟨hi,(integral_mono hi.norm (integrable_const B) hb).trans_eq ?_⟩
  rw [integral_const,smul_eq_mul]

theorem two_tests (f g : Test) (p q : Site) {A : Site × Y → ℂ}
    (h : Measurable A) (C : ℝ) (hc : 0≤C)
    (hb : ∀ j y, ‖A (j,y)‖ ≤ ‖f.val (j+p)‖*‖g.val (j+q)‖*C) :
    Absolute (Measure.count.prod ν) A (ν.real univ*(f.cost+g.cost)*C) := by
  obtain ⟨hs,he⟩ := cover_sum f g p q
  have hm := (hs.mul_left (ν.real univ)).mul_right C
  have ha : Absolute (Measure.count.prod ν) A (∑' j,ν.real univ*cover f g p q j*C) := by
    apply absolute_lattice h hm
    intro j
    rw [mul_assoc]
    exact absolute_finite (h.comp (measurable_const.prodMk measurable_id))
      (fun y => (hb j y).trans (mul_le_mul_of_nonneg_right (cover_bound f g p q j) hc))
  rw [tsum_mul_right,tsum_mul_left,he] at ha
  exact ha

end UV.FixedShell
