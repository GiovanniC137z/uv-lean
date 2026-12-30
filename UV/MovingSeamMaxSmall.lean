import UV.MovingSeamMaxGrid
import UV.MovingSeamMaxAbsorb

/-! Elementary closure rules for bounded measurable real observables. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.MovingChargedDepth.Maximal

set_option maxHeartbeats 1300000

variable {s x y z v r R : ℝ}

variable {Ω A : Type} [MeasurableSpace Ω] [MeasurableSpace A]
  {f g : Ω → ℝ}

structure Small (f : Ω → ℝ) : Prop where
  m : Measurable f
  cap : ∃ C : ℝ, ∀ x, |f x| ≤ C

theorem Small.integrable (hf : Small f) (μ : Measure Ω) [IsFiniteMeasure μ] :
    Integrable f μ := by
  obtain ⟨C,hC⟩ := hf.cap
  exact Integrable.of_bound hf.m.aestronglyMeasurable C (ae_of_all _ fun x => by
    rw [Real.norm_eq_abs]; exact hC x)

theorem Small.bound (hf : Small f) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |f x| ≤ C := by
  obtain ⟨C,h⟩ := hf.cap
  exact ⟨|C|,abs_nonneg _,fun x => (h x).trans (le_abs_self _)⟩

theorem Small.comp (hf : Small f) {u : A → Ω} (hu : Measurable u) :
    Small (fun x => f (u x)) := by
  obtain ⟨C,h⟩ := hf.cap
  exact ⟨hf.m.comp hu,C,fun x => h (u x)⟩

theorem constant (x : ℝ) : Small (fun _ : Ω => x) :=
  ⟨measurable_const,|x|,fun _ => le_rfl⟩

theorem Small.add (hf : Small f) (hg : Small g) : Small (fun x => f x+g x) := by
  obtain ⟨C,h⟩ := hf.cap
  obtain ⟨B,l⟩ := hg.cap
  exact ⟨hf.m.add hg.m,C+B,fun x => (abs_add_le _ _).trans (add_le_add (h x) (l x))⟩

theorem Small.sub (hf : Small f) (hg : Small g) : Small (fun x => f x-g x) := by
  obtain ⟨C,h⟩ := hf.cap
  obtain ⟨B,l⟩ := hg.cap
  exact ⟨hf.m.sub hg.m,C+B,fun x => (abs_sub _ _).trans (add_le_add (h x) (l x))⟩

theorem Small.mul (hf : Small f) (hg : Small g) : Small (fun x => f x*g x) := by
  obtain ⟨C,hC,h⟩ := hf.bound
  obtain ⟨B,l⟩ := hg.cap
  exact ⟨hf.m.mul hg.m,C*B,fun x => (abs_mul _ _).trans_le (mul_le_mul (h x)
    (l x) (abs_nonneg _) hC)⟩

theorem Small.abs (hf : Small f) : Small (fun x => |f x|) := by
  obtain ⟨C,h⟩ := hf.cap
  exact ⟨hf.m.abs,C,fun x => (abs_abs _).trans_le (h x)⟩

theorem Small.pow (hf : Small f) (k : ℕ) : Small (fun x => f x ^ k) := by
  obtain ⟨C,h⟩ := hf.cap
  exact ⟨hf.m.pow_const _,C^k,fun x => (abs_pow _ _).trans_le
    (pow_le_pow_left₀ (abs_nonneg _) (h x) k)⟩

theorem Small.rpow (hf : Small f) (hs : 0 ≤ s) : Small (fun x => |f x| ^ s) := by
  obtain ⟨C,h⟩ := hf.cap
  refine ⟨hf.m.abs.pow_const _,C^s,fun x => ?_⟩
  dsimp only
  rw [abs_of_nonneg (by positivity)]
  exact Real.rpow_le_rpow (abs_nonneg _) (h x) hs

theorem Small.rpow_nn (hf : Small f) (hs : 0 ≤ s) (hn : ∀ x, 0 ≤ f x) :
    Small (fun x => f x ^ s) := by
  simpa only [abs_of_nonneg (hn _)] using hf.rpow hs

theorem Small.side (hf : Small f) : Small (fun x => Maximal.side (f x)) := by
  exact ⟨Measurable.ite (measurableSet_le measurable_const hf.m) measurable_const
    measurable_const,1,fun x => (side_abs _).le⟩

end UV.MovingChargedDepth.Maximal
