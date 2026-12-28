import UV.ZeroBoxFamily
import Mathlib.MeasureTheory.Integral.Prod

/-! Absolute mixed difference estimates for independent real coordinates. All translations commute and leave auxiliary parameters unchanged. -/

noncomputable section
open MeasureTheory Filter Set UV.SectorPlane
open scoped Topology
namespace UV.BoxLimit

set_option maxHeartbeats 1200000

local notation "V" => OSFourSpace

variable {Q I : Type*} [MeasurableSpace Q] {τ : I → ℝ → Q → Q}
  {k : ℕ} {A B : ℝ} {f g : Q → ℂ}

structure Translations (τ : I → ℝ → Q → Q) : Prop where
  zero : ∀ i s,τ i 0 s=s
  commute : ∀ i j a b s,τ i a (τ j b s)=τ j b (τ i a s)
  meas : ∀ i,Measurable (fun z : ℝ × Q => τ i z.1 z.2)

def delta (τ : I → ℝ → Q → Q) (i : I) (t : ℝ) (f : Q → ℂ) :=
  fun s => f (τ i t s)-f s

def Mixed (τ : I → ℝ → Q → Q) : ℕ → ℝ → (Q → ℂ) → Prop
  | 0,A,f => ∀ s,‖f s‖≤A
  | k+1,A,f => (∀ s,‖f s‖≤A) ∧ ∀ i t,Mixed τ k (A*‖t‖) (delta τ i t f)

omit [MeasurableSpace Q] in
theorem Mixed.bound (h : Mixed τ k A f) : ∀ s,‖f s‖≤A := by
  cases k with
  | zero => exact h
  | succ => exact h.1

omit [MeasurableSpace Q] in
theorem Mixed.drop (h : Mixed τ (k+1) A f) : Mixed τ k A f := by
  induction k generalizing A f with
  | zero => exact h.1
  | succ k ih => exact ⟨h.1,fun j t => ih (h.2 j t)⟩

omit [MeasurableSpace Q] in
theorem Mixed.mono (h : Mixed τ k A f) (ht : A≤B) : Mixed τ k B f := by
  induction k generalizing f A B with
  | zero => exact fun s => (h.bound s).trans ht
  | succ k ih =>
    exact ⟨fun s => (h.bound s).trans ht,fun i t =>
      ih (h.2 i t) (mul_le_mul_of_nonneg_right ht (norm_nonneg _))⟩

theorem Mixed.shift (h : Mixed τ k A f) (ha : Translations τ) (i : I) (t : ℝ) :
    Mixed τ k A (fun s => f (τ i t s)) := by
  induction k generalizing f A with
  | zero => exact fun _ => h.bound _
  | succ k ih =>
    refine ⟨fun _ => h.bound _,fun j a => ?_⟩
    have he : delta τ j a (fun s => f (τ i t s)) = fun s => delta τ j a f (τ i t s) := by
      funext s
      exact congrArg (fun z => f z-f (τ i t s)) (ha.commute i j t a s)
    rw [he]
    exact ih (h.2 j a)

omit [MeasurableSpace Q] in
theorem Mixed.scale (h : Mixed τ k A f) (t : ℝ) :
    Mixed τ k (A*‖t‖) (fun s => t • f s) := by
  induction k generalizing f A with
  | zero =>
    intro s
    rw [norm_smul,mul_comm]
    exact mul_le_mul_of_nonneg_right (h.bound _) (norm_nonneg _)
  | succ k ih =>
    refine ⟨fun s => ?_,fun i a => ?_⟩
    · rw [norm_smul,mul_comm]
      exact mul_le_mul_of_nonneg_right (h.bound _) (norm_nonneg _)
    have he : delta τ i a (fun s => t • f s) = fun s => t • delta τ i a f s := by
      funext s
      exact (smul_sub t _ _).symm
    rw [he,mul_right_comm A]
    exact ih (h.2 i a)

theorem average_mixed {T : Type*} [MeasurableSpace T] {μ : Measure T} [IsProbabilityMeasure μ]
    (ha : Translations τ) (F : T → Q → ℂ)
    (hm : Measurable (fun z : T × Q => F z.1 z.2)) (h : ∀ t,Mixed τ k A (F t)) :
    Mixed τ k A (fun s => ∫ t,F t s ∂μ) := by
  induction k generalizing F A with
  | zero =>
    intro s
    simpa using norm_integral_le_of_norm_le_const
      (μ:=μ) (ae_of_all _ fun t => (h t).bound s)
  | succ k ih =>
    refine ⟨fun s => ?_,fun i a => ?_⟩
    · simpa using norm_integral_le_of_norm_le_const
        (μ:=μ) (ae_of_all _ fun t => (h t).bound s)
    have hi (s : Q) : Integrable (fun t => F t s) μ :=
      (integrable_const A).mono' (hm.comp
        (measurable_id.prodMk measurable_const)).aestronglyMeasurable
        (ae_of_all _ fun t => (h t).bound s)
    have he : delta τ i a (fun s => ∫ t,F t s ∂μ) =
        fun s => ∫ t,delta τ i a (F t) s ∂μ := by
      funext s
      exact (integral_sub (hi _) (hi _)).symm
    rw [he]
    exact ih (fun t => delta τ i a (F t))
      ((hm.comp (measurable_fst.prodMk ((ha.meas i).comp
        (measurable_const.prodMk measurable_snd)))).sub hm) (fun t => (h t).2 i a)

end UV.BoxLimit