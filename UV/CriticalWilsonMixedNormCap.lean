import UV.CriticalWilsonTable
import UV.CriticalWilsonChordLaw
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-! Nonnegative moment bounds with the precise real exponent. Values may be infinite before the integrable estimates have been proved. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace RealInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.CriticalWilson.MixedNorm

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.HeatLinkMarks UV.RelativeSoft UV.BoundedHop
open UV.WilsonCharge ProbabilityTheory
open scoped NNReal
variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y}
variable {p : ℝ} {f g : X → ℝ≥0∞} {c d : ℝ≥0∞}

structure Cap (μ : Measure X) (p : ℝ) (f : X → ℝ≥0∞) (c : ℝ≥0∞) : Prop where
  meas : Measurable f
  bound : (∫⁻ x, f x ^ p ∂μ) ≤ c^p

theorem Cap.upper (h : Cap μ p f c) (u : c ≤ d) (hp : 0 ≤ p) : Cap μ p f d :=
  ⟨h.meas,h.bound.trans (ENNReal.rpow_le_rpow u hp)⟩

theorem Cap.dom (h : Cap μ p f c) (hg : Measurable g) (b : ∀ x, g x ≤ f x)
    (hp : 0 ≤ p) : Cap μ p g c :=
  ⟨hg,(lintegral_mono fun x => ENNReal.rpow_le_rpow (b x) hp).trans h.bound⟩

theorem Cap.root (h : Cap μ p f c) (hp : 0 < p) :
    (∫⁻ x, f x ^ p ∂μ) ^ (1/p) ≤ c := by
  rw [one_div]
  exact (ENNReal.rpow_le_rpow h.bound (by positivity : 0 ≤ p⁻¹)).trans_eq
    (ENNReal.rpow_rpow_inv hp.ne' _)

theorem Cap.mul (h : Cap μ p f c) (t : ℝ≥0∞) (hp : 0 ≤ p) :
    Cap μ p (fun x => t*f x) (t*c) := by
  refine ⟨measurable_const.mul h.meas,?_⟩
  simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hp]
  rw [lintegral_const_mul _ ((h.meas.pow_const p))]
  exact mul_le_mul_left' h.bound _

theorem Cap.add (h : Cap μ p f c) (k : Cap μ p g d) (hp : 1 ≤ p) :
    Cap μ p (fun x => f x+g x) (c+d) := by
  refine ⟨h.meas.add k.meas,?_⟩
  have v := zero_lt_one.trans_le hp
  apply (ENNReal.rpow_le_rpow_iff (by positivity : 0 < 1/p)).mp
  rw [one_div,ENNReal.rpow_rpow_inv v.ne']
  have b := ENNReal.lintegral_Lp_add_le (μ:=μ) h.meas.aemeasurable k.meas.aemeasurable hp
  rw [← one_div]
  exact b.trans (add_le_add (h.root v) (k.root v))

theorem Cap.const [IsProbabilityMeasure μ] (p : ℝ) (c : ℝ≥0∞) :
    Cap μ p (fun _ => c) c :=
  ⟨measurable_const,by simp⟩

theorem Cap.nat {n : ℕ} (h : Cap μ ((n:ℝ)*p) f c) :
    Cap μ p (fun x => f x^n) (c^n) := by
  refine ⟨h.meas.pow_const n,?_⟩
  have a := h.bound
  simp_rw [ENNReal.rpow_mul,ENNReal.rpow_natCast] at a
  exact a

theorem Cap.two (h : Cap μ (2*p) f c) :
    Cap μ p (fun x => f x^2) (c^2) :=
  Cap.nat (by simpa using h : Cap μ (((2:ℕ):ℝ)*p) f c)

theorem Cap.of_two (h : Cap μ p (fun x => f x^2) (c^2)) (hf : Measurable f) :
    Cap μ (2*p) f c := by
  refine ⟨hf,?_⟩
  simp_rw [ENNReal.rpow_mul,ENNReal.rpow_two]
  exact h.bound


end UV.CriticalWilson.MixedNorm
