import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic

/-! A finite-sample inequality for the magnetic spectral test.

Use the two frequencies y and 2y to test the Stieltjes kernel. The
argument works even if the total weight and first moment have not yet
been shown finite. Only the three actual resolvents are integrated.
The variable s is squared carrier frequency, x is positive squared
frequency, and the test says nothing about a static zero mode. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology

namespace UV.MagneticObstruction

def scaled (y s : ℝ) := y * (y + s)⁻¹

def witness (x y t a b : ℝ) := 2 * t * a - t ^ 2 * (x * (2 * a - b) + 2 * y * (b - a))

theorem test_kernel {x y s : ℝ} (hx : 0 < x) (hy : 0 < y) (hs : 0 ≤ s) (t : ℝ) :
    witness x y t (scaled y s) (scaled (2 * y) s) ≤ (x + s)⁻¹ := by
  have h0 : 0 ≤ scaled y s := by unfold scaled; positivity
  have h1 : scaled y s ≤ scaled (2 * y) s := by
    unfold scaled
    rw [← div_eq_mul_inv, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have h2 : x * (2 * scaled y s - scaled (2 * y) s) +
      2 * y * (scaled (2 * y) s - scaled y s) =
      (x + s) * (scaled y s * scaled (2 * y) s) := by
    unfold scaled
    field_simp
    ring
  rw [witness, h2]
  calc
    _ ≤ 2 * t * scaled y s - t ^ 2 * ((x + s) * (scaled y s * scaled y s)) := by
      exact sub_le_sub_left (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 h0)
          (by positivity)) (sq_nonneg _)) _
    _ ≤ _ := by
      rw [← one_div, le_div_iff₀ (by positivity : 0 < x + s)]
      nlinarith only [sq_nonneg (1 - t * scaled y s * (x + s))]

variable (ρ : Measure ℝ)

def response (x : ℝ) := ∫ s, (x + s)⁻¹ ∂ρ

def normalized (y : ℝ) := y * response ρ y

def defect (y : ℝ) := y * (1 - normalized ρ y)

theorem three_frequencies (hs : ∀ᵐ s ∂ρ, 0 ≤ s)
    (hi : ∀ x : ℝ, 0 < x → Integrable (fun s => (x + s)⁻¹) ρ)
    {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (t : ℝ) :
    witness x y t (normalized ρ y) (normalized ρ (2 * y)) ≤ response ρ x := by
  have ha : Integrable (scaled y) ρ := (hi y hy).const_mul y
  have hb : Integrable (scaled (2 * y)) ρ := (hi (2 * y) (by positivity)).const_mul (2 * y)
  have hc : Integrable (fun s => x * (2 * scaled y s - scaled (2 * y) s)) ρ :=
    ((ha.const_mul 2).sub hb).const_mul x
  have hd : Integrable (fun s => 2 * y * (scaled (2 * y) s - scaled y s)) ρ :=
    (hb.sub ha).const_mul (2 * y)
  have he : Integrable (fun s => t ^ 2 * (x * (2 * scaled y s - scaled (2 * y) s) +
      2 * y * (scaled (2 * y) s - scaled y s))) ρ :=
    (hc.add hd).const_mul (t ^ 2)
  have h : (∫ s, witness x y t (scaled y s) (scaled (2 * y) s) ∂ρ) ≤ response ρ x :=
    integral_mono_ae ((ha.const_mul (2 * t)).sub he) (hi x hx)
      (hs.mono fun _ h => test_kernel hx hy h t)
  have eq (u : ℝ) : (∫ s, scaled u s ∂ρ) = normalized ρ u := by
    unfold scaled normalized response
    rw [integral_const_mul]
  unfold witness at h
  rw [integral_sub (ha.const_mul (2 * t)) he, integral_const_mul, integral_const_mul,
    integral_add hc hd, integral_const_mul, integral_sub (ha.const_mul 2) hb,
    integral_const_mul, integral_const_mul, integral_sub hb ha, eq, eq] at h
  exact h

/-- Recover the Jensen lower envelope from the two tail coefficients
alone. No interchange with an integral of the unbounded mark s. -/
theorem lower (hs : ∀ᵐ s ∂ρ, 0 ≤ s)
    (hi : ∀ x : ℝ, 0 < x → Integrable (fun s => (x + s)⁻¹) ρ)
    {B x : ℝ} (hB : 0 ≤ B) (hx : 0 < x)
    (ha : Tendsto (normalized ρ) atTop (𝓝 1))
    (hd : Tendsto (defect ρ) atTop (𝓝 B)) :
    1 / (x + B) ≤ response ρ x := by
  have h2 : Tendsto (fun y : ℝ => 2 * y) atTop atTop :=
    tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 2)
  let t := 1 / (x + B)
  have hb : Tendsto (fun y : ℝ => normalized ρ (2 * y)) atTop (𝓝 1) := ha.comp h2
  have he : Tendsto (fun y : ℝ => defect ρ (2 * y)) atTop (𝓝 B) := hd.comp h2
  have hlim : Tendsto (fun y => witness x y t (normalized ρ y) (normalized ρ (2 * y)))
      atTop (𝓝 (2 * t * 1 - t ^ 2 * (x * (2 * 1 - 1) + (2 * B - B)))) := by
    have hid (y : ℝ) : 2 * y * (normalized ρ (2 * y) - normalized ρ y) =
        2 * defect ρ y - defect ρ (2 * y) := by unfold defect; ring
    simp only [witness, hid]
    exact (tendsto_const_nhds.mul ha).sub (tendsto_const_nhds.mul
      ((tendsto_const_nhds.mul ((tendsto_const_nhds.mul ha).sub hb)).add
        ((tendsto_const_nhds.mul hd).sub he)))
  have hl := le_of_tendsto hlim ((eventually_gt_atTop (0 : ℝ)).mono
    fun _ hy => three_frequencies ρ hs hi hx hy t)
  have hid : 2 * t * 1 - t ^ 2 * (x * (2 * 1 - 1) + (2 * B - B)) = 1 / (x + B) := by
    unfold t
    field_simp
    ring
  rw [hid] at hl
  exact hl

theorem gap {x b B ε d : ℝ} (hx : 0 < x) (hb : 0 < b) (hB : b ≤ B)
    (hd : 0 < d) (hε : ε < d * b) (hwidth : B ≤ b + ε) :
    (1 - d) / (x + b) < 1 / (x + B) := by
  have hp : 0 < B := hb.trans_le hB
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left hB hd.le, mul_pos hd hx]

/-- A strict bound almost everywhere on any open positive interval
suffices. The annular spread ε can depend on the nonzero charge. -/
theorem no_positive_representation {l u b B ε d : ℝ} (hl : 0 ≤ l) (hu : l < u)
    (hb : 0 < b) (hB : b ≤ B) (hd : 0 < d) (hε : ε < d * b)
    (hwidth : B ≤ b + ε) (hs : ∀ᵐ s ∂ρ, 0 ≤ s)
    (hi : ∀ x : ℝ, 0 < x → Integrable (fun s => (x + s)⁻¹) ρ)
    (ha : Tendsto (normalized ρ) atTop (𝓝 1))
    (hm : Tendsto (defect ρ) atTop (𝓝 B))
    (hupper : ∀ᵐ x ∂volume.restrict (Ioo l u), response ρ x ≤ (1 - d) / (x + b)) :
    False := by
  have hne : volume (Ioo l u) ≠ 0 := by
    rw [Real.volume_Ioo]
    exact ne_of_gt (ENNReal.ofReal_pos.mpr (sub_pos.mpr hu))
  obtain ⟨x, hxl, hxu⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hne hupper
  have hx := hl.trans_lt hxl.1
  exact ((gap hx hb hB hd hε hwidth).trans_le
    (lower ρ hs hi (hb.le.trans hB) hx ha hm)).not_ge hxu

end UV.MagneticObstruction
