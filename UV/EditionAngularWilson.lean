import UV.EditionAngularLimit
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! The two Wilson insertions on an individual closed path. The full
mixed derivative is taken before integration over paths. -/
noncomputable section
namespace UV.AngularWilson
open MeasureTheory Set Filter
open scoped Topology

def phase (H J K : ℂ) (e : ℝ) (t u : ℂ) :=
  H * Complex.exp (Complex.I * (e:ℂ) * (t*J + u*K))

theorem two_insertions (H J K : ℂ) (e : ℝ) :
    -deriv (fun u => deriv (fun t => phase H J K e t u) 0) 0 =
      (e:ℂ)^2 * (H * J * K) := by
  have h (u : ℂ) : deriv (fun t => phase H J K e t u) 0 =
      H * (Complex.exp (Complex.I * (e:ℂ) * (u*K)) * (Complex.I * (e:ℂ) * J)) := by
    simpa only [phase,zero_mul,zero_add,one_mul] using
      (((((hasDerivAt_id' (0:ℂ)).mul_const J).add_const (u*K)).const_mul
        (Complex.I * (e:ℂ))).cexp.const_mul H).deriv
  simp_rw [h]
  have d := (((((hasDerivAt_id' (0:ℂ)).mul_const K).const_mul
    (Complex.I * (e:ℂ))).cexp.mul_const (Complex.I * (e:ℂ) * J)).const_mul H).deriv
  simp only [d,zero_mul,mul_zero,Complex.exp_zero,one_mul]
  linear_combination -(e:ℂ)^2 * H * J * K * Complex.I_sq

variable {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω} [SFinite ρ] {T : Ω → ℝ}

/-- Use only the one-time equator condition, the return bounds and
the stated bounded, decaying additional terms. The two upstream
inputs do not presuppose any frequency limit on the Wilson loop. -/
theorem angular_limit (hT : Measurable T) {m : ℝ} (hm : 0<m)
    {p : ℝ → ℝ} (hp : Measurable p) (hn : ∀ t, 0<t → 0≤p t)
    {C c : ℝ} {N : ℕ} (hC : 0 ≤ C) (hc : 0 < c)
    (hs : ∀ t, 0 < t → t ≤ 1 → p t ≤ C / t^N * Real.exp (-(c/t)))
    (hl : ∀ t, 1 ≤ t → p t ≤ C)
    (hmap : ρ.map T = (volume.restrict (Ioi (0:ℝ))).withDensity
      (fun t => ENNReal.ofReal (Real.exp (-m*t) * p t / t)))
    (x v : Ω → ℝ → ℝ) (H : Ω → ℂ) (extra : Ω → ℝ → ℂ)
    (hj : Measurable (fun wh : Ω × ℝ => deriv (x wh.1) wh.2))
    (he : ∀ h : ℝ, 0<h → ∀ᵐ w ∂ρ, h < T w → deriv (x w) h ≠ 0)
    (hr : ∀ᵐ w ∂ρ, Continuous (x w) ∧ ContinuousOn (deriv (x w)) (Ioo 0 (T w)) ∧
       Measurable (v w) ∧ IntegrableOn (v w) (Ioo 0 (T w)))
    (B : ℝ)
    (hb : ∀ᵐ w ∂ρ, 0 ≤ T w ∧ (∀ t ∈ Ioo 0 (T w), |v w t| ≤ 1) ∧ ‖H w‖ ≤ B)
    (ha : ∀ᵐ w ∂ρ, Tendsto (extra w) atTop (𝓝 0) ∧
      ∀ X : ℝ, 0<X → ‖extra w X‖ ≤ B * T w ^ 2)
    (hw : ∀ X : ℝ, 0<X → AEStronglyMeasurable (response T x v H extra X) ρ) :
    let F := fun X : ℝ => (∫ w, response T x v H extra X w ∂ρ) / (X:ℂ)
    Tendsto (fun X : ℝ => (X:ℂ)*F X) atTop (𝓝 0) :=
  superconvergence x v H extra (duration_sq hT hm hp hn hC hc hs hl hmap) B hb
    (paths x v hj hT he hr) ha hw

end UV.AngularWilson
