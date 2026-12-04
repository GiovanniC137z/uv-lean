import UV.ExpandedRadialOperatorPositive

/-!
The eigenfunctions used in the radial heat expansion are the continuous
representatives of the actual Green eigenvectors. Their uniform bound
comes from the literal Green rows, and their near-tip bound comes from
the differential equation on the interval [0, 2r].
-/

noncomputable section

open Real Set Filter MeasureTheory
open UV.CollarEigenmode
open UV.ContinueCollarHSIdentity (radialMeasure)
open scoped Topology InnerProductSpace

namespace UV.ExpandedRadialOperator

def greenEigenmode (c e : ℝ) (f : RealRadialL2) (r : ℝ) : ℝ :=
  greenResponse c f r / e

def greenEigenmodeGradient (c e : ℝ) (f : RealRadialL2) (r : ℝ) : ℝ :=
  greenGradient c (greenEigenmode c e f) r / e

theorem greenEigenmode_continuous {c : ℝ} (hc : 0 < c)
    (e : ℝ) (f : RealRadialL2) : Continuous (greenEigenmode c e f) :=
  (greenResponse_continuous hc f).div_const e

theorem greenEigenmode_dirichlet (c e : ℝ) (f : RealRadialL2) :
    greenEigenmode c e f 0 = 0 ∧ greenEigenmode c e f 1 = 0 := by
  obtain ⟨h0, h1⟩ := greenResponse_dirichlet c f
  simp only [greenEigenmode, h0, h1, zero_div, and_self]

theorem greenEigenmode_coe {c e : ℝ} (hc : 0 < c) (he : e ≠ 0)
    (f : RealRadialL2) (hef : greenOperator hc f = e • f) :
    ∀ᵐ r ∂radialMeasure, f r = greenEigenmode c e f r := by
  filter_upwards [greenOperator_coe hc f, Lp.coeFn_smul e f] with r hr hs
  rw [hef, hs, Pi.smul_apply, smul_eq_mul] at hr
  exact (eq_div_iff he).mpr ((mul_comm ..).trans hr)

theorem greenEigenmode_ode {c e : ℝ} (hc : 0 < c) (he : e ≠ 0)
    (f : RealRadialL2) (hef : greenOperator hc f = e • f)
    {r : ℝ} (hr : r ∈ Ioo 0 1) :
    HasDerivAt (greenEigenmode c e f) (greenEigenmodeGradient c e f r) r ∧
      HasDerivAt (greenEigenmodeGradient c e f)
        ((potential (3*c) r - e⁻¹) * greenEigenmode c e f r) r := by
  have hC := greenEigenmode_continuous hc e f
  have H (x : ℝ) (hx : x ∈ Ioo 0 1) :
      greenResponse c f x = greenApplied c (greenEigenmode c e f) x :=
    greenResponse_at_continuous hc f _ hC (greenEigenmode_coe hc he f hef) hx
  constructor
  · have h := (green_solves hc _ hC hr).1.div_const e
    apply h.congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds hr.1 hr.2] with x hx
    exact congrArg (fun z : ℝ => z/e) (H x hx)
  · have h := (green_solves hc _ hC hr).2.div_const e
    convert h using 1
    rw [← H r hr]
    dsimp [greenEigenmode]
    field_simp

theorem greenEigenmode_uniform_bound {c : ℝ} (hc : 0 < c) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (e : ℝ) (f : RealRadialL2), 0 < e → ‖f‖ = 1 →
      ∀ r : ℝ, |greenEigenmode c e f r| ≤ B * e⁻¹ := by
  obtain ⟨B, hB, hbound⟩ := greenRow_uniform hc
  refine ⟨B, hB, ?_⟩
  intro e f he hf r
  have h : |greenResponse c f r| ≤ B := by
    rw [show greenResponse c f r = ⟪greenRow hc r, f⟫_ℝ from (greenRow_pair hc r f).symm]
    calc
      _ ≤ ‖greenRow hc r‖ * ‖f‖ := abs_real_inner_le_norm _ _
      _ ≤ B := by simpa only [hf, mul_one] using hbound r
  change |greenResponse c f r / e| ≤ _
  rw [abs_div, abs_of_pos he, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right h (inv_nonneg.mpr he.le)

private theorem barrier_two_scale_ratio {c r : ℝ} (hr : 0 < r) :
    barrier (c/2) r / barrier (c/2) (2*r) =
      (1/4 : ℝ) * Real.exp (-(7*c/16) / r^3) := by
  simp only [barrier, mul_pow]
  rw [mul_div_mul_comm, ← Real.exp_sub]
  have hq : r^2 / ((2 : ℝ)^2 * r^2) = (1/4 : ℝ) := by
    field_simp [hr.ne']
    norm_num
  have he : -(c/2)/r^3 - (-(c/2)/((2 : ℝ)^3*r^3)) = -(7*c/16)/r^3 := by
    field_simp [hr.ne']
    ring
  rw [hq, he]

/-- Low energies at the radius r have a uniform exponential tip bound.
The comparison interval is [0, 2r], so no energy-dependent constants
from a separately chosen matching radius are needed. -/
theorem greenEigenmode_low_energy_bound {c e r B : ℝ}
    (hc : 0 < c) (he : 0 < e) (hr : 0 < r) (hr1 : 2*r ≤ 1)
    (f : RealRadialL2) (hef : greenOperator hc f = e • f)
    (hB : |greenEigenmode c e f (2*r)| ≤ B * e⁻¹)
    (hE : e⁻¹ * (2*r)^8 ≤ (3*c)^2 - (3*(c/2))^2) :
    |greenEigenmode c e f r| ≤
      (B * e⁻¹ / 4) * Real.exp (-(7*c/16)/r^3) := by
  have hwin (x : ℝ) (hx : x ∈ Ioo 0 (2*r)) : x ∈ Ioo 0 1 :=
    ⟨hx.1, hx.2.trans_le hr1⟩
  have h := dirichlet_mode_bound (c := c/2) (j := 3*c) (E := e⁻¹)
    (show 0 < c/2 by positivity) (show 0 < 2*r by positivity)
    (inv_nonneg.mpr he.le) (greenEigenmode_continuous hc e f).continuousOn
    (greenEigenmode_dirichlet c e f).1
    (fun x hx => (greenEigenmode_ode hc he.ne' f hef (hwin x hx)).1)
    (fun x hx => (greenEigenmode_ode hc he.ne' f hef (hwin x hx)).2) hE
    r ⟨hr.le, by linarith⟩
  calc
    _ ≤ |greenEigenmode c e f (2*r)| *
        (barrier (c/2) r / barrier (c/2) (2*r)) := by
      convert h using 1
      ring
    _ = (|greenEigenmode c e f (2*r)| / 4) *
        Real.exp (-(7*c/16)/r^3) := by
      rw [barrier_two_scale_ratio hr]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hB (by norm_num))
      (Real.exp_nonneg _)

end UV.ExpandedRadialOperator
