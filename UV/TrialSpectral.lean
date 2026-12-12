import UV.TrialCovariance
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-! Analytic functional calculus of the trial on a fixed spectral
circle. Gauge covariance is a transport statement on an admitted
algebra of operators. The inverse calculation retains both orders
of insertion prior to integration. -/
noncomputable section
open MeasureTheory Filter Set Metric
open scoped Topology
namespace UV.SectorPlane.Trial
variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]

def contour (c : ℂ) (r : ℝ) (F : ℂ → A) :=
  (2 * (Real.pi:ℂ) * Complex.I)⁻¹ • (∮ z in C(c,r), F z)

def res (L : A) (z : ℂ) := Ring.inverse (z • (1:A) - L)
def regular (c : ℂ) (r : ℝ) (L : A) := ∀ z ∈ sphere c r, IsUnit (z • (1:A) - L)
def calcF (c : ℂ) (r : ℝ) (f : ℂ → ℂ) (L : A) :=
  contour c r fun z => f z • res L z

def dressed (c : ℂ) (r : ℝ) (f : ℂ → ℂ) (γ : Slots A) (m : ℝ) (D : Slots A) :=
  half (calcF c r f (lap D)) (bare γ m D)

variable {c : ℂ} {r : ℝ} {f : ℂ → ℂ} {t z : ℂ} {X H : ℂ → A}

theorem regular_near (hx : ContinuousAt X t) (hu : regular c r (X t)) :
    ∀ᶠ u in 𝓝 t, regular c r (X u) := by
  apply (isCompact_sphere c r).eventually_forall_of_forall_eventually
  intro w hw
  have hc : ContinuousAt (fun p : ℂ × ℂ => p.2 • (1:A) - X p.1) (t,w) :=
    (continuousAt_snd.smul continuousAt_const).sub (hx.comp continuousAt_fst)
  exact hc (Units.isOpen.mem_nhds (hu w hw))

theorem res_deriv {Y : A} (hx : HasDerivAt X Y t) (hu : IsUnit (z • (1:A) - X t)) :
    HasDerivAt (fun s => res (X s) z) (res (X t) z * Y * res (X t) z) t := by
  obtain ⟨u,hu⟩ := hu
  have h := hasFDerivAt_ringInverse (𝕜 := ℂ) u
  rw [hu] at h
  simpa [res,Function.comp_def,←hu,Ring.inverse_unit] using
    h.comp_hasDerivAt t (hx.const_sub (z • (1:A)))

theorem res_insertion_deriv {Y B : A} (hx : HasDerivAt X Y t) (hh : HasDerivAt H B t)
    (hu : IsUnit (z • (1:A) - X t)) :
    let S := res (X t) z
    HasDerivAt (fun s => res (X s) z * H s * res (X s) z)
      (S*B*S + S*H t*S*Y*S + S*Y*S*H t*S) t := by
  have h := res_deriv hx hu
  simpa only [Pi.mul_apply,add_mul,mul_assoc,add_comm,add_left_comm,add_assoc] using (h.mul hh).mul h

theorem map_contour {B : Type*} [NormedRing B] [NormedAlgebra ℂ B] [CompleteSpace B]
    (T : A →L[ℂ] B) {F : ℂ → A} (hr : 0 ≤ r) (hc : ContinuousOn F (sphere c r)) :
    T (contour c r F) = contour c r (fun z => T (F z)) := by
  letI := NormedSpace.restrictScalars ℝ ℂ A
  letI := NormedSpace.restrictScalars ℝ ℂ B
  have h : Continuous (fun θ => deriv (circleMap c r) θ • F (circleMap c r θ)) := by
    simp_rw [deriv_circleMap]
    exact ((continuous_circleMap _ _).mul continuous_const).smul
      (hc.comp_continuous (continuous_circleMap _ _) (circleMap_mem_sphere c hr))
  rw [contour,contour,map_smul,circleIntegral_def_Icc,circleIntegral_def_Icc,
    ←T.integral_comp_comm (h.continuousOn.integrableOn_compact isCompact_Icc)]
  simp only [map_smul]

variable (g : Aˣ) {L : A}

omit [CompleteSpace A] in
theorem gauge_shift (z : ℂ) :
    gauge g (z • (1:A) - L) = z • (1:A) - gauge g L := by
  rw [map_sub,map_smul,gauge_one]

omit [CompleteSpace A] in
theorem gauge_regular (hu : regular c r L) : regular c r (gauge g L) := by
  intro z hz
  rw [←gauge_shift]
  exact g.isUnit.mul ((hu z hz).mul g⁻¹.isUnit)

omit [CompleteSpace A] in
theorem gauge_res (hu : regular c r L) (z : ℂ) (hz : z ∈ sphere c r) :
    gauge g (res L z) = res (gauge g L) z := by
  unfold res
  apply (Ring.eq_mul_inverse_iff_mul_eq _ 1 _ (gauge_regular g hu z hz)).mpr _ |>.trans
    (one_mul _)
  rw [←gauge_shift,←gauge_mul,Ring.inverse_mul_cancel _ (hu z hz),gauge_one]

theorem gauge_calc (hr : 0 ≤ r) (hf : ContinuousOn f (sphere c r)) (hu : regular c r L) :
    gauge g (calcF c r f L) = calcF c r f (gauge g L) := by
  have hs : ContinuousOn (res L) (sphere c r) := by
    intro z hz
    exact ((differentiableAt_inverse (𝕜 := ℂ) (hu z hz)).continuousAt.comp
      (f := fun w : ℂ => w • (1:A) - L)
      ((continuousAt_id.smul continuousAt_const).sub continuousAt_const)).continuousWithinAt
  rw [calcF,map_contour (gauge g) hr (hf.smul hs),calcF]
  unfold contour
  congr 1
  apply circleIntegral.integral_congr hr
  intro z hz
  simp only [map_smul,gauge_res g hu z hz]

theorem gauge_dressed (γ D : Slots A) (m : ℝ)
    (hg : ∀ μ, gauge g (γ μ) = γ μ) (hr : 0 ≤ r) (hf : ContinuousOn f (sphere c r))
    (hu : regular c r (lap D)) :
    gauge g (dressed c r f γ m D) = dressed c r f γ m (fun μ => gauge g (D μ)) := by
  simp only [dressed,half,bare,slash,map_smul,map_add,gauge_mul,gauge_calc g hr hf hu,
    gauge_lap,map_sum,hg,gauge_one]

end UV.SectorPlane.Trial
