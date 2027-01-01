import UV.EditionTilt

/-! Two independent photon sources, including coincident mode indices. -/
noncomputable section
namespace UV.EditionTilt
open Filter MeasureTheory Real
open scoped Topology

def mixed (f : ℝ → ℝ → ℝ) := deriv (fun v => deriv (f v) 0) 0

structure Opening (f : ℝ → ℝ → ℝ) (c i j ij : ℝ) : Prop where
  base : f 0 0 = c
  first : ∀ᶠ v in 𝓝 0, DifferentiableAt ℝ (f v) 0
  left : deriv (f 0) 0 = i
  right : HasDerivAt (fun v => f v 0) j 0
  both : HasDerivAt (fun v => deriv (f v) 0) ij 0

variable {f g : ℝ → ℝ → ℝ} {c i j ij a b d bd : ℝ}

theorem Opening.mul (u : Opening f c i j ij) (w : Opening g a b d bd) :
    Opening (fun v x => f v x * g v x) (c*a) (i*a+c*b) (j*a+c*d)
      (ij*a+i*d+(j*b+c*bd)) := by
  refine ⟨by simp [u.base,w.base], ?_, ?_, ?_, ?_⟩
  · filter_upwards [u.first,w.first] with v hv hw using hv.mul hw
  · simpa [u.left,w.left,u.base,w.base] using
      (u.first.self_of_nhds.hasDerivAt.mul w.first.self_of_nhds.hasDerivAt).deriv
  · simpa [u.base,w.base] using u.right.mul w.right
  · have h := (u.both.mul w.right).add (u.right.mul w.both)
    simp only [u.base,w.base,u.left,w.left] at h
    apply h.congr_of_eventuallyEq
    filter_upwards [u.first,w.first] with v hv hw using (hv.hasDerivAt.mul hw.hasDerivAt).deriv

theorem Opening.recip (w : Opening g 1 0 0 bd) :
    Opening (fun v x => (g v x)⁻¹) 1 0 0 (-bd) := by
  have h0 : g 0 0 ≠ 0 := by rw [w.base]; exact one_ne_zero
  have he := w.right.continuousAt.eventually_ne h0
  refine ⟨by simp [w.base], ?_, ?_, ?_, ?_⟩
  · filter_upwards [w.first,he] with v hv hw using hv.inv hw
  · simpa [w.left] using (w.first.self_of_nhds.hasDerivAt.inv h0).deriv
  · simpa [w.base] using w.right.inv h0
  · have h := (w.both.neg.div (w.right.pow 2) (pow_ne_zero 2 h0))
    simp [w.base,w.left] at h
    apply h.congr_of_eventuallyEq
    filter_upwards [w.first,he] with v hv hw using (hv.hasDerivAt.inv hw).deriv

theorem connected {y z : ℝ → ℝ → ℝ} {r s rs t l tl : ℝ}
    (x : Opening f c i j ij) (w : Opening g 1 0 0 bd)
    (u : Opening y 0 r s rs) (v : Opening z 0 t l tl) :
    mixed (fun a b => f a b / g a b - (y a b / g a b) * (z a b / g a b)) =
      ij - c * bd - (r*l+s*t) := by
  simp only [div_eq_mul_inv,mixed]
  have h := ((x.mul w.recip).both.sub
    (((u.mul w.recip).mul (v.mul w.recip)).both)).deriv
  have e : ∀ᶠ a in 𝓝 (0:ℝ), deriv (fun b => f a b * (g a b)⁻¹ -
      y a b * (g a b)⁻¹ * (z a b * (g a b)⁻¹)) 0 =
      deriv (fun b => f a b * (g a b)⁻¹) 0 -
      deriv (fun b => y a b * (g a b)⁻¹ * (z a b * (g a b)⁻¹)) 0 := by
    filter_upwards [(x.mul w.recip).first,
      ((u.mul w.recip).mul (v.mul w.recip)).first] with a ha hb using
      (ha.hasDerivAt.sub hb.hasDerivAt).deriv
  exact (Filter.EventuallyEq.deriv_eq e).trans (h.trans (by ring))

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X Y W : Ω → ℝ}

def raw (μ : Measure Ω) (X Y W : Ω → ℝ) (v u : ℝ) :=
  tilt μ X (fun x => exp (v * Y x) * W x) u

def ExistsTwo (μ : Measure Ω) (X Y W : Ω → ℝ) :=
  ∀ᶠ v in 𝓝 (0:ℝ), ExistsNear μ X (fun x => exp (v * Y x) * W x)

theorem two (hx : AEStronglyMeasurable X μ) (hy : AEStronglyMeasurable Y μ)
    (h : ExistsTwo μ X Y W) :
    Integrable (fun x => Y x * (X x * W x)) μ ∧
    Opening (raw μ X Y W) (∫ x, W x ∂μ) (∫ x, X x * W x ∂μ)
      (∫ x, Y x * W x ∂μ) (∫ x, Y x * (X x * W x) ∂μ) := by
  have h₁ : ExistsNear μ Y W :=
    h.mono fun _ hv => by simpa using hv.self_of_nhds
  have h₂ : ExistsNear μ Y (fun x => X x * W x) :=
    h.mono fun _ hv => by simpa only [mul_left_comm (X _)] using (insert hx hv).1
  have d := insert hy h₂
  refine ⟨d.1, by simp [raw,tilt], h.mono fun _ hv =>
    (insert hx hv).2.differentiableAt, ?_, ?_, ?_⟩
  · unfold raw; simpa using (insert hx h.self_of_nhds).2.deriv
  · simpa [raw,tilt] using (insert hy h₁).2
  · apply d.2.congr_of_eventuallyEq
    filter_upwards [h] with v hv
    simpa only [raw,tilt,mul_left_comm (X _)] using (insert hx hv).2.deriv

end UV.EditionTilt
