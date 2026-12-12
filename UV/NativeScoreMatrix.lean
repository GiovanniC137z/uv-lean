import UV.NativeScore
noncomputable section
namespace UV.NativeScore
open MeasureTheory Set Filter
open scoped Topology Matrix.Norms.L2Operator
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
abbrev Mat (ι : Type*) := Matrix ι ι ℂ

theorem inverse_entry {D : ℂ → Mat ι} {U : Mat ι}
    (unit : IsUnit (D 0)) (first : HasDerivAt D U 0) (a b : ι) :
    HasDerivAt (fun z => (Ring.inverse (D z)) a b)
      (-((Ring.inverse (D 0)*U*Ring.inverse (D 0)) a b)) 0 := by
  have inv := hasFDerivAt_ringInverse (𝕜:=ℂ) unit.unit
  have h : HasDerivAt (fun z => Ring.inverse (D z))
      (-(Ring.inverse (D 0)*U*Ring.inverse (D 0))) 0 := by
    have hd := (show HasFDerivAt Ring.inverse _ (D 0) by simpa only [unit.unit_spec] using inv
      ).comp_hasDerivAt (f:=D) 0 first
    simpa [←Ring.inverse_unit unit.unit,unit.unit_spec,mul_assoc] using hd
  exact (Matrix.entryLinearMap ℂ ℂ a b).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 h

theorem open_inverse {f : ℂ → Ω → ℂ} {u : Ω → ℂ}
    {D : ℂ → Ω → Mat ι} {U : Ω → Mat ι} (a b : ι)
    (h0 : ∀ x, f 0 x = 0) (hf : ∀ x, HasDerivAt (fun z => f z x) (u x) 0)
    (unit : ∀ x, IsUnit (D 0 x)) (first : ∀ x, HasDerivAt (fun z => D z x) (U x) 0)
    (hu : Integrable u μ) (hw : Regular μ (weight f)) :
    let S := fun x => Ring.inverse (D 0 x)
    let G := fun z x => (Ring.inverse (D z x)) a b
    Integrable (G 0) μ → Integrable (fun x => (S x*U x*S x) a b) μ →
    Integrable (fun x => G 0 x*u x) μ → Regular μ (fun z x => weight f z x*G z x) →
    HasDerivAt (avg μ f G)
      ((-(∫ x, (S x*U x*S x) a b ∂μ)) - cov μ (G 0) u) 0 := by
  intro S G hi hj hc hn
  rw [← integral_neg]
  exact score h0 hf (fun x => inverse_entry (D:=fun z => D z x) (unit x) (first x) a b)
    hi hu hj.neg hc hw hn

def relative (D : ℂ → ℂ → Mat ι) (z w : ℂ) :=
  -Complex.log ((D z w).det/(D 0 0).det)

def action (D : ℂ → ℂ → Mat ι) (m : ℂ → ℂ → ℂ) (z w : ℂ) :=
  relative D z w - Complex.log (m z w)

theorem action_zero {D : ℂ → ℂ → Mat ι} {m : ℂ → ℂ → ℂ}
    (unit : IsUnit (D 0 0)) (hm : m 0 0 = 1) : action D m 0 0 = 0 := by
  have hn := isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp unit)
  simp [action,relative,hm,hn]

theorem action_mixed {D : ℂ → ℂ → Mat ι} {U V W : Mat ι} {m : ℂ → ℂ → ℂ}
    (unit : IsUnit (D 0 0)) (first : HasDerivAt (fun z => D z 0) U 0)
    (second : ∀ᶠ z in 𝓝 0, DifferentiableAt ℂ (D z) 0)
    (mixed : HasDerivAt (fun z => deriv (D z) 0) W 0)
    (atZero : deriv (D 0) 0 = V)
    (hr : ∀ᶠ z in 𝓝 0, DifferentiableAt ℂ (relative D z) 0 ∧
      DifferentiableAt ℂ (fun w => Complex.log (m z w)) 0)
    (htrace : DifferentiableAt ℂ (fun z => deriv (relative D z) 0) 0)
    (hm : DifferentiableAt ℂ (fun z => deriv (fun w => Complex.log (m z w)) 0) 0) :
    let S := Ring.inverse (D 0 0)
    HasDerivAt (fun z => deriv (action D m z) 0)
      ((S*U*S*V-S*W).trace - deriv (fun z => deriv (fun w => Complex.log (m z w)) 0) 0) 0 := by
  intro S
  have ht : deriv (fun z => deriv (relative D z) 0) 0 = (S*U*S*V-S*W).trace := by
    rw [Matrix.trace_sub]
    exact WilsonSoft.finite_mixed_relative unit first second mixed atZero
  rw [← ht]
  apply (htrace.hasDerivAt.fun_sub hm.hasDerivAt).congr_of_eventuallyEq
  filter_upwards [hr] with z hz
  exact (hz.1.hasDerivAt.fun_sub hz.2.hasDerivAt).deriv

end UV.NativeScore
