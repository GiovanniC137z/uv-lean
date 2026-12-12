import UV.NativeScore
noncomputable section
namespace UV.NativeScore
open MeasureTheory Set Filter
open scoped Topology Matrix.Norms.L2Operator
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- A common boundary factor has no covariance with an open entry. -/
theorem common_factor (g : Ω → ℂ) (c : ℂ) : cov μ g (fun _ => c) = 0 := by
  simp [cov,integral_mul_const]

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]

theorem inverse_variation {D : ℂ → A} {U : A}
    (unit : IsUnit (D 0)) (first : HasDerivAt D U 0) :
    let S := Ring.inverse (D 0)
    HasDerivAt (fun z => Ring.inverse (D z)) (-(S*U*S)) 0 := by
  have inv := hasFDerivAt_ringInverse (𝕜:=ℂ) unit.unit
  have hd := (show HasFDerivAt Ring.inverse _ (D 0) by simpa only [unit.unit_spec] using inv
    ).comp_hasDerivAt (f:=D) 0 first
  simpa [←Ring.inverse_unit unit.unit,unit.unit_spec,mul_assoc] using hd

/-- The open result for an arbitrary continuous linear readout of an inverse. -/
theorem readout {f : ℂ → Ω → ℂ} {u : Ω → ℂ} {D : ℂ → Ω → A} {U : Ω → A}
    (p : A →L[ℂ] ℂ) (h0 : ∀ x, f 0 x = 0) (hf : ∀ x, HasDerivAt (fun z => f z x) (u x) 0)
    (unit : ∀ x, IsUnit (D 0 x)) (first : ∀ x, HasDerivAt (fun z => D z x) (U x) 0)
    (hu : Integrable u μ) (hw : Regular μ (weight f)) :
    let S := fun x => Ring.inverse (D 0 x)
    let G := fun z x => p (Ring.inverse (D z x))
    Integrable (G 0) μ → Integrable (fun x => p (S x*U x*S x)) μ →
    Integrable (fun x => G 0 x*u x) μ → Regular μ (fun z x => weight f z x*G z x) →
    HasDerivAt (avg μ f G)
      ((-(∫ x, p (S x*U x*S x) ∂μ)) - cov μ (G 0) u) 0 := by
  intro S G hi hj hc hn
  rw [← integral_neg]
  refine score h0 hf ?_ hi hu hj.neg hc hw hn
  intro x
  have h := p.hasFDerivAt.comp_hasDerivAt 0 (inverse_variation (D:=fun z => D z x) (unit x) (first x))
  simpa only [map_neg] using h

/-- The first marked log derivative and permission to differentiate
its trace are explicit for an operator chart. Tr need only be defined
on the marked products. No trace on the identity is used. -/
theorem marked_trace {D V : ℂ → A} {U W : A} {F b : ℂ → ℂ}
    (Tr : A → ℂ) (unit : IsUnit (D 0)) (first : HasDerivAt D U 0) (mixed : HasDerivAt V W 0)
    (hb : DifferentiableAt ℂ b 0)
    (mark : F =ᶠ[𝓝 0] fun z => Tr (-(Ring.inverse (D z)*V z)) - b z)
    (pass : ∀ Y, HasDerivAt (fun z => -(Ring.inverse (D z)*V z)) Y 0 →
      HasDerivAt (fun z => Tr (-(Ring.inverse (D z)*V z))) (Tr Y) 0) :
    let S := Ring.inverse (D 0)
    HasDerivAt F (Tr (S*U*S*V 0-S*W) - deriv b 0) 0 := by
  intro S
  apply HasDerivAt.congr_of_eventuallyEq _ mark
  apply HasDerivAt.fun_sub _ hb.hasDerivAt
  apply pass
  convert ((inverse_variation unit first).fun_mul mixed).neg using 1
  simp [S,neg_mul,sub_eq_add_neg,add_comm]

end UV.NativeScore
