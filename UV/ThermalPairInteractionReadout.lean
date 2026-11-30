import UV.ThermalPairInteractionFibers

/-! Diagonal matrix element of the strongly defined interaction. -/
noncomputable section
namespace UV.ThermalPair.Smeared.Interaction
open Real UV.SectorPlane MeasureTheory ContinuousLinearMap
open scoped ComplexInnerProductSpace ComplexConjugate

/-- The Hilbert-space operator gives the original two-source magnetic form
with its exact real Fourier coefficient, including the factor √2. -/
theorem magnetic_expectation {d r : ℝ} (hd : 0<d) (hr : 0<r) (g : ℝ) (J : MaxwellMode → EndOp)
    {M : ℝ} (hM : 0≤M) (hj : ∀ j, ‖J j‖≤M) (fib : ∀ j, Fiber (star (J j))) (x : domain d) :
    HasSum (fun j => sqrt 2*g*exp (-r*photonFrequency d j)*sqrt (photonFrequency d j)*
      (⟪photonAnnihilationRow hd x x.property j,J j x⟫).re)
      ((⟪x.val,operator hd hr g J hM hj x⟫).re) := by
  have hs := Complex.reCLM.hasSum ((innerSL ℂ x.val).hasSum (term_absolute hd hr g J hM hj x).of_norm.hasSum)
  apply hs.congr_fun
  intro j
  let A := photonAnnihilationRow hd x x.property j
  let C := creation hd x x.property j
  have ac : ⟪J j C,x.val⟫=⟪J j x.val,A⟫ :=
    ((adjoint_inner_right (J j) _ _).symm.trans (fiber_pairing hd (fib j) x x j)).trans (adjoint_inner_right _ _ _)
  have ca := congrArg conj ac
  simp only [inner_conj_symm] at ca
  have re : (⟪J j x.val,A⟫).re=(⟪A,J j x.val⟫).re := by rw [←inner_conj_symm A (J j x.val),Complex.conj_re]
  change _ = (⟪x.val,term hd r g J x j⟫).re
  rw [term,inner_smul_right,Complex.re_ofReal_mul,inner_add_right,Complex.add_re]
  change _ = _*((⟪x.val,J j C⟫).re+(⟪x.val,(J j).adjoint A⟫).re)
  rw [ca,adjoint_inner_right,re]
  have den : (sqrt 2:ℝ)≠0 := by positivity
  have scalar : sqrt 2=2/sqrt 2 := by apply (eq_div_iff den).mpr; exact mul_self_sqrt (by norm_num)
  change sqrt 2*g*exp _*sqrt _*(⟪A,J j x.val⟫).re=(g/sqrt 2*exp _*sqrt _)*_
  nth_rw 1 [scalar]
  ring

end UV.ThermalPair.Smeared.Interaction
