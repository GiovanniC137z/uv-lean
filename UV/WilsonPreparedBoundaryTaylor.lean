import UV.WilsonChargeBoundaryElectricOrders
import Mathlib.Analysis.Calculus.Taylor

/-! The Taylor coefficients of the physical compact Wilson correlations,
including the normalization by the same vacuum and the factorial at every
order. Absolute convergence of a simultaneous expansion in carrier momenta
is a distinct assertion. -/

noncomputable section
namespace UV.WilsonCharge
open MeasureTheory UV.ExtendCurvaturePotential UV.FurtherCurvatureShell

theorem prepared_boundary_taylor_coefficients {d m w : ℝ} (hd : 0<d) (hm : 0<m) (hw : 0≤w)
    (η : Measure (Fin 4→HopLength)) [IsProbabilityMeasure η] :
    ∃ (ν : Measure PhotonSample) (Z : IntervalSlot→PhotonSample→ℝ)
      (hZ : Measurable (fun p : IntervalSlot×PhotonSample => Z p.1 p.2))
      (W : ℝ→PreparedSample→ℝ) (S : ℝ→PreparedSample→ChargedSpace→L[ℂ]ChargedSpace),
      IsProbabilityMeasure ν ∧ IsIntervalField ν Z ∧
      let μ := ((normalizedReturn d).prod η).prod ν
      let P := fun e => ∫ y,W e y ∂μ
      (∀ e,0<P e) ∧ (∀ e y, ∃ (hs : Summable (fun q : FourierSpinSlot×FourierSpinSlot => ‖preparedKernel m w 1 e Z y q.1 q.2‖^2))
        (R : ChargedSpace→L[ℂ]ChargedSpace), R*relativeBlock hs=1 ∧ relativeBlock hs*R=1 ∧
        S e y=R*principalDivision hm hw ∧ (W e y:ℂ)=Complex.exp (((1:ℝ):ℂ)*wilsonFirstWeight m w (fun j => (y.1.2 j:ℝ)) (preparedPhase e Z y))*
          fredholmWeight (preparedKernel m w 1 e Z y) hs) ∧
      let empty := (fun i : Empty => i.elim : Empty→ChargedSpace)
      let D := fun k => (∫ y,preparedProbeOrder hm hw hZ empty empty k y ∂μ).re
      (∀ k,iteratedDeriv k P 0=D k) ∧ ∀ {J I : Type} [Fintype J] [DecidableEq J] [Fintype I]
        (u v : J→ChargedSpace) (p : I→TorusMode), (∀ i,p i≠0) → ∀ (j : I→Fin 4) (c : I→ℂ),
        let B := boundaryWord (modeEnergy ∘ p) (fun i => boundaryFourierTest (p i) (j i) (c i))
        let Q := fun e => ∫ a : PreparedSample × PhotonSample, (B a:ℂ)*((W e a.1:ℂ)*openMinor (S e a.1) u v) ∂μ.prod ν
        let A := fun k => ∫ a : PreparedSample × PhotonSample, (B a:ℂ)*preparedProbeOrder hm hw hZ u v k a.1 ∂μ.prod ν
        ∀ k,Integrable (fun a : PreparedSample × PhotonSample => (B a:ℂ)*preparedProbeOrder hm hw hZ u v k a.1) (μ.prod ν) ∧
          taylorCoeffWithin Q k Set.univ 0 = (k.factorial : ℝ)⁻¹ • A k ∧
          taylorCoeffWithin (fun e => Q e/(P e : ℂ)) k Set.univ 0 =
            (k.factorial : ℝ)⁻¹ • normalizedElectricOrder A D k := by
  obtain ⟨ν, Z, hZ, W, S, prob, field, pos, source, den, obs⟩ :=
    prepared_boundary_electric_orders hd hm hw η
  refine ⟨ν, Z, hZ, W, S, prob, field, pos, source, den, ?_⟩
  intro J I _ _ _ u v p hp j c B Q A k
  obtain ⟨hi, hQ, hP⟩ := obs u v p hp j c k
  refine ⟨hi, ?_, ?_⟩
  · rw [taylorCoeffWithin, iteratedDerivWithin_univ]
    exact congrArg ((k.factorial : ℝ)⁻¹ • ·) hQ
  · rw [taylorCoeffWithin, iteratedDerivWithin_univ]
    exact congrArg ((k.factorial : ℝ)⁻¹ • ·) hP

end UV.WilsonCharge

#print axioms UV.WilsonCharge.prepared_boundary_taylor_coefficients
