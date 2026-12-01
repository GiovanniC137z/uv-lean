import UV.WilsonChargePreparedProbeOrders
import UV.WilsonPhotonBoundaryResponse

/-! Same-law normalization of the electric response with actual external
boundary photon quadratures and finite fermionic open-probe minors. -/
noncomputable section
namespace UV.WilsonCharge
open Filter Finset MeasureTheory UV.ExtendCurvaturePotential UV.FurtherCurvatureShell

theorem prepared_boundary_electric_orders {d m w : ℝ} (hd : 0<d) (hm : 0<m) (hw : 0≤w)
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
          iteratedDeriv k Q 0=A k ∧ iteratedDeriv k (fun e => Q e/(P e:ℂ)) 0=normalizedElectricOrder A D k := by
  obtain ⟨ν,Z,hZ,W,S,prob,field,_,pos,source,den,obs⟩ := prepared_normalized_probe_electric_orders hd hm hw η
  letI : IsProbabilityMeasure ν := prob
  letI : IsProbabilityMeasure (normalizedReturn d) := normalized_return_probability hd
  let ρ := (normalizedReturn d).prod η
  let μ := ρ.prod ν
  refine ⟨ν,Z,hZ,W,S,prob,field,pos,source,den,?_⟩
  intro J I _ _ _ u v p hp j c B Q A
  have mom := boundary_word_moments field ρ (modeEnergy ∘ p) (fun i => mode_energy_pos (hp i)) (fun i => boundaryFourierTest (p i) (j i) (c i))
  let f := fun y : PreparedSample => Complex.ofReal (∫ z,B (y,z) ∂ν)
  have hf : MemLp f 2 μ := mom.2.ofReal
  have res := obs u v f hf
  have q : Q=fun e => ∫ y,f y*((W e y:ℂ)*openMinor (S e y) u v) ∂μ :=
    funext fun e => (joint_boundary_integral mom.1 _ (fun f' h' => (obs u v f' h').1 e)).2
  have coeff (k : ℕ) := joint_boundary_integral mom.1 (preparedProbeOrder hm hw hZ u v k) (fun f' h' => ((obs u v f' h').2 k).1)
  have a : A=fun k => ∫ y,f y*preparedProbeOrder hm hw hZ u v k y ∂μ := funext fun k => (coeff k).2
  intro k
  rw [a,q]
  exact ⟨(coeff k).1,(res.2 k).2⟩

end UV.WilsonCharge
