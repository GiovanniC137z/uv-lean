import UV.WilsonPhotonLaw
import UV.WilsonChargeOpenCorrelation

/-! Normalized charged Fourier probes with the original transverse
photon law, one positive marked depth and the full Fredholm vacuum. -/
noncomputable section
namespace UV.WilsonCharge
open Matrix Finset Filter MeasureTheory Set UV.ExtendCurvaturePotential UV.FurtherCurvatureShell
open scoped ComplexInnerProductSpace ComplexConjugate Topology

/-- The same photon realization works for every real charge. The
determinant minor uses the full open propagator on arbitrary fixed
square-summable sources, including individual Fourier modes. -/
theorem marked_open_correlations {d m w : ℝ} (hd : 0<d) (hm : 0<m) (hw : 0≤w)
    (η : Measure (Fin 4→HopLength)) [IsProbabilityMeasure η] :
    ∃ (ν : Measure PhotonSample) (Z : IntervalSlot→PhotonSample→ℝ),
      IsProbabilityMeasure ν ∧ (∀ {ι : Type} [Fintype ι] [DecidableEq ι] (t : ι→IntervalSlot),
        ν.map (fun z i => Z (t i) z)=(formCovariance PhotonHilbert).law (photonFeature ∘ t)) ∧
      ∀ (e g : ℝ), g∈Icc (0:ℝ) 1 → ∀ {I : Type} [Fintype I] [DecidableEq I],
        let μ := ((normalizedReturn d).prod η).prod ν
        let h := fun (y : PreparedSample) j => (y.1.2 j:ℝ)
        let F := preparedPhase e Z
        ∃ (W : PreparedSample→ℝ) (S : PreparedSample→ChargedSpace→L[ℂ]ChargedSpace),
          Integrable W μ ∧ 0<∫ y,W y ∂μ ∧
          (∀ y, ∃ (hs : Summable (fun q : FourierSpinSlot×FourierSpinSlot => ‖preparedKernel m w g e Z y q.1 q.2‖^2))
              (R : ChargedSpace→L[ℂ]ChargedSpace),
            (W y:ℂ)=Complex.exp ((g:ℂ)*wilsonFirstWeight m w (h y) (F y))*fredholmWeight (preparedKernel m w g e Z y) hs ∧
            R*relativeBlock hs=1 ∧ relativeBlock hs*R=1 ∧ S y=R*principalDivision hm hw ∧ ‖S y‖≤m⁻¹) ∧
          ∀ (u v : I→ChargedSpace) (f : PreparedSample→ℂ), Integrable f μ →
            Integrable (fun y => f y*(W y:ℂ)*openMinor (S y) u v) μ ∧
            Tendsto (fun s =>
              (∫ y, f y*((sampleWeight s m w g (h y) (F y)).re:ℂ)*cutMinor s m w g (h y) (F y) u v ∂μ) /
              Complex.ofReal (∫ y,(sampleWeight s m w g (h y) (F y)).re ∂μ))
              atTop (𝓝 ((∫ y, f y*(W y:ℂ)*openMinor (S y) u v ∂μ)/Complex.ofReal (∫ y,W y ∂μ))) := by
  obtain ⟨ν,Z,prob,hZ,proj⟩ := physical_interval_process
  refine ⟨ν,Z,prob,@proj,?_⟩
  letI : IsProbabilityMeasure ν := prob
  letI : IsProbabilityMeasure (normalizedReturn d) := normalized_return_probability hd
  intro e g hg I _ _ μ h F
  have hlen (j : Fin 4) : Measurable (fun y : PreparedSample => h y j) :=
    measurable_subtype_coe.comp ((measurable_pi_apply j).comp measurable_fst.snd)
  have unit (y : PreparedSample) (j x) : ‖F y j true x‖=1 := by simp [F,preparedPhase,phase_mark_norm]
  have rev (y : PreparedSample) (j x) : F y j false x=conj (F y j true (x-wilsonAxisDisplacement j (h y j))) :=
    (phase_mark_zero_conj ..).symm
  obtain ⟨W,S,cut,intW,pos,op,observables⟩ := normalized_open_minor (I:=I) hm hw hg μ h hlen
    (fun y j => (y.1.2 j).2) F (prepared_phase_measurable e Z hZ) unit rev
  refine ⟨W,S,intW,pos,?_,observables⟩
  intro y
  obtain ⟨bound,hs,R,left,right,eq⟩ := op y
  have det := measured_fredholm_limit m w g (h y) (F y) hs
  exact ⟨hs,R,tendsto_nhds_unique (cut y) det,left,right,eq,bound⟩

end UV.WilsonCharge
