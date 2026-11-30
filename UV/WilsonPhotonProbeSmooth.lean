import UV.WilsonChargeProbeOrders
import UV.WilsonChargeProbeAverage
import UV.WilsonChargeQuotient
import UV.WilsonPhotonVacuumSmooth

/-! Normalized correlations of the positive compact Wilson model with
fixed charged sources and square-integrable insertions of the shared
marked geometry and transverse field. -/
noncomputable section
namespace UV.WilsonCharge
open MeasureTheory Filter Set Matrix Finset UV.ExtendCurvaturePotential UV.FurtherCurvatureShell
open scoped Topology ENNReal ComplexConjugate
set_option maxHeartbeats 900000

/-- The same open propagator, restored weight and field work for every
real charge and every finite probe minor. At each order the numerator
may be differentiated under the integral and through the Fourier cutoff. -/
theorem marked_smooth_open_correlations {d m w g : ℝ} (hd : 0<d) (hm : 0<m) (hw : 0≤w)
    (hg : g∈Icc (0:ℝ) 1) (η : Measure (Fin 4→HopLength)) [IsProbabilityMeasure η] :
    ∃ (ν : Measure PhotonSample) (Z : IntervalSlot→PhotonSample→ℝ)
      (W : ℝ→PreparedSample→ℝ) (S : ℝ→PreparedSample→ChargedSpace→L[ℂ]ChargedSpace),
      IsProbabilityMeasure ν ∧ IsIntervalField ν Z ∧ Measurable (fun p : IntervalSlot×PhotonSample => Z p.1 p.2) ∧
      (∀ {ι : Type} [Fintype ι] [DecidableEq ι] (t : ι→IntervalSlot),
        ν.map (fun z i => Z (t i) z)=(formCovariance PhotonHilbert).law (photonFeature ∘ t)) ∧
      let μ := ((normalizedReturn d).prod η).prod ν
      let h := fun (y : PreparedSample) j => (y.1.2 j:ℝ)
      let F := fun e => preparedPhase e Z
      let P := fun e => ∫ y,W e y ∂μ
      (∀ e,0<P e) ∧ ContDiff ℝ (⊤:ℕ∞) P ∧
      (∀ e y,‖S e y‖≤m⁻¹ ∧ ∃ (hs : Summable (fun q : FourierSpinSlot×FourierSpinSlot => ‖preparedKernel m w g e Z y q.1 q.2‖^2))
        (R : ChargedSpace→L[ℂ]ChargedSpace), R*relativeBlock hs=1 ∧ relativeBlock hs*R=1 ∧
        S e y=R*principalDivision hm hw ∧ (W e y:ℂ)=Complex.exp ((g:ℂ)*wilsonFirstWeight m w (h y) (F e y))*
          fredholmWeight (preparedKernel m w g e Z y) hs) ∧
      ∀ {J : Type} [Fintype J] [DecidableEq J] (u v : J→ChargedSpace) (f : PreparedSample→ℂ), MemLp f 2 μ →
        let N := fun e y => (W e y:ℂ)*openMinor (S e y) u v
        let NC := fun s e y => sampleWeight s m w g (h y) (F e y)*cutMinor s m w g (h y) (F e y) u v
        let Q := fun e => ∫ y,f y*N e y ∂μ
        let PC := fun s e => ∫ y,(sampleWeight s m w g (h y) (F e y)).re ∂μ
        ContDiff ℝ (⊤:ℕ∞) (fun e => Q e/(P e:ℂ)) ∧ ContDiff ℝ (⊤:ℕ∞) Q ∧
        ∀ (n : ℕ) (e : ℝ), Integrable (fun y => f y*iteratedDeriv n (fun a => N a y) e) μ ∧
          iteratedDeriv n Q e=∫ y,f y*iteratedDeriv n (fun a => N a y) e ∂μ ∧
          Tendsto (fun s => iteratedDeriv n (fun a => ∫ y,f y*NC s a y ∂μ) e) atTop (𝓝 (iteratedDeriv n Q e)) ∧
          Tendsto (fun s => iteratedDeriv n (fun a => (∫ y,f y*NC s a y ∂μ)/(PC s a:ℂ)) e) atTop
            (𝓝 (iteratedDeriv n (fun a => Q a/(P a:ℂ)) e)) := by
  obtain ⟨ν,Z,W,prob,field,hZ,marg,base,smP,cutP,ordP⟩ := marked_field_smooth_partition hd hm hw hg η
  letI : IsProbabilityMeasure ν := prob
  letI : IsProbabilityMeasure (normalizedReturn d) := normalized_return_probability hd
  let μ := ((normalizedReturn d).prod η).prod ν
  let h (y : PreparedSample) j := (y.1.2 j:ℝ)
  let F := fun e => preparedPhase e Z
  have hmF (e : ℝ) (y : PreparedSample) (j) : Measurable (F e y j true) :=
    prepared_forward_measurable e Z hZ y j
  have un (e : ℝ) (y : PreparedSample) (j x) : ‖F e y j true x‖=1 := by simp [F,preparedPhase,phase_mark_norm]
  have rev (e : ℝ) (y : PreparedSample) (j x) : F e y j false x=conj (F e y j true (x-wilsonAxisDisplacement j (h y j))) :=
    (phase_mark_zero_conj ..).symm
  have low (y : PreparedSample) (j) : 1≤h y j := (y.1.2 j).2.1
  choose R left right mass conv using fun e y => measured_open_propagator hm hw hg (h y) (low y) (F e y) (hmF e y) (un e y) (rev e y)
  let S := fun e y => R e y*principalDivision hm hw
  have wt (e : ℝ) (y : PreparedSample) : Tendsto (fun s => sampleWeight s m w g (h y) (F e y)) atTop (𝓝 (W e y:ℂ)) := by
    obtain ⟨a,ha,_⟩ := measured_weight_limit hm hw hg (h y) (fun j => (y.1.2 j).2) (F e y) (hmF e y) (un e y) (rev e y)
    have eq : a=W e y := tendsto_nhds_unique (Complex.continuous_re.continuousAt.tendsto.comp ha) ((base e).2.2.2 y)
    exact eq ▸ ha
  refine ⟨ν,Z,W,S,prob,field,hZ,@marg,fun e => (base e).2.2.1,smP,fun e y => ⟨mass e y,_,R e y,left e y,right e y,rfl,
    tendsto_nhds_unique (wt e y) (measured_fredholm_limit m w g (h y) (F e y) (measured_kernel_square hm hw g (h y) (low y) (F e y) (hmF e y) (un e y) (rev e y)))⟩,?_⟩
  intro J _ _ u v f hf N NC Q PC
  let X := preparedInterval Z
  have mx (y : PreparedSample) (j b) : Measurable (X y j b) :=
    (prepared_interval_measurable hZ j b).comp (measurable_const.prodMk measurable_id)
  obtain ⟨joint,good⟩ := prepared_spatial_moments hd η hZ (fun t => marg t)
  obtain ⟨K,hK,bds⟩ := marked_probe_orders (g:=g) hm hw u v
  let B := fun n y => responseMajorant K (X y) n
  have hh (j : Fin 4) : Measurable (fun y => h y j) :=
    measurable_subtype_coe.comp ((measurable_pi_apply j).comp measurable_fst.snd)
  have mc (s : Finset TorusMode) (e : ℝ) : AEStronglyMeasurable (NC s e) μ :=
    ((sample_weight_measurable s m w g hh (prepared_phase_measurable e Z hZ)).mul
      (measurable_det (fun i j => cut_pair_measurable s m w g hh (prepared_phase_measurable e Z hZ) (u i) (v j)))).aestronglyMeasurable
  have path : ∀ᵐ y ∂μ, ContDiff ℝ (⊤:ℕ∞) (fun e => N e y) ∧ (∀ s,ContDiff ℝ (⊤:ℕ∞) (fun e => NC s e y)) ∧ ∀ n e,
      (∀ s,‖iteratedDeriv n (fun a => NC s a y) e‖≤B n y) ∧ ‖iteratedDeriv n (fun a => N a y) e‖≤B n y ∧
      Tendsto (fun s => iteratedDeriv n (fun a => NC s a y) e) atTop (𝓝 (iteratedDeriv n (fun a => N a y) e)) := by
    filter_upwards [good] with y my
    let G := fun (e : ℝ) j b x => phaseMark 0 e (X y j b x)
    have eqF (e) : F e y=G e := funext fun j => funext fun b => funext fun x => prepared_phase_readout ..
    have inv (s) (e) : IsUnit (measuredMatrix s m w g (h y) (G e)) := eqF e ▸
      (measured_relative_bound hm hw hg (h y) (low y) (F e y) (hmF e y) (un e y) (rev e y) s).1
    obtain ⟨sm,sc,lim⟩ := bds (h y) (fun j => (y.1.2 j).2) (mx y) my inv
    let D := fun e => restoredHS (borderedSource hm hw u v (physicalSource m w g (h y) (mx y) my 0 e))
    let Dc := fun s e => sampleWeight s m w g (h y) (G e)*cutMinor s m w g (h y) (G e) u v
    have eqC (s) : (fun a => NC s a y)=Dc s := funext fun e => congrArg
      (fun t => sampleWeight s m w g (h y) t*cutMinor s m w g (h y) t u v) (eqF e)
    have eqN : (fun a => N a y)=D := by
      funext e
      have op : Tendsto (fun s => cutMinor s m w g (h y) (F e y) u v) atTop (𝓝 (openMinor (S e y) u v)) := by
        apply (continuous_id.matrix_det (R:=ℂ)).continuousAt.tendsto.comp
        exact tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => tendsto_const_nhds.inner (𝕜:=ℂ) (conv e y (v j))
      exact tendsto_nhds_unique ((wt e y).mul op) (((lim 0 e).2.2).congr fun s => (congrFun (eqC s) e).symm)
    simpa only [eqN,eqC] using (show ContDiff ℝ (⊤:ℕ∞) D ∧ (∀ s,ContDiff ℝ (⊤:ℕ∞) (Dc s)) ∧
      ∀ n e,(∀ s,‖iteratedDeriv n (Dc s) e‖≤B n y) ∧ ‖iteratedDeriv n D e‖≤B n y ∧
        Tendsto (fun s => iteratedDeriv n (Dc s) e) atTop (𝓝 (iteratedDeriv n D e)) from ⟨sm,sc,lim⟩)
  obtain ⟨smooth,cutSmooth,limits⟩ := averaged_probe_orders atTop N NC mc B (fun n => majorant_mem_two joint hK n) path f hf
  refine ⟨?_,smooth,fun n e => ⟨(limits n e).1,(limits n e).2.1,(limits n e).2.2,?_⟩⟩
  · simpa only [div_eq_mul_inv] using smooth.mul ((Complex.ofRealCLM.contDiff.comp smP).inv (fun e => Complex.ofReal_ne_zero.mpr (base e).2.2.1.ne'))
  · exact quotient_derivative_limit atTop smooth smP cutSmooth cutP e (base e).2.2.1.ne'
      (fun k => (limits k e).2.2) (fun k => (ordP k e).2.2) n

end UV.WilsonCharge
