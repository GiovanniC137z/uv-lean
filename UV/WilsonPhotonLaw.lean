import UV.WilsonPhotonProcess
import UV.WilsonChargeReturn
import UV.WilsonChargeFredholm

/-! The positive relative partition with its actual Gaussian interval
law and its single marked normal return on the compact four-torus. -/
noncomputable section
namespace UV.WilsonCharge
open MeasureTheory Filter Set UV.ExtendCurvaturePotential UV.FurtherCurvatureShell
open scoped ComplexConjugate Topology
abbrev PhotonSample := PhotonHilbert→ℝ
abbrev WilsonGeometry := VisitDepth × (Fin 4→HopLength)
abbrev PreparedSample := WilsonGeometry × PhotonSample

/-- The interval variables are modifications of evaluations of the same
isonormal Fourier process. The projective law also determines finite
joint tests that include independent fixed Hilbert-space probes. -/
def IsIntervalField (ν : Measure PhotonSample) (Z : IntervalSlot→PhotonSample→ℝ) : Prop :=
  IsProjectiveLimit (α:=fun _ => ℝ) ν (formCovariance PhotonHilbert).family ∧
  ∀ t,Z t =ᵐ[ν] (fun z => z (photonFeature t))

/-- All finite interval marginals of this joint modification have the
centered Gaussian law with the interval Fourier Gram matrix. -/
theorem physical_interval_field :
    ∃ (ν : Measure PhotonSample) (Z : IntervalSlot→PhotonSample→ℝ),
      IsProbabilityMeasure ν ∧ IsIntervalField ν Z ∧ Measurable (fun p : IntervalSlot×PhotonSample => Z p.1 p.2) ∧
      ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (t : ι→IntervalSlot),
        ν.map (fun z i => Z (t i) z)=(formCovariance PhotonHilbert).law (photonFeature ∘ t) := by
  obtain ⟨ν,Z,hprob,hproj,hm,eq⟩ := joint_gaussian_readout photonFeature photon_feature_strong
  refine ⟨ν,Z,hprob,⟨hproj,eq⟩,hm,?_⟩
  intro ι _ _ t
  have same : (fun z i => Z (t i) z)=ᵐ[ν] (fun z => z ∘ (photonFeature ∘ t)) := by
    filter_upwards [ae_all_iff.mpr (fun i => eq (t i))] with z hz
    exact funext hz
  rw [Measure.map_congr same,osPositiveGaussian_projection _ _ hproj]

theorem physical_interval_process :
    ∃ (ν : Measure PhotonSample) (Z : IntervalSlot→PhotonSample→ℝ),
      IsProbabilityMeasure ν ∧ Measurable (fun p : IntervalSlot×PhotonSample => Z p.1 p.2) ∧
      ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (t : ι→IntervalSlot),
        ν.map (fun z i => Z (t i) z)=(formCovariance PhotonHilbert).law (photonFeature ∘ t) := by
  obtain ⟨ν,Z,prob,_,joint,marg⟩ := physical_interval_field
  exact ⟨ν,Z,prob,joint,@marg⟩

private instance : Fact (0<(2:ℝ)*Real.pi) := ⟨by positivity⟩

theorem axis_measurable (j : Fin 4) : Measurable (wilsonAxisDisplacement j) := by
  apply measurable_pi_lambda
  intro i
  by_cases h : j=i
  · subst i
    simp only [wilsonAxisDisplacement,Pi.single_eq_same]
    exact (show Continuous (fun t : ℝ => (t : AddCircle (2*Real.pi))) from continuous_quotient_mk').measurable
  · simp [wilsonAxisDisplacement,Pi.single_eq_of_ne (Ne.symm h)]

def preparedPhase (e : ℝ) (Z : IntervalSlot→PhotonSample→ℝ) (y : PreparedSample)
    (j : Fin 4) (b : Bool) (x : Torus) :=
  let v := y.1.2 j
  if b then phaseMark 0 e (Z (j,y.1.1,v,x) y.2)
  else phaseMark 0 e (-Z (j,y.1.1,v,x-wilsonAxisDisplacement j v) y.2)

private theorem phase_measurable (e : ℝ) : Measurable (phaseMark 0 e) := by
  change Measurable (fun x : ℝ => (-Complex.I*(x:ℂ))^0*Complex.exp ((e:ℂ)*(-Complex.I*(x:ℂ))))
  fun_prop

theorem prepared_phase_measurable (e : ℝ) (Z : IntervalSlot→PhotonSample→ℝ)
    (hm : Measurable (fun p : IntervalSlot×PhotonSample => Z p.1 p.2)) (j : Fin 4) (b : Bool) :
    Measurable (fun p : PreparedSample×Torus => preparedPhase e Z p.1 j b p.2) := by
  let pos (p : PreparedSample×Torus) := p.2-wilsonAxisDisplacement j (p.1.1.2 j)
  have hl : Measurable (fun p : PreparedSample×Torus => p.1.1.2 j) :=
    (measurable_pi_apply j).comp measurable_fst.fst.snd
  have hp : Measurable pos := measurable_snd.sub ((axis_measurable j).comp (measurable_subtype_coe.comp hl))
  have get {x : PreparedSample×Torus→Torus} (hx : Measurable x) :
      Measurable (fun p : PreparedSample×Torus => Z (j,p.1.1.1,p.1.1.2 j,x p) p.1.2) :=
    hm.comp ((measurable_const.prodMk (measurable_fst.fst.fst.prodMk (hl.prodMk hx))).prodMk measurable_fst.snd)
  cases b
  · exact (phase_measurable e).comp (get hp).neg
  · exact (phase_measurable e).comp (get measurable_snd)

def preparedKernel (m w g e : ℝ) (Z : IntervalSlot→PhotonSample→ℝ) (y : PreparedSample) :=
  chargedKernel m w g (fun j => (y.1.2 j:ℝ)) (preparedPhase e Z y)

theorem prepared_forward_measurable (e : ℝ) (Z : IntervalSlot→PhotonSample→ℝ)
    (hZ : Measurable (fun p : IntervalSlot×PhotonSample => Z p.1 p.2))
    (y : PreparedSample) (j : Fin 4) : Measurable (preparedPhase e Z y j true) := by
  let f (x : Torus) : IntervalSlot×PhotonSample := ((j,y.1.1,y.1.2 j,x),y.2)
  have hf : Measurable f := (measurable_const.prodMk (measurable_const.prodMk
    (measurable_const.prodMk measurable_id))).prodMk measurable_const
  exact (phase_measurable e).comp (hZ.comp hf)

set_option maxHeartbeats 420000 in
/-- For the normalized marked return and independent pre-interaction
lengths and Gaussian source, the exact Fredholm weight has positive,
finite normalization. Its cutoff integrals converge to the same number. -/
theorem marked_return_partition {d m w g : ℝ} (hd : 0<d) (hm : 0<m) (hw : 0≤w)
    (hg : g∈Icc (0:ℝ) 1) (e : ℝ) (η : Measure (Fin 4→HopLength)) [IsProbabilityMeasure η] :
    ∃ (ν : Measure PhotonSample) (Z : IntervalSlot→PhotonSample→ℝ) (W : PreparedSample→ℝ),
      IsProbabilityMeasure ν ∧ (∀ {ι : Type} [Fintype ι] [DecidableEq ι] (t : ι→IntervalSlot),
        ν.map (fun z i => Z (t i) z)=(formCovariance PhotonHilbert).law (photonFeature ∘ t)) ∧
      let μ := ((normalizedReturn d).prod η).prod ν
      let h := fun (y : PreparedSample) j => (y.1.2 j:ℝ)
      let F := preparedPhase e Z
      Measurable W ∧ Integrable W μ ∧
        (∀ y, ∃ hs : Summable (fun q : FourierSpinSlot×FourierSpinSlot => ‖preparedKernel m w g e Z y q.1 q.2‖^2),
          (W y:ℂ) = Complex.exp ((g:ℂ)*wilsonFirstWeight m w (h y) (F y))*fredholmWeight (preparedKernel m w g e Z y) hs) ∧
        weightLower m w≤∫ y,W y ∂μ ∧ (∫ y,W y ∂μ)≤weightUpper m w ∧ 0<∫ y,W y ∂μ ∧
        Tendsto (fun s => ∫ y,(sampleWeight s m w g (h y) (F y)).re ∂μ) atTop (𝓝 (∫ y,W y ∂μ)) := by
  obtain ⟨ν,Z,prob,hZ,marg⟩ := physical_interval_process
  letI : IsProbabilityMeasure ν := prob
  letI : IsProbabilityMeasure (normalizedReturn d) := normalized_return_probability hd
  let μ := ((normalizedReturn d).prod η).prod ν
  let h (y : PreparedSample) j := (y.1.2 j:ℝ)
  let F := preparedPhase e Z
  have hlen (j : Fin 4) : Measurable (fun y : PreparedSample => h y j) :=
    measurable_subtype_coe.comp ((measurable_pi_apply j).comp measurable_fst.snd)
  have hF := prepared_phase_measurable e Z hZ
  have unit (y j x) : ‖F y j true x‖=1 := by simp [F,preparedPhase,phase_mark_norm]
  have rev (y j x) : F y j false x=conj (F y j true (x-wilsonAxisDisplacement j (h y j))) :=
    (phase_mark_zero_conj ..).symm
  obtain ⟨W,ht,meas,intW,_,hl,hu,pos,conv⟩ := measured_partition hm hw hg μ h hlen
    (fun y j => (y.1.2 j).2) F hF unit rev
  refine ⟨ν,Z,W,prob,@marg,meas,intW,?_,hl,hu,pos,conv⟩
  intro y
  have hy := prepared_forward_measurable e Z hZ y
  have hs : Summable (fun q : FourierSpinSlot×FourierSpinSlot => ‖chargedKernel m w g (h y) (F y) q.1 q.2‖^2) :=
    measured_kernel_square hm hw g (h y) (fun j => (y.1.2 j).2.1) (F y) hy (unit y) (rev y)
  refine ⟨hs,?_⟩
  exact tendsto_nhds_unique (ht y) (measured_fredholm_limit m w g (h y) (F y) hs)

end UV.WilsonCharge
