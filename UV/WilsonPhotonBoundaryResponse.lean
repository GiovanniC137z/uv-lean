import UV.WilsonPhotonProbeSmooth
import UV.WilsonPhotonJointBoundary
import UV.WilsonPhotonBoundaryMode

/-! Smooth normalized responses with actual fixed boundary Fourier
quadratures and open charged probes on the compact sector torus. -/
noncomputable section
namespace UV.WilsonCharge
open MeasureTheory Real Set Finset Filter Matrix UV.ExtendCurvaturePotential UV.FurtherCurvatureShell
open scoped Topology ENNReal ComplexConjugate

private theorem finite_prepared_test {J : Type} [Fintype J] [DecidableEq J] {m w g : ℝ} (hm : 0<m) (hw : 0≤w) (hg : g∈Icc (0:ℝ) 1)
    (μ : Measure PreparedSample) [IsProbabilityMeasure μ] {Z : IntervalSlot→PhotonSample→ℝ}
    (hZ : Measurable (fun p : IntervalSlot×PhotonSample => Z p.1 p.2)) (s : Finset TorusMode) (e : ℝ) (u v : J→ChargedSpace)
    (f : PreparedSample→ℂ) (hf : MemLp f 2 μ) :
    let h := fun (y : PreparedSample) j => (y.1.2 j:ℝ)
    let F := preparedPhase e Z
    Integrable (fun y => f y*(sampleWeight s m w g (h y) (F y)*cutMinor s m w g (h y) (F y) u v)) μ := by
  intro h F
  have hlen (j : Fin 4) : Measurable (fun y => h y j) := measurable_subtype_coe.comp ((measurable_pi_apply j).comp measurable_fst.snd)
  have mz := (sample_weight_measurable s m w g hlen (prepared_phase_measurable e Z hZ)).mul
      (measurable_det (fun i j => cut_pair_measurable s m w g hlen (prepared_phase_measurable e Z hZ) (u i) (v j)))
  apply ((hf.integrable (by norm_num)).norm.mul_const (weightUpper m w*probeBudget m u v)).mono' (hf.1.mul mz.aestronglyMeasurable)
  apply ae_of_all
  intro y
  have unit (j x) : ‖F y j true x‖=1 := by simp [F,preparedPhase,phase_mark_norm]
  have rev (j x) : F y j false x=conj (F y j true (x-wilsonAxisDisplacement j (h y j))) := (phase_mark_zero_conj ..).symm
  obtain ⟨_,_,_,_,bd⟩ := measured_weight_limit hm hw hg (h y) (fun j => (y.1.2 j).2) (F y) (prepared_forward_measurable e Z hZ y) unit rev
  let a := sampleWeight s m w g (h y) (F y)
  have eq : (a.re:ℂ)=a := Complex.ext rfl (bd s).1.symm
  have aw : ‖a‖≤weightUpper m w := by
    rw [←eq,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ((weight_lower_pos _ _).le.trans (bd s).2.1)]
    exact (bd s).2.2
  have minor := probe_det_bound u v _ (fun i j => cut_pair_bound hm hw hg (h y) (F y)
    (prepared_forward_measurable e Z hZ y) unit rev s (u i) (v j))
  change ‖f y*(a*cutMinor s m w g (h y) (F y) u v)‖≤‖f y‖*(weightUpper m w*probeBudget m u v)
  simp only [norm_mul]
  exact mul_le_mul_of_nonneg_left (mul_le_mul aw minor (norm_nonneg _) ((norm_nonneg a).trans aw)) (norm_nonneg _)

/-- The photon insertion is integrated on the joint boundary/visit law.
Arbitrarily many fixed nonzero real Fourier quadratures and any finite
charged-source minor may be inserted. Every real charge derivative of
the normalized finite-section correlation converges to the full one. -/
theorem marked_smooth_boundary_probes {d m w g : ℝ} (hd : 0<d) (hm : 0<m) (hw : 0≤w)
    (hg : g∈Icc (0:ℝ) 1) (η : Measure (Fin 4→HopLength)) [IsProbabilityMeasure η] :
    ∃ (ν : Measure PhotonSample) (Z : IntervalSlot→PhotonSample→ℝ)
      (W : ℝ→PreparedSample→ℝ) (S : ℝ→PreparedSample→ChargedSpace→L[ℂ]ChargedSpace),
      IsProbabilityMeasure ν ∧ IsIntervalField ν Z ∧
      let μ := ((normalizedReturn d).prod η).prod ν
      let h := fun (y : PreparedSample) j => (y.1.2 j:ℝ)
      let F := fun e => preparedPhase e Z
      let P := fun e => ∫ y,W e y ∂μ
      let PC := fun s e => ∫ y,(sampleWeight s m w g (h y) (F e y)).re ∂μ
      (∀ e,0<P e) ∧
      (∀ e y, ‖S e y‖≤m⁻¹ ∧ ∃ (hs : Summable (fun i : FourierSpinSlot×FourierSpinSlot =>
          ‖preparedKernel m w g e Z y i.1 i.2‖^2)) (R : ChargedSpace→L[ℂ]ChargedSpace),
        R*relativeBlock hs=1 ∧ relativeBlock hs*R=1 ∧ S e y=R*principalDivision hm hw ∧
        (W e y:ℂ)=Complex.exp ((g:ℂ)*wilsonFirstWeight m w (h y) (F e y))*fredholmWeight (preparedKernel m w g e Z y) hs) ∧
      ∀ {J ι : Type} [Fintype J] [DecidableEq J] [Fintype ι] (u v : J→ChargedSpace)
        (p : ι→TorusMode), (∀ i,p i≠0) → ∀ (j : ι→Fin 4) (c : ι→ℂ),
          let B := boundaryWord (modeEnergy ∘ p) (fun i => boundaryFourierTest (p i) (j i) (c i))
          let N := fun e y => (W e y:ℂ)*openMinor (S e y) u v
          let NC := fun s e y => sampleWeight s m w g (h y) (F e y)*cutMinor s m w g (h y) (F e y) u v
          let Q := fun e => ∫ a : PreparedSample × PhotonSample,(B a:ℂ)*N e a.1 ∂μ.prod ν
          let QC := fun s e => ∫ a : PreparedSample × PhotonSample,(B a:ℂ)*NC s e a.1 ∂μ.prod ν
          ContDiff ℝ (⊤:ℕ∞) (fun e => Q e/(P e:ℂ)) ∧ ∀ (n : ℕ) (e : ℝ),
            Integrable (fun a : PreparedSample × PhotonSample => (B a:ℂ)*iteratedDeriv n (fun t => N t a.1) e) (μ.prod ν) ∧
            iteratedDeriv n Q e=∫ a : PreparedSample × PhotonSample,(B a:ℂ)*iteratedDeriv n (fun t => N t a.1) e ∂μ.prod ν ∧
            Tendsto (fun s => iteratedDeriv n (fun t => QC s t/(PC s t:ℂ)) e) atTop (𝓝 (iteratedDeriv n (fun t => Q t/(P t:ℂ)) e)) := by
  obtain ⟨ν,Z,W,S,prob,field,hZ,_,pos,_,physical,probes⟩ := marked_smooth_open_correlations hd hm hw hg η
  letI : IsProbabilityMeasure ν := prob
  letI : IsProbabilityMeasure (normalizedReturn d) := normalized_return_probability hd
  let ρ := (normalizedReturn d).prod η
  let μ := ρ.prod ν
  refine ⟨ν,Z,W,S,prob,field,pos,physical,?_⟩
  intro J ι _ _ _ u v p hp j c B N NC Q QC
  have mom := boundary_word_moments field ρ (modeEnergy ∘ p) (fun i => mode_energy_pos (hp i))
    (fun i => boundaryFourierTest (p i) (j i) (c i))
  let f := fun y : PreparedSample => Complex.ofReal (∫ z,B (y,z) ∂ν)
  have hf : MemLp f 2 μ := mom.2.ofReal
  have res := probes u v f hf
  have liftF (n : ℕ) (e : ℝ) := joint_boundary_integral mom.1 (fun y => iteratedDeriv n (fun t => N t y) e)
    (fun f' h' => ((probes u v f' h').2.2 n e).1)
  have q : Q=fun t => ∫ y,f y*N t y ∂μ := funext fun e => (liftF 0 e).2
  have qc (s) : QC s=fun t => ∫ y,f y*NC s t y ∂μ := funext fun e =>
    (joint_boundary_integral mom.1 (NC s e) (finite_prepared_test hm hw hg μ hZ s e u v)).2
  rw [q]
  refine ⟨res.1,fun n e => ⟨(liftF n e).1,((res.2.2 n e).2.1).trans (liftF n e).2.symm,?_⟩⟩
  simpa only [qc] using (res.2.2 n e).2.2.2

end UV.WilsonCharge
