import UV.WilsonChargeOpenProbes

/-! Cutoff removal for normalized compact charged-source minors. The
external insertion, geometry and field can all depend on the same draw. -/
noncomputable section
namespace UV.WilsonCharge
open Matrix Finset Filter MeasureTheory UV.SectorPlane UV.ExtendCurvaturePotential UV.FurtherCurvatureShell
open scoped ComplexInnerProductSpace ComplexConjugate Topology
variable {I Ω : Type*} [Fintype I] [DecidableEq I] [MeasurableSpace Ω]

def cutMinor (s : Finset TorusMode) (m w g : ℝ) (h : Fin 4→ℝ) (F : Fin 4→Bool→Torus→ℂ)
    (u v : I→ChargedSpace) := Matrix.det (fun i j => cutOpenPair s m w g h F (u i) (v j))

def openMinor (S : ChargedSpace→L[ℂ]ChargedSpace) (u v : I→ChargedSpace) :=
  Matrix.det (fun i j => inner ℂ (u i) (S (v j)))

/-- Every fixed finite collection of charged probes has a finite
normalized minor at the physical mass bound. The cutoff minor, weight
and normalization all use the same Fourier compression. -/
theorem normalized_open_minor {m w g : ℝ} (hm : 0<m) (hw : 0≤w) (hg : g∈Set.Icc (0:ℝ) 1)
    (μ : Measure Ω) [IsProbabilityMeasure μ] (h : Ω→Fin 4→ℝ)
    (hh : ∀ j,Measurable (fun y => h y j)) (supp : ∀ y j,h y j∈Set.Icc (1:ℝ) 2)
    (F : Ω→Fin 4→Bool→Torus→ℂ)
    (hF : ∀ j b,Measurable (fun p : Ω×Torus => F p.1 j b p.2))
    (unit : ∀ y j x,‖F y j true x‖=1)
    (rev : ∀ y j x,F y j false x=conj (F y j true (x-wilsonAxisDisplacement j (h y j)))) :
    ∃ (W : Ω→ℝ) (S : Ω→ChargedSpace→L[ℂ]ChargedSpace),
      (∀ y,Tendsto (fun s => sampleWeight s m w g (h y) (F y)) atTop (𝓝 (W y:ℂ))) ∧
      Integrable W μ ∧ 0<∫ y,W y ∂μ ∧
      (∀ y, ‖S y‖≤m⁻¹ ∧ ∃ (hs : Summable (fun q : FourierSpinSlot×FourierSpinSlot =>
        ‖chargedKernel m w g (h y) (F y) q.1 q.2‖^2)) (R : ChargedSpace→L[ℂ]ChargedSpace),
        R*relativeBlock hs=1 ∧ relativeBlock hs*R=1 ∧ S y=R*principalDivision hm hw) ∧
      ∀ (u v : I→ChargedSpace) (f : Ω→ℂ), Integrable f μ →
        Integrable (fun y => f y*(W y:ℂ)*openMinor (S y) u v) μ ∧
        Tendsto (fun s =>
          (∫ y, f y*((sampleWeight s m w g (h y) (F y)).re:ℂ)*cutMinor s m w g (h y) (F y) u v ∂μ) /
          Complex.ofReal (∫ y,(sampleWeight s m w g (h y) (F y)).re ∂μ))
          atTop (𝓝 ((∫ y, f y*(W y:ℂ)*openMinor (S y) u v ∂μ)/Complex.ofReal (∫ y,W y ∂μ))) := by
  obtain ⟨W,wt,hW,wInt,sw,_,_,pos,wlim⟩ := measured_partition hm hw hg μ h hh supp F hF unit rev
  have forward (y : Ω) (j) : Measurable (F y j true) :=
    (hF j true).comp (measurable_const.prodMk measurable_id)
  choose R left right mass conv using fun y => measured_open_propagator hm hw hg (h y)
    (fun j => (supp y j).1) (F y) (forward y) (unit y) (rev y)
  let S (y : Ω) := R y*principalDivision hm hw
  refine ⟨W,S,wt,wInt,pos,(fun y => ⟨mass y,_,R y,left y,right y,rfl⟩),?_⟩
  intro u v f hf
  let C := probeBudget m u v
  let Y (s : Finset TorusMode) (y : Ω) := cutMinor s m w g (h y) (F y) u v
  let Z (y : Ω) := openMinor (S y) u v
  have hy (s : Finset TorusMode) : Measurable (Y s) := by
    apply measurable_det
    exact fun i j => cut_pair_measurable s m w g hh hF (u i) (v j)
  have ybound (s y) : ‖Y s y‖≤C := probe_det_bound u v _ fun i j => cut_pair_bound hm hw hg (h y) (F y)
    (forward y) (unit y) (rev y) s (u i) (v j)
  have yz (y : Ω) : Tendsto (fun s => Y s y) atTop (𝓝 (Z y)) := by
    apply (continuous_id.matrix_det (R:=ℂ)).continuousAt.tendsto.comp
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_pi_nhds.mpr
    intro j
    exact tendsto_const_nhds.inner (𝕜:=ℂ) (conv y (v j))
  have mz : Measurable Z := measurable_of_tendsto_metrizable' atTop hy (tendsto_pi_nhds.mpr yz)
  have bound (y) : ‖Z y‖≤C := le_of_tendsto' (yz y).norm (fun s => ybound s y)
  let ws (s : Finset TorusMode) (y : Ω) := (sampleWeight s m w g (h y) (F y)).re
  have wsM (s) : Measurable (ws s) := Complex.continuous_re.measurable.comp (sample_weight_measurable s m w g hh hF)
  have wsB (s y) : ‖(ws s y:ℂ)‖≤weightUpper m w := by
    obtain ⟨_,_,_,_,cut⟩ := measured_weight_limit hm hw hg (h y) (supp y) (F y) (forward y) (unit y) (rev y)
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ((weight_lower_pos m w).le.trans (cut s).2.1)]
    exact (cut s).2.2
  have limitW (y) : Tendsto (fun s => (ws s y:ℂ)) atTop (𝓝 (W y:ℂ)) :=
    Complex.continuous_ofReal.continuousAt.tendsto.comp (Complex.continuous_re.continuousAt.tendsto.comp (wt y))
  have dom := (hf.norm.mul_const (weightUpper m w)).mul_const C
  have major (a t : ℂ) (ha : ‖a‖≤weightUpper m w) (ht : ‖t‖≤C) (y : Ω) :
      ‖f y*a*t‖≤(‖f y‖*weightUpper m w)*C := by
    rw [norm_mul,norm_mul]
    exact mul_le_mul (mul_le_mul_of_nonneg_left ha (norm_nonneg _)) ht (norm_nonneg _) (by unfold weightUpper; positivity)
  have integr : Integrable (fun y => f y*(W y:ℂ)*Z y) μ := dom.mono'
    ((hf.1.mul (Complex.continuous_ofReal.measurable.comp hW).aestronglyMeasurable).mul mz.aestronglyMeasurable)
    (.of_forall fun y => major _ _ (le_of_tendsto' (limitW y).norm (fun s => wsB s y)) (bound y) y)
  refine ⟨integr,?_⟩
  apply Filter.Tendsto.div _ (Complex.continuous_ofReal.continuousAt.tendsto.comp wlim) (Complex.ofReal_ne_zero.mpr pos.ne')
  apply tendsto_integral_filter_of_dominated_convergence (fun y => (‖f y‖*weightUpper m w)*C)
    (.of_forall (fun s => (hf.1.mul (Complex.continuous_ofReal.measurable.comp (wsM s)).aestronglyMeasurable).mul (hy s).aestronglyMeasurable))
    (.of_forall (fun s => .of_forall (fun y => major _ _ (wsB s y) (ybound s y) y))) dom
  exact .of_forall fun y => (tendsto_const_nhds.mul (limitW y)).mul (yz y)

end UV.WilsonCharge
