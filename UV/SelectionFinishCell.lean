import UV.ClosedFinishTrack
import UV.SelectionFinishField

/-! The normalized initial-position measure is uniform on a centered
fundamental cube of side 2π/d. Its normalization never uses the
zero-mass branch for a positive reciprocal spacing. -/
noncomputable section
namespace UV.SeamResummed
open UV.OpticalPairVolume UV.ClosedReturn UV.SectorPlane
open MeasureTheory Real Set
open scoped ENNReal NNReal

theorem return_cell_volume {d : ℝ} (hd : 0<d) :
    volume (returnCell d) = ENNReal.ofReal ((2*π/d)^3) := by
  let a := fun _ : Fin 3 => -(π/d)
  let b := fun _ : Fin 3 => π/d
  let box := univ.pi fun i => Ico (a i) (b i)
  have mb : MeasurableSet box := MeasurableSet.univ_pi fun _ => measurableSet_Ico
  have eq : returnCell d=WithLp.ofLp ⁻¹' box := by
    ext x
    simp only [returnCell,mem_setOf_eq,mem_preimage,box,mem_pi,mem_univ,forall_const]
    rfl
  rw [eq,(PiLp.volume_preserving_ofLp (Fin 3)).measure_preimage mb.nullMeasurableSet,
    Real.volume_pi_Ico]
  have diff (i) : b i-a i=2*π/d := by unfold a b; ring
  simp only [diff,Finset.prod_const,Finset.card_univ,Fintype.card_fin,
    ENNReal.ofReal_pow (by positivity : 0≤2*π/d)]

theorem cell_uniform_eq {d : ℝ} (hd : 0<d) :
    cellUniform d=(volume (returnCell d))⁻¹ • volume.restrict (returnCell d) := by
  let ν : MeasureTheory.FiniteMeasure Spatial := ⟨returnCellLaw d,inferInstance⟩
  have eq : (ν.mass:ℝ≥0∞)=volume (returnCell d) := by
    rw [ν.ennreal_mass]
    change volume.restrict (returnCell d) univ=_
    rw [Measure.restrict_apply_univ]
  have nz : ν.mass≠0 := by
    rw [←ENNReal.coe_ne_zero,eq,return_cell_volume hd]
    exact (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  change (ν.normalize : Measure Spatial) = (volume (returnCell d))⁻¹ • (ν : Measure Spatial)
  rw [ν.toMeasure_normalize_eq_of_nonzero (ν.mass_nonzero_iff.mp nz),←eq,←ENNReal.coe_inv nz]
  ext s _
  exact Measure.coe_nnreal_smul_apply _ _ _

theorem cell_uniform_support {d : ℝ} (hd : 0<d) :
    ∀ᵐ x ∂cellUniform d,∀ i,x i∈Ico (-(π/d)) (π/d) := by
  rw [cell_uniform_eq hd]
  exact Measure.ae_smul_measure (ae_restrict_mem (return_cell_meas d)) _

theorem cell_uniform_integral {d : ℝ} (hd : 0<d) (f : Spatial→ℝ) :
    (∫ x,f x ∂cellUniform d) = (∫ x in returnCell d,f x) / (2*π/d)^3 := by
  rw [cell_uniform_eq hd,return_cell_volume hd,integral_smul_measure,ENNReal.toReal_inv,
    ENNReal.toReal_ofReal (by positivity),smul_eq_mul,←div_eq_inv_mul]


open UV.NeutralTipMaxwell
variable {T : ℝ} {h : ℕ} {τ : Fin h→ℝ}

/-- At the mark the active leg is at its chord's initial point.
The spectator endpoint has not moved. -/
theorem slab_separation_at_hop (ht : StrictMono τ) (q : SlabMarks T) (i : Fin h) :
    slabSeparation (τ,q) (τ i) = hopStart i (τ,q)-q.2.2.2 := by
  unfold slabSeparation hopStart
  simp only [ht.lt_iff_lt,←Finset.sum_filter]
  have eq : Finset.univ.filter (fun j : Fin h => j < i) = Finset.Iio i := by ext j; simp
  rw [eq]

theorem slab_separation_before {t : ℝ} (ht : ∀ i,t≤τ i) (q : SlabMarks T) :
    slabSeparation (τ,q) t=q.2.2.1-q.2.2.2 := by
  simp [slabSeparation,fun i => not_lt.mpr (ht i)]

theorem slab_separation_after {t : ℝ} (ht : ∀ i,τ i<t) (q : SlabMarks T) :
    slabSeparation (τ,q) t=q.2.2.1+(∑ i,hopLift i (τ,q))-q.2.2.2 := by
  simp [slabSeparation,ht]

theorem slab_separation_between {i : Fin h} {t : ℝ} (ht : τ i<t)
    (hp : ∀ j,j < i → τ j<t) (hn : ∀ j,i < j → t≤τ j) (q : SlabMarks T) :
    slabSeparation (τ,q) t=hopStart i (τ,q)+hopLift i (τ,q)-q.2.2.2 := by
  have eq : Finset.univ.filter (fun j : Fin h => τ j<t)=insert i (Finset.Iio i) := by
    ext j
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert,Finset.mem_Iio]
    rcases lt_trichotomy j i with hji | he | hij
    · exact iff_of_true (hp j hji) (Or.inr hji)
    · exact iff_of_true (he ▸ ht) (Or.inl he)
    exact iff_of_false (not_lt.mpr (hn j hij)) (by omega)
  unfold slabSeparation hopStart
  rw [←Finset.sum_filter,eq,Finset.sum_insert (by simp)]
  abel

theorem path_gauss_relative_slab (hT : 0<T) (d : ℝ) (τ : Fin h→ℝ) (q : SlabMarks T) :
    pathGauss d τ q = ∫ t in (0:ℝ)..T,
      coulombEnergy (fun _ => d) ((2*π/d)^3) (q.1.val t)
        (q.2.2.1+(∑ i,if τ i<t then hopLift i (τ,q) else 0)-q.2.2.2) :=
  physical_gauss_eq_full_slab hT.le d Prod.fst
    (fun p:SlabMarks T × ℝ => slabSeparation (τ,p.1) p.2) q

/-- The charge sector uses a single Maxwell field for every length,
time list and initial position. -/
theorem slab_single_gaussian_field {d : ℝ} (hd : 0<d) (T : ℝ) :
    ∃ μ : Measure (CurrentSpace→ℝ), IsProjectiveLimit (α:=fun _ => ℝ) μ
      (UV.WilsonCharge.formCovariance CurrentSpace).family ∧
      ∀ {h:ℕ} (τ : Fin h→ℝ) (e : ℝ) (q : SlabMarks T),
       ((exp (-(e^2*pathGauss d τ q)):ℂ) *
        (∫ X,∏ i,Complex.exp (((e*X (pathCurrent hd τ i q):ℝ):ℂ)*Complex.I) ∂μ)).re =
        selectionGaussian (pathCurrent hd τ) (pathGauss d τ) e q := by
  obtain ⟨μ,p,read⟩ := selection_joint_realization CurrentSpace
  exact ⟨μ,p,fun τ e q => read (pathCurrent hd τ) (pathGauss d τ) e q⟩

end UV.SeamResummed
