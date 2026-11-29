import UV.HeatLinkPeriodicGauge
import UV.ContinueTwoBandFourierTrace

/-! The two chiral components of the actual periodized real-background
Dirac hop. Spin indices carry counting measure on each two-component space. -/

noncomputable section
open MeasureTheory Filter Real Set UV.SectorPlane
open scoped ENNReal RealInnerProductSpace ComplexConjugate
namespace UV.HeatLinkMarks

def spinSlot (upper : Bool) : Fin 2 → Fin 4 := if upper then ![0,3] else ![1,2]

private theorem gamma_same (u : Bool) (μ : Fin 4) (i j : Fin 2) :
    euclideanGamma μ (spinSlot u i) (spinSlot u j)=0 := by
  cases u <;> fin_cases μ <;> fin_cases i <;> fin_cases j <;> rfl

theorem spin_same (u : Bool) (σ : ℝ) (v : OSFourSpace) (i j : Fin 2) :
    spinKernel σ v (spinSlot u i) (spinSlot u j)=0 := by
  simp [spinKernel,diracSlash,Matrix.sum_apply, gamma_same]

theorem endpoint_same (b : NormalReciprocalBasis) {σ : ℝ} (hσ : 0<σ)
    (e : ℝ) (A : OSFourSpace → OSFourSpace) (x y : OSFourSpace) (u : Bool) (i j : Fin 2) :
    endpointSpin b σ e A x y (spinSlot u i,spinSlot u j)=0 := by
  rw [entry_sum b hσ]
  simp [liftedEntry,spin_same]

theorem chord_continuous (e : ℝ) {A : OSFourSpace → OSFourSpace} (hA : Continuous A) :
    Continuous (fun p : OSFourSpace × OSFourSpace => chordPhase e A p.1 p.2) := by
  have h : Continuous (fun p : OSFourSpace × OSFourSpace => ∫ t in (0:ℝ)..1, ⟪p.2,A (p.1+t • p.2)⟫) := by
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    unfold Function.uncurry
    fun_prop
  unfold chordPhase; fun_prop

private theorem lift_entry_le {σ : ℝ} (hσ : 0<σ) (e : ℝ) (A : OSFourSpace → OSFourSpace)
    (x v : OSFourSpace) (i j : Fin 4) : ‖liftedEntry σ e A x v i j‖ ≤ liftSize σ v := by
  rw [liftedEntry,norm_mul,chordPhase_norm,one_mul,←spinHS_norm hσ]
  exact PiLp.norm_apply_le (spinHS σ v) (i,j)

theorem endpoint_entry_limit (b : NormalReciprocalBasis) {σ : ℝ} (hσ : 0<σ) (e : ℝ)
    (A : OSFourSpace → OSFourSpace) (x y : OSFourSpace) (i j : Fin 4) :
    HasSum (fun w : NormalReciprocalLattice b => liftedEntry σ e A x ((w:OSFourSpace)+(y-x)) i j)
      (endpointSpin b σ e A x y (i,j)) := by
  rw [entry_sum b hσ]
  exact ((lift_sum b hσ (y-x)).of_norm_bounded (fun w => lift_entry_le hσ ..)).hasSum

theorem endpoint_entry_measurable (b : NormalReciprocalBasis) {σ : ℝ} (hσ : 0<σ) (e : ℝ)
    {A : OSFourSpace → OSFourSpace} (hA : Continuous A) (i j : Fin 4) :
    Measurable (fun p : OSFourSpace × OSFourSpace => endpointSpin b σ e A p.1 p.2 (i,j)) := by
  let v := fun (w : NormalReciprocalLattice b) (p : OSFourSpace × OSFourSpace) => (w:OSFourSpace)+(p.2-p.1)
  have h (w : NormalReciprocalLattice b) : Continuous (fun p : OSFourSpace × OSFourSpace => liftedEntry σ e A p.1 (v w p) i j) := by
    have hv : Continuous (v w) := continuous_const.add (continuous_snd.sub continuous_fst)
    apply ((chord_continuous e hA).comp (continuous_fst.prodMk hv)).mul
    simp only [spinKernel,diracSlash, Matrix.smul_apply, Matrix.sum_apply]
    unfold density wilsonHeatWindow; fun_prop
  apply measurable_of_tendsto_metrizable' (atTop : Filter (Finset (NormalReciprocalLattice b)))
    (fun s => Finset.measurable_sum s (fun w _ => (h w).measurable))
  exact tendsto_pi_nhds.mpr fun p => endpoint_entry_limit b hσ e A p.1 p.2 i j

theorem endpoint_entry_bound (b : NormalReciprocalBasis) {σ : ℝ} (hσ : 0<σ) :
    ∃ B : ℝ, 0≤B ∧ ∀ (e : ℝ) (A : OSFourSpace → OSFourSpace) (x y : OSFourSpace) (i j : Fin 4),
      ‖endpointSpin b σ e A x y (i,j)‖≤B := by
  obtain ⟨B,hB,H⟩ := uniform_lift_sum b hσ
  refine ⟨B,hB,fun e A x y i j => ?_⟩
  let f := fun w : NormalReciprocalLattice b => liftedEntry σ e A x ((w:OSFourSpace)+(y-x)) i j
  have h := (H (y-x)).1.of_nonneg_of_le (fun w => norm_nonneg (f w)) (fun w => lift_entry_le hσ ..)
  rw [entry_sum b hσ]
  exact (norm_tsum_le_tsum_norm h).trans ((h.tsum_le_tsum (fun w => lift_entry_le hσ ..) (H (y-x)).1).trans (H (y-x)).2)

abbrev ChiralPoint := OSFourSpace × Fin 2

def cellVolume (b : NormalReciprocalBasis) : Measure OSFourSpace := volume.restrict (ZSpan.fundamentalDomain b)

instance (b : NormalReciprocalBasis) : IsFiniteMeasure (cellVolume b) where
  measure_univ_lt_top := by
    rw [cellVolume,Measure.restrict_apply_univ]
    exact (ZSpan.fundamentalDomain_isBounded b).measure_lt_top

def chiralVolume (b : NormalReciprocalBasis) := (cellVolume b).prod (Measure.count : Measure (Fin 2))

instance (b : NormalReciprocalBasis) : IsFiniteMeasure (chiralVolume b) :=
  inferInstanceAs (IsFiniteMeasure ((cellVolume b).prod (Measure.count : Measure (Fin 2))))

private theorem spin_coord_measurable (u : Bool) (b : NormalReciprocalBasis) {σ : ℝ} (hσ : 0<σ)
    (e : ℝ) {A : OSFourSpace → OSFourSpace} (hA : Continuous A) :
    Measurable (fun p : ChiralPoint × ChiralPoint => endpointSpin b σ e A p.1.1 p.2.1 (spinSlot u p.1.2,spinSlot (!u) p.2.2)) := by
  let f := fun p : (OSFourSpace × OSFourSpace) × (Fin 2 × Fin 2) =>
    endpointSpin b σ e A p.1.1 p.1.2 (spinSlot u p.2.1,spinSlot (!u) p.2.2)
  have h : Measurable f := measurable_from_prod_countable_left (f := f) (fun ij =>
    endpoint_entry_measurable b hσ e hA (spinSlot u ij.1) (spinSlot (!u) ij.2))
  let g := fun p : ChiralPoint × ChiralPoint => ((p.1.1,p.2.1),(p.1.2,p.2.2))
  have hg : Measurable g := (measurable_fst.fst.prodMk measurable_snd.fst).prodMk (measurable_fst.snd.prodMk measurable_snd.snd)
  exact Measurable.comp (f := g) (g := f) h hg

def chiralKernel (u : Bool) (b : NormalReciprocalBasis) {σ : ℝ} (hσ : 0<σ)
    (e m : ℝ) {A : OSFourSpace → OSFourSpace} (hA : Continuous A) : SlabKernel.Bounded ChiralPoint where
  val x y := (m:ℂ)⁻¹*endpointSpin b σ e A x.1 y.1 (spinSlot u x.2,spinSlot (!u) y.2)
  measurable := (measurable_const (a := (m:ℂ)⁻¹)).mul (spin_coord_measurable u b hσ e hA)
  bound := ‖(m:ℂ)⁻¹‖*(endpoint_entry_bound b hσ).choose
  nonneg := mul_nonneg (norm_nonneg _) (endpoint_entry_bound b hσ).choose_spec.1
  bounded x y := by rw [norm_mul]; exact mul_le_mul_of_nonneg_left ((endpoint_entry_bound b hσ).choose_spec.2 ..) (norm_nonneg _)

end UV.HeatLinkMarks
