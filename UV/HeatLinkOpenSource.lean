import UV.HeatLinkOpenLaw

/-! Absolute convergence of the finite open four-spinor minors under
the same depth and the same sampled real connection as the chiral vacuum. -/

noncomputable section
open MeasureTheory Real Set UV.SectorPlane UV.HeatLinkDeterminant UV.HeatLinkGround
open scoped ComplexInnerProductSpace ENNReal
attribute [local instance] Measure.Subtype.measureSpace
namespace UV.HeatLinkMarks

def openMinor {b : NormalReciprocalBasis} {σ m : ℝ} (hσ : 0<σ) (hm : 0<m) (e : ℝ)
    {A : OSFourSpace → OSFourSpace} (hA : Continuous A) (hper : LatticePeriodic b A)
    {n : ℕ} (v w : Fin n → SpinSpace b) := Matrix.det (fun i j =>
      inner ℂ (v i) (massiveInverse hm (full_skew hσ e hA hper) (w j)))

theorem open_minor_parameter {Y : Type*} [MeasurableSpace Y] (b : NormalReciprocalBasis) {σ e : Y → ℝ} (hσ : Measurable σ)
    (hp : ∀ z, 0<σ z) (he : Measurable e) {m : ℝ} (hm : 0<m) {A : Y → OSFourSpace → OSFourSpace}
    (hA : Measurable (Function.uncurry A)) (cA : ∀ z, Continuous (A z)) (hper : ∀ z, LatticePeriodic b (A z))
    {n : ℕ} (v w : Fin n → SpinSpace b) :
    Measurable (fun z => openMinor (hp z) hm (e z) (cA z) (hper z) v w) := by
  classical
  simp only [openMinor,Matrix.det_apply,Units.smul_def,zsmul_eq_mul]
  exact Finset.measurable_sum _ fun s _ => measurable_const.mul (Finset.measurable_prod _ fun i _ =>
    open_pair_parameter b hσ hp he hm hA cA hper (v (s i)) (w i))

theorem open_source_integrable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (b : NormalReciprocalBasis) {m α d q E : ℝ} (hm : 0<m) (hα : 0<α) (hd : 1<d) (hq : 0<q)
    (u g : ℝ → ℝ) (huc : ContinuousOn u (Icc 0 1)) (hz : u 0=0) (hp : ∀ r∈Ioo 0 1, 0<u r)
    (hu : ∀ r∈Ioo 0 1, HasDerivAt u (g r) r) (hg : ∀ r∈Ioo 0 1, HasDerivAt g ((potential d q r-E)*u r) r)
    (hregime : 3*α<d-1 ∨ (d-1=3*α ∧ volume.real (ZSpan.fundamentalDomain b)/(32*π^2*m^2)≤2*q/(d-1)))
    {A : DepthPoint × Ω → OSFourSpace → OSFourSpace} (hA : Measurable (Function.uncurry A))
    (cA : ∀ z, Continuous (A z)) (hper : ∀ z, LatticePeriodic b (A z))
    {I : Type} [DecidableEq I] (basis : HilbertBasis I ℂ (ChiralSpace b))
    (e : ℝ) {n : ℕ} (v w : Fin n → SpinSpace b) {J : Ω → ℂ} (hJ : Integrable J P) :
    Integrable (fun z : DepthPoint × Ω => (vacuumDensity b α m u cA basis e z:ℂ) *
      openMinor (width_pos α z.1) hm e (cA z) (hper z) v w * J z.2) (volume.prod P) := by
  letI : Countable I := chiral_index_countable basis
  let F := vacuumDensity b α m u cA basis e
  let M := fun z : DepthPoint × Ω => openMinor (width_pos α z.1) hm e (cA z) (hper z) v w
  have hs : Measurable (fun z : DepthPoint × Ω => width α z.1) := by unfold width; fun_prop
  have hZ := vacuum_parameter b hs (fun z => width_pos α z.1) (measurable_const (a := e)) m hA cA basis
  have huc' : Continuous (fun r : DepthPoint => u r) := continuousOn_iff_continuous_restrict.mp (huc.mono Ioc_subset_Icc_self)
  have hF : Measurable F := ((huc'.measurable.comp measurable_fst).pow_const 2).mul hZ
  have hM : Measurable M := open_minor_parameter b hs (fun z => width_pos α z.1) measurable_const hm hA cA hper v w
  let L := ∏ i, (‖v i‖*(m⁻¹*‖w i‖))
  obtain ⟨C,c,hC,hc,H⟩ := real_background_sections b
  let B := volume.real (ZSpan.fundamentalDomain b)/(32*π^2*m^2)
  have hB : 0≤B := by dsimp [B]; positivity
  obtain ⟨_,_,_,hi⟩ := background_radial_cap hd hq u g huc hz hp hu hg hB hC hc hregime
  let G := fun r : DepthPoint => u r^2*exp (backgroundCap α B C c r)
  have hG : Integrable G := (integrableOn_iff_comap_subtypeVal measurableSet_Ioc).mp hi
  apply ((hG.mul_const L).mul_prod hJ.norm).mono'
    (((Complex.continuous_ofReal.measurable.comp hF).mul hM).aestronglyMeasurable.mul hJ.aestronglyMeasurable.comp_snd)
  refine ae_of_all _ fun z => ?_
  obtain ⟨h₁,h₂,_⟩ := H (width_pos α z.1) (width_le_one hα.le z.1) hm e (cA z) (hper z) basis basis
  have hpF : 0≤F z := mul_nonneg (sq_nonneg _) (zero_le_one.trans h₁)
  have hbF : F z≤G z.1 := mul_le_mul_of_nonneg_left (h₂.trans_eq (congrArg exp (cap_matches_width z.1.property.1))) (sq_nonneg _)
  have hbM : ‖M z‖≤L := open_minor_bound (width_pos α z.1) hm e (cA z) (hper z) v w
  change ‖(F z:ℂ)*M z*J z.2‖ ≤ G z.1*L*‖J z.2‖
  rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_of_nonneg hpF]
  exact mul_le_mul_of_nonneg_right (mul_le_mul hbF hbM (norm_nonneg _) (hpF.trans hbF)) (norm_nonneg _)

end UV.HeatLinkMarks
