import UV.OpticalAngularCurrentBasis
import UV.OpticalHeatSpectralMass

/-! Current vectors before a final radial projection. Their overlaps with
the true ground eigenstate recover the positive Wilson transition, now as
a lower bound on the spectrum of the entire propagated state. -/

noncomputable section
namespace UV.OpticalCurrentCone
open MeasureTheory Real Set UV.SectorPlane UV.CollarEigenmode
open UV.ContinueCollarHSIdentity (radialMeasure radial_measure_eq_open)
open scoped InnerProductSpace Topology ENNReal

private def linkVec (κ v : ℝ) (u : UnitVector Three) (P k : Three) (r s : ℝ) : Three :=
  (v*exp (-(sqrt (calibratedWidth κ r)*‖P‖))) • mark (calibratedWidth κ r) u (k+s • P)

private theorem link_meas (κ v : ℝ) (u : UnitVector Three) (P : Three) :
    Measurable (fun w : (Three×ℝ)×ℝ => linkVec κ v u P w.1.1 w.1.2 w.2) := by
  dsimp only [linkVec,mark]
  have ht := width_measurable κ
  fun_prop

private theorem link_bound {κ : ℝ} (hκ : 0<κ) (v : ℝ) (u : UnitVector Three) (P k : Three) (r s : ℝ) :
    ‖linkVec κ v u P k r s‖ ≤ |v| *3 := by
  simp only [linkVec,norm_smul,Real.norm_eq_abs,abs_mul,abs_of_pos (exp_pos _)]
  have hm : exp (-(sqrt (calibratedWidth κ r)*‖P‖)) ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (sqrt_nonneg _) (norm_nonneg P)))
  exact mul_le_mul (mul_le_of_le_one_right (abs_nonneg _) hm) (mark_bound (width_pos hκ r).le u _) (norm_nonneg _) (abs_nonneg _)

def currentRow (κ v : ℝ) (u : UnitVector Three) (P k : Three) (r : ℝ) : Three :=
  ∫ s,linkVec κ v u P k r s ∂chord

theorem currentRow_meas (κ v : ℝ) (u : UnitVector Three) (P : Three) :
    Measurable (fun z : Three×ℝ => currentRow κ v u P z.1 z.2) :=
  (link_meas κ v u P).stronglyMeasurable.integral_prod_right'.measurable

theorem currentRow_bound {κ : ℝ} (hκ : 0<κ) (v : ℝ) (u : UnitVector Three) (P k : Three) (r : ℝ) :
    ‖currentRow κ v u P k r‖ ≤ |v| *3 := by
  simpa only [measureReal_univ_eq_one,mul_one] using norm_integral_le_of_norm_le_const
    (μ:=chord) (f:=fun s => linkVec κ v u P k r s) (.of_forall (link_bound hκ v u P k r))

def currentCoordinate (κ v : ℝ) (u : UnitVector Three) (P k : Three) (i : Fin 3) (r : ℝ) :=
  r^2*neutralProfile r*currentRow κ v u P k r i

theorem currentCoordinate_meas (κ v : ℝ) (u : UnitVector Three) (P : Three) (i : Fin 3) :
    Measurable (fun z : Three×ℝ => currentCoordinate κ v u P z.1 i z.2) := by
  exact ((measurable_snd.pow_const 2).mul (neutral_profile_normalized.1.comp measurable_snd)).mul
    ((EuclideanSpace.proj i : Three →L[ℝ] ℝ).measurable.comp (currentRow_meas κ v u P))

theorem currentCoordinate_memLp {κ : ℝ} (hκ : 0<κ) (v : ℝ) (u : UnitVector Three) (P k : Three) (i : Fin 3) :
    MemLp (currentCoordinate κ v u P k i) 2 radialMeasure := by
  have hm := (currentCoordinate_meas κ v u P i).comp ((measurable_const (a:=k)).prodMk measurable_id)
  apply (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr
  rw [radial_measure_eq_open]
  have hi := neutral_profile_normalized.2.2.2.1.mul_const ((|v| *3)^2)
  apply hi.mono' (hm.pow_const 2).aestronglyMeasurable
  filter_upwards with r
  have cap := (PiLp.norm_apply_le (currentRow κ v u P k r) i).trans (currentRow_bound hκ v u P k r)
  have sq := pow_le_pow_left₀ (norm_nonneg _) cap 2
  rw [Real.norm_eq_abs,sq_abs] at sq
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  calc _ = (r^4*neutralProfile r^2) * (currentRow κ v u P k r i)^2 := by dsimp [currentCoordinate]; ring
       _ ≤ _ := mul_le_mul_of_nonneg_left sq (by positivity)

def currentVector {κ : ℝ} (hκ : 0<κ) (v : ℝ) (u : UnitVector Three) (P k : Three) (i : Fin 3) : RealRadialL2 :=
  (currentCoordinate_memLp hκ v u P k i).toLp _

private theorem projected_coordinate (μ : Measure ℝ) [IsFiniteMeasure μ] {κ : ℝ} (hκ : 0<κ)
    (v : ℝ) (u : UnitVector Three) (P k : Three) (i : Fin 3) :
    (projected μ (fun r => sqrt (calibratedWidth κ r)) (calibratedWidth κ) v u P k) i =
      ∫ r,currentRow κ v u P k r i ∂μ := by
  let F := fun (z : ℝ×ℝ) => linkVec κ v u P k z.1 z.2
  have hF : Measurable F := by
    dsimp only [F,linkVec,mark]
    have ht := width_measurable κ
    fun_prop
  have joint : Integrable F (μ.prod chord) := (integrable_const (μ:=μ.prod chord) (|v| *3)).mono'
    hF.aestronglyMeasurable (.of_forall fun z => link_bound hκ v u P k z.1 z.2)
  have repr : projected μ (fun r => sqrt (calibratedWidth κ r)) (calibratedWidth κ) v u P k =
      ∫ r,currentRow κ v u P k r ∂μ := integral_prod _ joint
  rw [repr]
  exact ((EuclideanSpace.proj i : Three →L[ℝ] ℝ).integral_comp_comm joint.integral_prod_left).symm

private theorem coordinate_overlap {κ : ℝ} (hκ : 0<κ) (v : ℝ) (u : UnitVector Three) (P k : Three) (i : Fin 3)
    (g : RealRadialL2) (χ : ℝ → ℝ) (hp : ∀ r∈Ioo (0:ℝ) 1,0<χ r)
    (hg : ∀ᵐ r ∂radialMeasure, g r=r^2*χ r) :
    ⟪g,currentVector hκ v u P k i⟫_ℝ =
    ∫ r, (ENNReal.ofReal (r^4*neutralProfile r*χ r)).toReal • currentRow κ v u P k r i ∂radialMeasure := by
  rw [L2.inner_def]
  apply integral_congr_ae
  have on : ∀ᵐ r ∂radialMeasure, r∈Ioo (0:ℝ) 1 := radial_measure_eq_open ▸ ae_restrict_mem measurableSet_Ioo
  filter_upwards [hg,MemLp.coeFn_toLp (currentCoordinate_memLp hκ v u P k i),on] with r gr cr hr
  change currentVector hκ v u P k i r = currentCoordinate κ v u P k i r at cr
  have hpos : 0≤r^4*neutralProfile r*χ r :=
    mul_nonneg (mul_nonneg (by positivity) (neutral_profile_normalized.2.1 r hr).le) (hp r hr).le
  rw [gr,cr,ENNReal.toReal_ofReal hpos,smul_eq_mul]
  change currentCoordinate κ v u P k i r*(r^2*χ r) = _
  dsimp only [currentCoordinate]
  ring

theorem currentVector_ground {κ : ℝ} (hκ : 0<κ) (v : ℝ) (u : UnitVector Three) (P k : Three) (i : Fin 3)
    (g : RealRadialL2) (χ : ℝ → ℝ) (hm : Measurable χ) (hp : ∀ r∈Ioo (0:ℝ) 1,0<χ r)
    (hn : Integrable (fun r => r^4*χ r^2) interior) (hg : ∀ᵐ r ∂radialMeasure, g r=r^2*χ r) :
    ⟪g,currentVector hκ v u P k i⟫_ℝ =
      (projected (radialOverlap neutralProfile χ) (fun r => sqrt (calibratedWidth κ r)) (calibratedWidth κ) v u P k) i := by
  let μ := radialOverlap neutralProfile χ
  obtain ⟨hφ,hpos,⟨C,hc⟩,_,_⟩ := neutral_profile_normalized
  obtain ⟨fin,_,_⟩ := calibrated_overlap hφ hm (fun r hr => ⟨hpos r hr,hp r hr⟩) hc hn hκ
  letI : IsFiniteMeasure μ := fin
  rw [projected_coordinate μ hκ v u P k i,coordinate_overlap hκ v u P k i g χ hp hg]
  unfold μ radialOverlap
  rw [show interior = radialMeasure from radial_measure_eq_open.symm]
  symm
  exact integral_withDensity_eq_integral_toReal_smul₀ (μ:=radialMeasure) (f:=fun r => ENNReal.ofReal (r^4*neutralProfile r*χ r))
    (((measurable_id.pow_const 4).mul hφ |>.mul hm).ennreal_ofReal.aemeasurable) (.of_forall fun _ => ENNReal.ofReal_lt_top) _

theorem currentVector_projection_meas {κ : ℝ} (hκ : 0<κ) (v : ℝ) (u : UnitVector Three) (P : Three) (i : Fin 3)
    (f : RealRadialL2) : Measurable (fun k => ⟪f,currentVector hκ v u P k i⟫_ℝ) := by
  have h := ((currentCoordinate_meas κ v u P i).mul ((Lp.stronglyMeasurable f).measurable.comp measurable_snd)).stronglyMeasurable.integral_prod_right' (ν:=radialMeasure)
  convert h.measurable using 1
  funext k
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [MemLp.coeFn_toLp (currentCoordinate_memLp hκ v u P k i)] with r hr
  change currentVector hκ v u P k i r = _ at hr
  rw [hr]; rfl

/-- In each outgoing radial mode the spin sum is precisely the Dirac
opposite-band trace of the mode-resolved two first Wilson insertions. -/
theorem current_mode_trace {κ : ℝ} (hκ : 0<κ) (v : ℝ) (u : UnitVector Three) (P k : Three) (f : RealRadialL2) :
    transitionSquare (WithLp.toLp 2 (fun i => ⟪f,currentVector hκ v u P k i⟫_ℝ) : Three)
      = 2*(∑ i, ⟪f,currentVector hκ v u P k i⟫_ℝ^2) := by
  simp only [transition_square,EuclideanSpace.norm_sq_eq,Real.norm_eq_abs,sq_abs]
  rfl

theorem current_ground_trace {κ : ℝ} (hκ : 0<κ) (v : ℝ) (u : UnitVector Three) (P k : Three)
    (g : RealRadialL2) (χ : ℝ → ℝ) (hm : Measurable χ) (hp : ∀ r∈Ioo (0:ℝ) 1,0<χ r)
    (hn : Integrable (fun r => r^4*χ r^2) interior) (hg : ∀ᵐ r ∂radialMeasure, g r=r^2*χ r) :
    transitionSquare (projected (radialOverlap neutralProfile χ) (fun r => sqrt (calibratedWidth κ r))
      (calibratedWidth κ) v u P k) = 2*(∑ i, ⟪g,currentVector hκ v u P k i⟫_ℝ^2) := by
  rw [←current_mode_trace]
  congr 1
  ext i
  exact (currentVector_ground hκ v u P k i g χ hm hp hn hg).symm

end UV.OpticalCurrentCone
