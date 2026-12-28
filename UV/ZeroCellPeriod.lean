import UV.ZeroGridOscillation

/-! A complete momentum lattice, normalized by d⁴. Each coordinate displacement through the mesh is a reindexing. The average over one translate is the continuum integral. -/

noncomputable section
open Filter Set MeasureTheory Real UV.RelativeSoft UV.SectorPlane UV.FurtherCurvatureShell
open scoped Topology ContDiff
namespace UV.ChargedGrid

set_option maxHeartbeats 1400000
local notation "V" => OSFourSpace

open private unitGrid gridMode grid_bijection unit_volume from UV.RelativeChordConstantVolume
open scoped ENNReal

def series (d : ℝ) (f : V → ℂ) (y : V) :=
  d^4 • ∑' k, f (boxMomentum d k+y)

theorem grid_period (d : ℝ) (f : V → ℂ) (x : V) (i : Fin 4) :
    Function.Periodic (lineAt (series d f) x i) d := by
  intro t
  let a : TorusMode := Pi.single i 1
  have h (k : TorusMode) : boxMomentum d (k+a) =
      boxMomentum d k + d • (osAxis i).val := by
    ext j
    by_cases he : j=i
    · subst j
      simp [a,boxMomentum,ChargedDirichlet.modeVector,osAxis,mul_add]
    · simp [a,boxMomentum,ChargedDirichlet.modeVector,osAxis,Pi.single_apply,
        EuclideanSpace.single_apply,he,Ne.symm he]
  unfold lineAt series
  congr 1
  rw [← (Equiv.addRight a).tsum_eq (fun k => f (boxMomentum d k+(x+t • (osAxis i).val)))]
  apply tsum_congr
  intro k
  rw [Equiv.coe_addRight,h,add_smul]
  congr 1
  abel

theorem unroll {g : V → ℂ} (hg : Integrable g) :
    (∫ y in ZSpan.fundamentalDomain unitGrid,
      ∑' k : TorusMode,g (ChargedDirichlet.modeVector k+y)) = ∫ z,g z := by
  let b := unitGrid
  let L := NormalReciprocalLattice b
  letI : MeasurableVAdd L V := inferInstanceAs (MeasurableVAdd (NormalReciprocalLattice b).toAddSubgroup V)
  letI : VAddInvariantMeasure L V volume := inferInstanceAs (VAddInvariantMeasure (NormalReciprocalLattice b).toAddSubgroup V volume)
  let cell := ZSpan.isAddFundamentalDomain b volume
  have tot := cell.lintegral_eq_tsum'' (fun y => ‖g y‖ₑ)
  have fin : (∑' w : L,∫⁻ y in ZSpan.fundamentalDomain b,‖g ((w:V)+y)‖ₑ)≠⊤ :=
    (show _ = ∫⁻ y,‖g y‖ₑ from tot.symm) ▸ hg.2.ne
  have he (y : V) : (∑' k : TorusMode,g (ChargedDirichlet.modeVector k+y)) =
      ∑' w : L,g ((w:V)+y) :=
    (Equiv.ofBijective gridMode grid_bijection).tsum_eq (fun w : L => g ((w:V)+y))
  simp_rw [he]
  rw [integral_tsum (fun w : L => (hg.comp_add_left (w:V)).aestronglyMeasurable.restrict) fin]
  exact (cell.integral_eq_tsum'' g hg).symm

theorem cell_average {d : ℝ} (hd : 0 < d) {f : V → ℂ} (hf : Integrable f) :
    (∫ y in ZSpan.fundamentalDomain unitGrid,series d f (d • y)) = ∫ z,f z := by
  have e := unroll (hf.comp_smul hd.ne')
  simp only [smul_add] at e
  unfold series boxMomentum
  rw [integral_smul,e,Measure.integral_comp_smul_of_nonneg volume f d (hR:=hd.le)]
  have hdim : Module.finrank ℝ V = 4 := by simp
  rw [hdim,smul_inv_smul₀ (pow_ne_zero 4 hd.ne')]

end UV.ChargedGrid