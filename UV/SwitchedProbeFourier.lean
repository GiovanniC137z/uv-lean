import UV.SwitchedProbeReadout

/-! Agreement of the compact torus probe with its lifted spatial character
and the unit-polarized chord used in the neutral obstruction. -/
noncomputable section
namespace UV.ClosedReturn
open Real Set MeasureTheory UV.SectorPlane
open scoped RealInnerProductSpace
open private chordSlope from UV.ClosedReturnRadialObstruction
attribute [local instance] Real.fact_zero_lt_one

theorem probe_point_character {L : ℝ} (k : OrderedHopWinding) (x : Spatial) :
    UnitAddTorus.mFourier k (probePoint L x) =
      twoBandDisplacementWave (orderedTorusMomentum (fun _ => 2*π/L) k) x := by
  have coord (i : Fin 3) : fourier (k i) ((x i/L : ℝ) : UnitAddCircle) =
      Complex.exp (Complex.I*(2*π*(k i:ℝ)*(x i/L):ℝ)) := by
    rw [fourier_coe_apply]; push_cast; ring_nf
  change ∏ i,fourier (k i) ((x i/L : ℝ) : UnitAddCircle) = _
  simp_rw [coord]
  rw [←Complex.exp_sum,twoBandDisplacementWave,EuclideanSpace.inner_eq_star_dotProduct,star_trivial]
  unfold dotProduct
  push_cast
  congr 1; rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  change Complex.I*(2*Real.pi*(k i:ℂ)*((x i:ℂ)/L))=
    ((((2*Real.pi/L)*(k i:ℝ):ℝ):ℂ)*(x i:ℂ))*Complex.I
  push_cast; ring

/-- A genuine transverse spatial mode with arbitrary continuous complex time
amplitude; the real part supplies the real background on the compact slab. -/
def modeProbe {L T : ℝ} (b : TransverseMode (2*π/L)) (a : C(Icc (0:ℝ) T,ℂ)) :
    C(Icc (0:ℝ) T × ProbeTorus,Spatial) where
  toFun q := (a q.1*UnitAddTorus.mFourier b.winding q.2).re • (b.polarization : Spatial)
  continuous_toFun := by fun_prop

theorem harmonic_mode_probe {L T : ℝ} (b : TransverseMode (2*π/L))
    (a : C(Icc (0:ℝ) T,ℂ)) (t : Icc (0:ℝ) T) {r : ℝ} (hr : 0≤r) (x : Spatial) :
    let p := orderedTorusMomentum (fun _ => 2*π/L) b.winding
    harmonicProbe L (modeProbe b a) t r x =
      (exp (-r*‖p‖)*(a t*twoBandDisplacementWave p x).re) • (b.polarization : Spatial) := by
  intro p
  let c := a t*twoBandDisplacementWave p x
  have ig : Integrable (fun q => c*twoBandDisplacementWave p (readoutOffset r q)) readoutLaw := by
    letI := UV.ClosedReturn.readoutProbability
    apply (integrable_const ‖c‖).mono' (by unfold twoBandDisplacementWave readoutOffset; fun_prop)
    exact ae_of_all _ fun q => by rw [norm_mul,twoBand_displacement_wave_norm,mul_one]
  have translated (q) : a t*UnitAddTorus.mFourier b.winding (probePoint L (x+readoutOffset r q)) =
      c*twoBandDisplacementWave p (readoutOffset r q) := by
    rw [probe_point_character]
    dsimp [c,p,twoBandDisplacementWave]
    rw [inner_add_left,Complex.ofReal_add,add_mul,Complex.exp_add,mul_assoc]
  unfold harmonicProbe modeProbe
  simp only [ContinuousMap.coe_mk,translated,integral_smul_const]
  congr 1
  rw [←RCLike.re_eq_complex_re,integral_re ig,integral_const_mul,harmonic_readout_character hr]
  change (c * (↑(Real.exp (-r*‖p‖)):ℂ)).re = Real.exp (-r*‖p‖)*c.re
  rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,mul_comm]

/-- The earlier early-hop definition is precisely the constant unit-amplitude
cosine probe on a lifted chord of displacement √r y. -/
theorem measured_chord_eq_probe {L T : ℝ} (b : TransverseMode (2*π/L))
    (t : Icc (0:ℝ) T) {r : ℝ} (hr : 0≤r) (x y : Spatial) :
    probeChord L (modeProbe b 1) t r x (sqrt r • y) = measuredChord b x y r := by
  let p := orderedTorusMomentum (fun _ => 2*π/L) b.winding
  unfold probeChord measuredChord chordSlope
  simp_rw [harmonic_mode_probe b 1 t hr]
  simp only [ContinuousMap.one_apply,one_mul,real_inner_smul_left,real_inner_smul_right]
  let c := sqrt r*(exp (-r*‖p‖)*⟪(b.polarization : Spatial),y⟫)
  have val (s : ℝ) : (twoBandDisplacementWave p (x+s • sqrt r • y)).re =
      cos (⟪p,x⟫+s*sqrt r*⟪p,y⟫) := by
    simp [twoBandDisplacementWave,Complex.exp_re,inner_add_left,real_inner_smul_left,real_inner_comm x p,real_inner_comm y p,mul_assoc]
  change (∫ s in (0:ℝ)..1, sqrt r*(exp (-r*‖p‖)*(twoBandDisplacementWave p (x+s • sqrt r • y)).re*⟪(b.polarization : Spatial),y⟫))=_
  simp_rw [val]
  calc
    _ = ∫ s in (0:ℝ)..1, c*cos (⟪p,x⟫+s*sqrt r*⟪p,y⟫) := by
      apply intervalIntegral.integral_congr; intro s _; dsimp [c,p]; ring
    _ = _ := by rw [intervalIntegral.integral_const_mul]; dsimp [c,p]; ring

end UV.ClosedReturn
