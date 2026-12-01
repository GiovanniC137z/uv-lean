import UV.ClosedReturnRadialObstruction
import UV.HeatMeasure
import UV.ThermalPairInteractionTorus

/-! Harmonic readout of a spatial probe on the fixed cubic torus. The
auxiliary variables realize the positive Poisson average in three spatial
dimensions. The depth does not change the time of either probe insertion. -/
noncomputable section
namespace UV.ClosedReturn
open Real MeasureTheory Set UV.SectorPlane
open scoped ENNReal RealInnerProductSpace

private def spatialGaussian : Measure Spatial :=
  volume.withDensity (fun y => ENNReal.ofReal (twoBandDisplacementDensity 1 y))

private theorem gaussian_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Spatial → E) : (∫ y,f y ∂spatialGaussian) = ∫ y,twoBandDisplacementDensity 1 y • f y := by
  rw [spatialGaussian,integral_withDensity_eq_integral_toReal_smul
    (by unfold twoBandDisplacementDensity; fun_prop) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae; apply ae_of_all; intro y
  dsimp only
  rw [ENNReal.toReal_ofReal (show 0≤twoBandDisplacementDensity 1 y by unfold twoBandDisplacementDensity; positivity)]

private instance : IsProbabilityMeasure spatialGaussian := by
  constructor
  have intDensity := twoBand_displacement_density_moment 1 (show 0<(1:ℝ) by norm_num) 0
  have pos (y : Spatial) : 0≤twoBandDisplacementDensity 1 y := by unfold twoBandDisplacementDensity; positivity
  have hi : Integrable (twoBandDisplacementDensity 1) := by
    simpa only [pow_zero,Complex.ofReal_one,one_mul,Complex.norm_real,Real.norm_of_nonneg (pos _)] using intDensity
  rw [spatialGaussian,withDensity_apply _ MeasurableSet.univ,setLIntegral_univ,
    ←ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ pos),twoBand_displacement_density_mass (by norm_num),ENNReal.ofReal_one]

def readoutLaw := (oqedHeatMeasure 1 0).prod spatialGaussian
instance readoutProbability : IsProbabilityMeasure readoutLaw := by
  letI := oqedHeatMeasure_probability (show 0≤(1:ℝ) by norm_num) le_rfl
  unfold readoutLaw; infer_instance

def readoutOffset (r : ℝ) (q : ℝ×Spatial) := (r*sqrt q.1) • q.2

/-- The characteristic function of the positive spatial averaging law is
exactly the prescribed multiplier, including at zero depth and zero momentum. -/
theorem harmonic_readout_character {r : ℝ} (hr : 0≤r) (p : Spatial) :
    (∫ q,twoBandDisplacementWave p (readoutOffset r q) ∂readoutLaw) =
      (exp (-r*‖p‖) : ℂ) := by
  have ig : Integrable (fun q => twoBandDisplacementWave p (readoutOffset r q)) readoutLaw :=
    (integrable_const (1:ℝ)).mono' (by unfold twoBandDisplacementWave readoutOffset; fun_prop)
      (ae_of_all _ fun q => (twoBand_displacement_wave_norm p _).le)
  rw [readoutLaw,integral_prod _ ig]
  have inner (t : ℝ) : (∫ y,twoBandDisplacementWave p (readoutOffset r (t,y)) ∂spatialGaussian) =
      (exp (-((r*sqrt t)^2*‖p‖^2)) : ℂ) := by
    rw [gaussian_integral]
    have ch := twoBand_displacement_fourier 1 (show 0<(1:ℝ) by norm_num) ((r*sqrt t) • p)
    simp only [twoBandSpatialHop,one_pow,one_mul,Complex.ofReal_one,norm_smul,
      Real.norm_of_nonneg (mul_nonneg hr (sqrt_nonneg t)),mul_pow] at ch
    rw [mul_pow r,←ch]; apply integral_congr_ae; apply ae_of_all; intro y
    simp [readoutOffset,twoBandDisplacementWave,real_inner_smul_left,real_inner_smul_right,Complex.real_smul,mul_comm]
  simp_rw [inner]
  rw [integral_complex_ofReal]
  apply congrArg Complex.ofReal
  have ht : ∀ᵐ t ∂oqedHeatMeasure 1 0, 0<t := by
    simpa [ae_iff,not_lt] using oqedHeatMeasure_nonnegative_support (a:=1) (by norm_num) 0
  have lap := oqedHeatMeasure_laplace (show 0≤(1:ℝ) by norm_num) (sq_nonneg (r*‖p‖)) 0
  simp only [kernel,depthProfile,zero_pow (by decide : (2:ℕ)≠0),add_zero,
    sqrt_sq (mul_nonneg hr (norm_nonneg p)),sub_zero,neg_mul,one_mul] at lap
  rw [neg_mul]
  apply Eq.trans _ lap
  apply integral_congr_ae
  filter_upwards [ht] with t pos
  rw [mul_pow,sq_sqrt pos.le]; congr 1; ring

abbrev ProbeTorus := UnitAddTorus (Fin 3)
attribute [local instance] Real.fact_zero_lt_one

/-- The three normalized circle coordinates of a point on the cube of side L. -/
def probePoint (L : ℝ) (x : Spatial) : ProbeTorus := fun i => ((x i/L : ℝ) : UnitAddCircle)

private theorem probePoint_continuous (L : ℝ) : Continuous (probePoint L) :=
  continuous_pi fun i => (AddCircle.continuous_mk' (1:ℝ)).comp ((show Continuous (fun x : Spatial => x i) by fun_prop).div_const L)

/-- The slab time is retained in the continuous background. Smooth transverse
backgrounds are included by forgetting their higher derivatives. -/
def harmonicProbe {T : ℝ} (L : ℝ) (B : C(Icc (0:ℝ) T × ProbeTorus,Spatial))
    (t : Icc (0:ℝ) T) (r : ℝ) (x : Spatial) : Spatial :=
  ∫ q,B (t,probePoint L (x+readoutOffset r q)) ∂readoutLaw

theorem harmonic_probe_bound {T : ℝ} (L : ℝ) (B : C(Icc (0:ℝ) T × ProbeTorus,Spatial))
    (t : Icc (0:ℝ) T) (r : ℝ) (x : Spatial) : ‖harmonicProbe L B t r x‖ ≤ ‖B‖ := by
  simpa using norm_integral_le_of_norm_le_const (μ:=readoutLaw) (ae_of_all _ fun q =>
    B.norm_coe_le_norm (t,probePoint L (x+readoutOffset r q)))

theorem harmonic_probe_continuous {T : ℝ} (L : ℝ) (B : C(Icc (0:ℝ) T × ProbeTorus,Spatial)) :
    Continuous (fun a : Icc (0:ℝ) T × ℝ × Spatial => harmonicProbe L B a.1 a.2.1 a.2.2) := by
  have point := probePoint_continuous L
  apply continuous_of_dominated (bound:=fun _ => ‖B‖)
  · intro a; apply Continuous.aestronglyMeasurable
    unfold readoutOffset; fun_prop
  · intro a; exact ae_of_all _ fun q => B.norm_coe_le_norm _
  · exact integrable_const _
  · apply ae_of_all; intro q
    unfold readoutOffset; fun_prop

/-- Signed spatial line integral at the time and depth of that hop. -/
def probeChord {T : ℝ} (L : ℝ) (B : C(Icc (0:ℝ) T × ProbeTorus,Spatial))
    (t : Icc (0:ℝ) T) (r : ℝ) (x z : Spatial) : ℝ :=
  ∫ s in (0:ℝ)..1, ⟪harmonicProbe L B t r (x+s • z),z⟫

theorem probe_chord_bound {T : ℝ} (L : ℝ) (B : C(Icc (0:ℝ) T × ProbeTorus,Spatial))
    (t : Icc (0:ℝ) T) (r : ℝ) (x z : Spatial) : |probeChord L B t r x z| ≤ ‖B‖*‖z‖ := by
  simpa only [probeChord,Real.norm_eq_abs,sub_zero,abs_one,mul_one] using
    intervalIntegral.norm_integral_le_of_norm_le_const (a:=(0:ℝ)) (b:=1) (C:=‖B‖*‖z‖)
      (f:=fun s : ℝ => ⟪harmonicProbe L B t r (x+s • z),z⟫) (fun s _ =>
      (norm_inner_le_norm (harmonicProbe L B t r (x+s • z)) z).trans
        (mul_le_mul_of_nonneg_right (harmonic_probe_bound L B t r _) (norm_nonneg z)))

theorem probe_chord_continuous {T : ℝ} (L : ℝ) (B : C(Icc (0:ℝ) T × ProbeTorus,Spatial)) :
    Continuous (fun a : (Icc (0:ℝ) T × ℝ) × Spatial × Spatial =>
      probeChord L B a.1.1 a.1.2 a.2.1 a.2.2) := by
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  let Q := (Icc (0:ℝ) T × ℝ) × Spatial × Spatial
  have h : Continuous (fun p : Q×ℝ => (p.1.1.1,p.1.1.2,p.1.2.1+p.2 • p.1.2.2)) := by dsimp [Q]; fun_prop
  exact ((harmonic_probe_continuous L B).comp h).inner (by dsimp [Q]; fun_prop : Continuous (fun p : Q×ℝ => p.1.2.2))

end UV.ClosedReturn
