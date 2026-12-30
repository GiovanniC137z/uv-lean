import UV.LocalNormalSpectrumFeatures

/-! The finite covariance matrices required by the local normal models are positive semidefinite for every real smooth compact packet at any positive mass. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal SchwartzMap Classical
namespace UV.LocalNormal.Spectrum

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.Conversion UV.Conversion.Cluster
open UV.MovingGauss UV.RootMagneticPhysicalFourier
local notation "S" => Spatial
local notation "R" => (Measure.restrict (volume : Measure ℝ) (Ioi 0))
variable {M t s : ℝ} {h : S → ℝ}

theorem point_pair (H : Packet h) (m : 0 < M) (t u : ℝ) (x y : S) :
    ⟪point H m t x, point H m u y⟫ = (massive M h (t-u) (x-y):ℂ) := by
  have a := feature_mem H m t x
  have b := feature_mem H m u y
  have e : (fun z => ⟪point H m t x z, point H m u y z⟫) =ᵐ[joint]
      (fun z => ⟪feature h M t x z, feature h M u y z⟫) := by
    filter_upwards [a.coeFn_toLp,b.coeFn_toLp] with z hz hw
    rw [point,point,hz,hw]
  have hi := (L2.integrable_inner (𝕜:=ℂ) (point H m t x) (point H m u y)).congr e
  rw [L2.inner_def,integral_congr_ae e,integral_prod _ hi,mass_shell H m]
  exact integral_congr_ae (.of_forall (slice m h t u x y))

theorem point_real (H : Packet h) (m : 0 < M) (t u : ℝ) (x y : S) :
    inner ℝ (point H m t x) (point H m u y) = massive M h (t-u) (x-y) := by
  have r := norm_sub_sq_real (point H m t x) (point H m u y)
  have c := norm_sub_sq (𝕜:=ℂ) (point H m t x) (point H m u y)
  rw [point_pair] at c
  change _ = _ - 2 * (Complex.ofReal (massive M h (t-u) (x-y))).re + _ at c
  rw [Complex.ofReal_re] at c
  linarith only [r,c]

theorem positive (H : Packet h) (m : 0 < M) (J : Type) [Fintype J] (t : J → ℝ) (x : J → S) :
    (Matrix.of (fun i j => massive M h (t i-t j) (x i-x j))).PosSemidef := by
  have a := Matrix.posSemidef_gram ℝ (fun i => point H m (t i) (x i))
  convert a using 1
  ext i j
  exact (point_real H m (t i) (t j) (x i) (x j)).symm

def normal (H : Packet h) (m : 0 < M) (v : massive M h 0 0 = 1) : Cluster.Field :=
  ⟨M,m,h,H.regular.continuous,H.compact,v,positive H m⟩

end UV.LocalNormal.Spectrum
