import UV.LocalNormalSpectrumGram

/-! Reflection positivity of the smeared free normal two-point function on one time half-line. No assertion about reflection positivity of an interacting charged or magnetic law follows from this calculation. -/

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

def damped (M : ℝ) (h : S → ℝ) (t : ℝ) (x k : S) :=
  (exp (-dispersion M k*|t|):ℂ) • mode M h x k

theorem damped_mem (H : Packet h) (m : 0 < M) (t : ℝ) (x : S) :
    MemLp (damped M h t x) 2 mom := by
  have a : Measurable (damped M h t x) :=
    Measurable.smul (by unfold dispersion; fun_prop) (mode_meas H M x)
  refine (mode_mem H m x).mono a.aestronglyMeasurable (.of_forall fun k => ?_)
  rw [damped,norm_smul,Complex.norm_real,Real.norm_of_nonneg (exp_pos _).le]
  exact mul_le_of_le_one_left (norm_nonneg _) (time_cost m k t)

def evolved (H : Packet h) (m : 0 < M) (t : ℝ) (x : S) : Space := (damped_mem H m t x).toLp _

theorem reflected_pair (H : Packet h) (m : 0 < M) (ht : 0 ≤ t) (hu : 0 ≤ s) (x y : S) :
    ⟪evolved H m t x, evolved H m s y⟫ = (massive M h (t+s) (x-y):ℂ) := by
  rw [L2.inner_def,mass_shell H m]
  apply integral_congr_ae
  filter_upwards [(damped_mem H m t x).coeFn_toLp, (damped_mem H m s y).coeFn_toLp] with k hx hy
  rw [evolved,evolved,hx,hy,damped,damped,inner_smul_left,inner_smul_right,Complex.conj_ofReal,
    mode_product,propagator,abs_of_nonneg ht,abs_of_nonneg hu,abs_of_nonneg (add_nonneg ht hu),
    mul_add,exp_add]
  push_cast
  ring

open scoped ComplexOrder in
theorem reflected_psd (H : Packet h) (m : 0 < M) {J : Type} [Fintype J] (t : J → ℝ) (x : J → S)
    (ht : ∀ i, 0 ≤ t i) :
    (Matrix.of (fun i j => (massive M h (t i+t j) (x i-x j):ℂ))).PosSemidef := by
  have a := Matrix.posSemidef_gram ℂ (fun i => evolved H m (t i) (x i))
  convert a using 1
  ext i j : 1
  exact (reflected_pair H m (ht i) (ht j) (x i) (x j)).symm

end UV.LocalNormal.Spectrum
