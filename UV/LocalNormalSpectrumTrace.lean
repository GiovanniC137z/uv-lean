import UV.LocalNormalSpectrumSums

/-! Recover the trace from the diagonal variance by real Parseval and integration. No spectral decomposition is assumed. -/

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

variable (H : Packet h) (m : 0 < M) (v : massive M h 0 0 = 1) (D : Region)

include v

theorem state_unit (x : S) : ‖state H m x‖ = 1 := (frame H m v).unit x

theorem frame_sum {I : Type} (b : HilbertBasis I ℝ Space) (x : S) :
    HasSum (fun i => ⟪state H m x,b i⟫_ℝ^2) 1 := by
  have r := sum_sq b (state H m x)
  rwa [state_unit H m v,one_pow] at r

theorem analysis_trace {I : Type} (b : HilbertBasis I ℝ Space) :
    HasSum (fun i => ‖analysis H m D (b i)‖^2) D.V := by
  letI := countable_state b
  let g (i : I) (x : S) := ⟪state H m x,b i⟫_ℝ^2
  have s (x : S) : HasSum (fun i => g i x) 1 := frame_sum H m v b x
  have r : Integrable (fun x => ∑' i, g i x) D.μ := by
    simp_rw [fun x => (s x).tsum_eq]
    exact integrable_const _
  have a := hasSum_integral_of_dominated_convergence (μ:=D.μ) (F:=g) (f:=fun _ => (1:ℝ)) g
    (fun i => (samples_mem H m D (b i)).1.pow 2)
    (fun i => .of_forall fun x => (Real.norm_of_nonneg (sq_nonneg _)).le)
    (.of_forall fun x => (s x).summable) r (.of_forall s)
  rw [integral_const,smul_eq_mul,mul_one,D.mass] at a
  exact a.congr_fun fun i => analysis_norm H m D (b i)

theorem adjoint_trace {I : Type} (b : HilbertBasis I ℝ (Samples D)) :
    HasSum (fun i => ‖(analysis H m D).adjoint (b i)‖^2) D.V := by
  obtain ⟨_,e,_⟩ := exists_hilbertBasis ℝ Space
  exact adjoint_sum _ e b (analysis_trace H m v D e)

end UV.LocalNormal.Spectrum
