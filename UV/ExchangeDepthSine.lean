import UV.ExchangeDepthCharts

/-! A smooth, real transverse sine mode with exactly unit polarization. Its compact temporal envelope is one on the entire vacuum slab. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.BandExchange
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.ClosedReturn UV.RevisionSpectrum UV.NeutralTipMaxwell UV.NeutralTipPair UV.SectorPlane UV.NeutralTipCharge
open scoped ENNReal

variable {T d κ m : ℝ}

open scoped RealInnerProductSpace
attribute [local instance] Real.fact_zero_lt_one
variable (M : Model)

def plateau : ContDiffBump (0:ℝ) where
  rIn := M.T
  rOut := M.T+1
  rIn_pos := M.ht
  rIn_lt_rOut := lt_add_one _

def unitMode := axisMode (pitch M)
def momentum := orderedTorusMomentum (fun _=>pitch M) (unitMode M).winding

def smoothWave (p : ℝ × Spatial) : Spatial :=
  ((plateau M) p.1 * sin ⟪momentum M,p.2⟫) • ((unitMode M).polarization : Spatial)

theorem smooth_data :
    ContDiff ℝ ∞ (smoothWave M) ∧ 0<‖momentum M‖ ∧
    ‖((unitMode M).polarization : Spatial)‖=1 ∧
    (∀ q,⟪momentum M,smoothWave M q⟫=0) ∧
    (∀ t, M.T+1≤|t| → ∀ x,smoothWave M (t,x)=0) := by
  refine ⟨?_,(pitch_pos M).trans_le (ordered_torus_gap (pitch_pos M)
    (fun _ => le_rfl) (unitMode M).nonzero),?_,?_,?_⟩
  · have h : ContDiff ℝ ∞ (plateau M) := (plateau M).contDiff
    unfold smoothWave
    exact ((h.comp contDiff_fst).mul ((contDiff_const.inner ℝ contDiff_snd).sin)).smul contDiff_const
  · simp [unitMode,axisMode]
  · intro q
    simp [smoothWave,real_inner_smul_right,momentum,(unitMode M).transverse]
  · intro t h x
    have u : (plateau M) t=0 := (plateau M).zero_of_le_dist (by rw [Real.dist_eq,sub_zero];exact h)
    simp [smoothWave,u]

theorem smooth_slab (t : Icc (0:ℝ) M.T) (x : Spatial) :
    testWave M (t,probePoint M.L x) = smoothWave M (t,x) := by
  have h : (plateau M) t=1 := by
    apply (plateau M).one_of_mem_closedBall
    rw [Metric.mem_closedBall,Real.dist_eq,sub_zero,abs_of_nonneg t.property.1]
    exact t.property.2
  change ((-Complex.I)*UnitAddTorus.mFourier (unitMode M).winding (probePoint M.L x)).re •
    ((unitMode M).polarization:Spatial)=_
  rw [probe_point_character]
  simp [smoothWave,h,twoBandDisplacementWave,momentum,pitch,real_inner_comm x,
    Complex.mul_re,Complex.exp_im]

end UV.BandExchange
