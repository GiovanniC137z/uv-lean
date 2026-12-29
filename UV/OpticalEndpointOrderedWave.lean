import UV.OpticalEndpointOrderedPhase
import UV.ZeroKuboVacBeam

/-! Reciprocal-lattice periodicity and orientation of every lifted displacement. A transverse unit-axis projection is independent of the lift. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.SectorPlane UV.NeutralTipPair UV.MovingChargedDepth

open Product
namespace Model
variable {cal : Bool} (M : Model cal)
open CircleClock RadialCut ProbabilityTheory
attribute [local instance] RadialCut.lawProb radial_stationary


open UV.SlabPhoton.Vacuum Submodule
def cord (x y:Spatial) (k:LiftIndex) := y-x+M.cover k
theorem cord_rev (x y:Spatial) (k:LiftIndex) : M.cord y x (-k)= -M.cord x y k := by
  unfold cord
  rw [M.cover_neg]
  abel

def placeWave (k:Site) (x:Spatial) := Complex.exp ((inner ℝ (M.momentum k) x:ℂ)*Complex.I)
theorem placeWave_unit (k:Site) (x:Spatial) : ‖M.placeWave k x‖=1 :=
  Complex.norm_exp_ofReal_mul_I _
theorem placeWave_c (k:Site) : Continuous (M.placeWave k) := by
  unfold placeWave
  fun_prop

theorem dual_cover (k:Site) (n:LiftIndex) :
    inner ℝ (M.momentum k) (M.cover n)=((k 0*n.1+k 1*n.2.1+k 2*n.2.2:ℤ):ℝ)*(2*π) := by
  have h (i:Fin 3) (j:ℤ) :
      inner ℝ (M.δ i*(k i:ℝ)) (M.period i*(j:ℝ))=((k i*j:ℤ):ℝ)*(2*π) := by
    simp only [RCLike.inner_apply,conj_trivial,period,Int.cast_mul]
    have b: M.δ i≠0:=(M.spacings i).ne'
    field_simp
  rw [PiLp.inner_apply,Fin.sum_univ_three,Int.cast_add,Int.cast_add,add_mul,add_mul,←h,←h,←h]
  rfl

theorem place_period (k:Site) (x:Spatial) (n:LiftIndex) :
    M.placeWave k (x+M.cover n)=M.placeWave k x := by
  rw [placeWave,placeWave,inner_add_right,M.dual_cover]
  simp only [Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_ofNat,Complex.ofReal_intCast]
  rw [add_mul,Complex.exp_add,mul_assoc,Complex.exp_int_mul_two_pi_mul_I,mul_one]

def flatMean (k:Site) (x u:Spatial) := ∫ s in (0:ℝ)..1,M.placeWave k (x+s • u)
theorem flatMean_le (k:Site) (x u:Spatial) : ‖M.flatMean k x u‖≤1 := by
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C:=1) (fun _ _=>(M.placeWave_unit ..).le)).trans ?_
  norm_num

theorem flat_reverse (k:Site) (x y:Spatial) (n:LiftIndex) :
    M.flatMean k y (M.cord y x (-n))=M.flatMean k x (M.cord x y n) := by
  have h (s:ℝ) : M.placeWave k (y+s • M.cord y x (-n))=
      M.placeWave k (x+(1-s) • M.cord x y n) := by
    rw [←M.place_period k (y+_) n,M.cord_rev,sub_smul,one_smul,smul_neg]
    congr 1
    unfold cord
    abel
  simp_rw [flatMean,h]
  rw [intervalIntegral.integral_comp_sub_left (fun s=>M.placeWave k (x+s • M.cord x y n))]
  norm_num

theorem flatMean_c (k:Site) : Continuous (fun a:Spatial × Spatial=>M.flatMean k a.1 a.2) := by
  unfold flatMean
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  exact (M.placeWave_c k).comp (continuous_fst.fst.add (continuous_snd.smul continuous_fst.snd))

def projected (k:Site) (i:Fin 3) := (ℝ ∙ M.momentum k)ᗮ.starProjection (axis i).val
theorem projected_small (k:Site) (i:Fin 3) : ‖M.projected k i‖≤1 :=
  ((ℝ ∙ M.momentum k)ᗮ.starProjection.le_opNorm (axis i).val).trans (by
    rw [(axis i).property,mul_one]
    exact (ℝ ∙ M.momentum k)ᗮ.starProjection_norm_le)
theorem projected_perp (k:Site) (i:Fin 3) : inner ℝ (M.momentum k) (M.projected k i)=0 :=
  Submodule.mem_orthogonal_singleton_iff_inner_right.mp (Submodule.starProjection_apply_mem _ _)

end Model

end UV.OpticalMoment
