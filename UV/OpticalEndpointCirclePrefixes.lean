import UV.OpticalEndpointCircleDyadicNull

/-! Repeated halving on a single probability space. At all retained times the coordinates and the one-particle generator are unchanged. -/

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

def shorter : ℕ→Model cal
  | 0=>M
  | n+1=>(shorter n).half

def prefixAt (q : M.History) : (n : ℕ)→(M.shorter n).History
  | 0=>q
  | n+1=>(M.shorter n).segment false (prefixAt q n)

theorem shorten_time (n : ℕ) : (M.shorter n).T=M.T*(1/2:ℝ)^n := by
  induction n with
  | zero => simp [shorter]
  | succ n ih =>
    change (M.shorter n).T/2=_
    rw [ih,pow_succ]
    ring

theorem to_origin : Tendsto (fun n=>(M.shorter n).T) atTop (𝓝 0) := by
  simp_rw [shorten_time]
  simpa only [mul_zero] using
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ)≤1/2) (by norm_num)).const_mul M.T

theorem shorter_le (n : ℕ) : (M.shorter n).T≤M.T := by
  rw [M.shorten_time]
  exact mul_le_of_le_one_right M.ht.le (pow_le_one₀ (by norm_num) (by norm_num))

theorem same_mass (n : ℕ) : (M.shorter n).m=M.m := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

theorem prefix_m (n : ℕ) : Measurable (fun q=>M.prefixAt q n) := by
  induction n with
  | zero => exact measurable_id
  | succ n ih => exact ((M.shorter n).segment_m false).comp ih

theorem prefix_law (n : ℕ) : M.geometry.map (fun q=>M.prefixAt q n)=(M.shorter n).geometry := by
  induction n with
  | zero => exact Measure.map_id
  | succ n ih =>
    exact (Measure.map_map ((M.shorter n).segment_m false) (M.prefix_m n)).symm.trans
      ((congrArg (Measure.map ((M.shorter n).segment false)) ih).trans (M.shorter n).first_law)

theorem prefix_inside (q : M.History) (hq : M.inside q.1) (n : ℕ) :
    (M.shorter n).inside (M.prefixAt q n).1 := by
  induction n with
  | zero => exact hq
  | succ n ih => exact (M.shorter n).cut_inside _ ih false

theorem prefix_values (q : M.History) (n : ℕ) {t : ℝ} (ht : t∈Icc 0 (M.shorter n).T) :
    (M.shorter n).endAt t (M.prefixAt q n)=M.endAt t q := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (M.shorter n).half.endAt t ((M.shorter n).segment false (M.prefixAt q n))=_
    rw [endAt,location,segment_r _ _ _ ht,segment_angle _ _ _ ht,if_neg Bool.false_ne_true]
    exact ih ((M.shorter n).toward false ht)

theorem prefix_source (q : M.History) (l : ℤ) (k : Site) (n : ℕ) :
    EqOn ((M.shorter n).driveAt l k (M.prefixAt q n)) (M.driveAt l k q) (Icc 0 (M.shorter n).T) := by
  induction n with
  | zero => exact fun _ _=>rfl
  | succ n ih =>
    intro t ht
    exact ((M.shorter n).cut_drive l k false (M.prefixAt q n) ht).trans
      (ih ((M.shorter n).toward false ht))

theorem prefix_slot (q : M.History) (l : ℤ) (k : Site) (n : ℕ) :
    (M.shorter n).kept l k (M.prefixAt q n)=Flow.diagonal M.m (M.driveAt l k q) (M.shorter n).T := by
  rw [kept,M.same_mass,Flow.diagonal,Flow.diagonal,Flow.y,Flow.y,
    Flow.local_series M.m (M.prefix_source q l k n) (M.shorter n).ht.le]

theorem prefix_null (l : ℤ) (N : ℕ) {v : State} (h : (M.pairing l N v v).re=0) (n : ℕ) (w : State) :
    (M.shorter (n+1)).pairing l N v w=0 := by
  induction n generalizing w with
  | zero => exact M.halve_null l N h w
  | succ n ih =>
    exact (M.shorter (n+1)).halve_null l N (by rw [ih v];rfl) w

end Model

end UV.OpticalMoment
