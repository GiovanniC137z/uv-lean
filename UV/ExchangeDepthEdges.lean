import UV.SwitchedFinishIncrement
import UV.NeutralTipContinuousPath

/-! Apply the stationary increment theorem to every edge of the continuous dyadic grid. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.BandExchange
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.NeutralTipCharge
private local instance : MeasurableSpace C(ℝ,ℝ) := borel _
private local instance : BorelSpace C(ℝ,ℝ) := ⟨rfl⟩

def gridTime (T : ℝ) (n i : ℕ) := T-T*(i:ℝ)/(2:ℝ)^n

def edgeRead {T : ℝ} (n i : ℕ) (r : RadialHistory T) :=
  (r.val (gridTime T n (i+1)),r.val (gridTime T n i))

theorem meas_read {T : ℝ} (s : ℝ) : Measurable (fun r : RadialHistory T => r.val s) :=
  ((continuous_eval_const s).comp continuous_subtype_val).measurable

theorem meas_edge {T : ℝ} (n i : ℕ) : Measurable (edgeRead (T:=T) n i) :=
  (meas_read _).prodMk (meas_read _)

theorem gridTime_mem {T : ℝ} (hT : 0<T) (n i : ℕ) (hi : i≤2^n) : gridTime T n i ∈ Icc 0 T := by
  have a : (i:ℝ)≤2^n := by exact_mod_cast hi
  unfold gridTime
  exact ⟨sub_nonneg.mpr ((div_le_iff₀ (by positivity)).mpr (mul_le_mul_of_nonneg_left a hT.le)),
    sub_le_self _ (by positivity)⟩

theorem grid_gap {T : ℝ} (hT : 0<T) (n i : ℕ) :
    |gridTime T n (i+1)-gridTime T n i|=T/2^n := by
  rw [abs_sub_comm,show gridTime T n i-gridTime T n (i+1)=T/2^n by
    unfold gridTime; push_cast; ring]
  exact abs_of_pos (by positivity)

theorem scale_identity {T : ℝ} (hT : 0<T) (n i : ℕ) (r : RadialHistory T) (m : ℕ) :
    (|(edgeRead n i r).1-(edgeRead n i r).2| / (3/4:ℝ)^n)^(2*m) =
      radialRatio (gridTime T n i) (gridTime T n (i+1)) r ^ m * (T^m*((8/9:ℝ)^m)^n) := by
  have e : ((8/9:ℝ)^m)^n = (((2*(3/4:ℝ)^2)^n)^m)⁻¹ := by
    rw [←inv_pow,←inv_pow,←pow_mul,Nat.mul_comm m n,pow_mul]
    norm_num
  rw [e,radialRatio,grid_gap hT,pow_mul,div_pow,sq_abs]
  unfold edgeRead
  simp only [mul_pow,div_pow,←pow_mul]
  field_simp
  ring

def mesh : ℝ := 3/4
theorem mesh_pos : 0<mesh := by norm_num [mesh]

def scaled {T : ℝ} (n i : ℕ) (r : RadialHistory T) :=
  |(edgeRead n i r).1-(edgeRead n i r).2| / mesh^n

theorem meas_scaled {T : ℝ} (n i : ℕ) : Measurable (scaled (T:=T) n i) :=
  (((meas_edge n i).fst.sub (meas_edge n i).snd).abs).div_const _

theorem scaled_nonneg {T : ℝ} (n i : ℕ) (r : RadialHistory T) : 0≤scaled n i r :=
  div_nonneg (abs_nonneg _) (pow_nonneg mesh_pos.le _)

theorem edge_moment {T : ℝ} (hT : 0<T) (m : ℕ) :
    ∃ C : ℝ, 0≤C ∧ ∀ n i : ℕ, i<2^n →
      Integrable (fun r => scaled n i r^(2*m)) (neutralContinuousRadialLaw hT) ∧
      (∫ r,scaled n i r^(2*m) ∂neutralContinuousRadialLaw hT) ≤ C*((8/9:ℝ)^m)^n := by
  obtain ⟨C,hC,bound⟩ := neutral_increment_moments hT m
  refine ⟨C*T^m,by positivity,?_⟩
  intro n i hi
  obtain ⟨j,h⟩ := bound _ (gridTime_mem hT n i hi.le) _ (gridTime_mem hT n (i+1) hi)
  have e : ∀ r : RadialHistory T,scaled n i r^(2*m)=
      radialRatio (gridTime T n i) (gridTime T n (i+1)) r ^ m * (T^m*((8/9:ℝ)^m)^n) := fun r => scale_identity hT n i r m
  simp_rw [e]
  refine ⟨j.mul_const _,?_⟩
  rw [integral_mul_const,mul_assoc]
  exact mul_le_mul_of_nonneg_right h (by positivity)

end UV.BandExchange
