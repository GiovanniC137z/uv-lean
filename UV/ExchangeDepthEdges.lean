import UV.ExchangeDepthMoments
import UV.NeutralTipContinuousPath

/-! Dyadic observations have the same adjacent law at every scale on the actual continuous history space. -/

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

theorem edge_law {T : ℝ} (hT : 0<T) (n i : ℕ) (hi : i<2^n) :
    (neutralContinuousRadialLaw hT).map (edgeRead n i)=neutralGroundPairLaw (T/2^n) := by
  let read := fun r : RadialHistory T => fun j : Fin (2^n+1) => r.val (gridTime T n j.val)
  let read2 := fun p : NeutralGrid => fun j : Fin (2^n+1) => p j
  let pull := fun p : Fin (2^n+1) → ℝ => (p ⟨i+1,by omega⟩, p ⟨i,by omega⟩)
  have m : Measurable read := measurable_pi_lambda _ fun j => meas_read _
  have m2 : Measurable read2 := measurable_pi_lambda _ fun j => measurable_pi_apply _
  have mp : Measurable pull := (measurable_pi_apply _).prodMk (measurable_pi_apply _)
  have e : (neutralContinuousRadialLaw hT).map read=(neutralDyadicGrid T n).map read2 :=
    neutral_continuous_radial_grid hT n
  change (neutralContinuousRadialLaw hT).map (pull ∘ read)=_
  rw [←Measure.map_map mp m,e,Measure.map_map mp m2]
  exact neutral_grid_edge (div_pos hT (by positivity)) hi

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
  obtain ⟨C,hC,bound⟩ := moment_bound T m
  refine ⟨C*T^m,by positivity,?_⟩
  intro n i hi
  let t := T/2^n
  have ht : 0<t := div_pos hT (by positivity)
  have h := moment_integrable ht (2*m)
  have mm := (meas_edge (T:=T) n i).aemeasurable (μ:=neutralContinuousRadialLaw hT)
  let f := fun z : ℝ×ℝ => |z.1-z.2|^(2*m)
  have mf : Measurable f := by unfold f; fun_prop
  change Integrable f (neutralGroundPairLaw (T/2^n)) at h
  rw [←edge_law hT n i hi] at h
  have j := (integrable_map_measure mf.aestronglyMeasurable mm).mp h
  have e : (fun r : RadialHistory T => scaled n i r^(2*m))=
      fun r => f (edgeRead n i r)/(mesh^n)^(2*m) := by
    ext r
    rw [scaled,div_pow]
    rfl
  rw [e]
  refine ⟨j.div_const _,?_⟩
  rw [integral_div,integral_map mm mf.aestronglyMeasurable |>.symm,edge_law hT n i hi]
  apply (div_le_div_of_nonneg_right (bound t ht (div_le_self hT.le (one_le_pow₀ (by norm_num))))
    (pow_nonneg (pow_nonneg mesh_pos.le n) (2*m))).trans
  dsimp [t,mesh]
  have eq : ((8/9:ℝ)^m)^n = (((2*(3/4:ℝ)^2)^n)^m)⁻¹ := by
    rw [←inv_pow,←inv_pow,←pow_mul,Nat.mul_comm n m,pow_mul]
    norm_num
  rw [eq,←div_eq_mul_inv,div_pow,←mul_div_assoc,div_div,mul_pow, mul_pow]
  rw [←pow_mul,←pow_mul,←pow_mul]
  ring_nf

end UV.BandExchange
