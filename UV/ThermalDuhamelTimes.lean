import UV.ThermalDuhamelRemainder
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! The physical ordered insertion times are cumulative heat gaps.
The linear change of coordinates has unit Jacobian. -/
noncomputable section
namespace UV.ThermalPair.Duhamel
open Set MeasureTheory
open scoped ENNReal

private def timeMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => if (j ≤ i) then 1 else 0

def times (n : ℕ) : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) := (timeMatrix n).toLin'

theorem times_apply {n : ℕ} (t : Fin n → ℝ) (i : Fin n) : times n t i=∑ j ∈ Finset.Iic i, t j := by
  simp only [times,Matrix.toLin'_apply,Matrix.mulVec,dotProduct,timeMatrix,ite_mul,one_mul,zero_mul,
    ←Finset.sum_filter]
  congr 1
  ext j; simp

theorem times_measurePreserving (n : ℕ) : MeasurePreserving (times n) volume volume := by
  have det : LinearMap.det (times n)=1 := by
    rw [times,LinearMap.det_toLin',Matrix.det_of_lowerTriangular]
    · simp [timeMatrix]
    · intro i j (h : i<j)
      simp [timeMatrix,not_le.mpr h]
  refine ⟨(times n).continuous_on_pi.measurable,?_⟩
  rw [Real.map_linearMap_volume_pi_eq_smul_volume_pi (by rw [det]; norm_num), det]
  simp

def timeChamber (n : ℕ) (β : ℝ) : Set (Fin n → ℝ) :=
  {s | StrictMono s ∧ ∀ i, 0<s i ∧ s i<β}

theorem timeChamber_measurable (n : ℕ) (β : ℝ) : MeasurableSet (timeChamber n β) := by
  change MeasurableSet ({s : Fin n → ℝ | StrictMono s} ∩ {s : Fin n → ℝ | ∀ i, 0<s i ∧ s i<β})
  apply MeasurableSet.inter
  · change MeasurableSet {s : Fin n → ℝ | ∀ i j, i<j → s i<s j}
    simp only [setOf_forall]
    apply MeasurableSet.iInter; intro i; apply MeasurableSet.iInter; intro j
    apply MeasurableSet.iInter; intro _
    exact measurableSet_lt (measurable_pi_apply i) (measurable_pi_apply j)
  · simp only [setOf_forall]
    apply MeasurableSet.iInter; intro i
    exact (measurableSet_lt measurable_const (measurable_pi_apply i)).inter
      (measurableSet_lt (measurable_pi_apply i) measurable_const)

private theorem adjacent {n : ℕ} (t : Fin (n+1) → ℝ) (i : Fin n) :
    times _ t i.succ=times _ t i.castSucc+t i.succ := by
  rw [times_apply,times_apply]
  have eq : Finset.Iic i.succ=insert i.succ (Finset.Iic i.castSucc) := by
    ext j
    simp only [Finset.mem_Iic,Finset.mem_insert,Fin.le_def,Fin.ext_iff]
    change j.val ≤ i.val+1 ↔ j.val = i.val+1 ∨ j.val ≤ i.val
    omega
  rw [eq,Finset.sum_insert (by simp)]
  ring

theorem times_preimage {β : ℝ} (hβ : 0<β) (n : ℕ) :
    (times n) ⁻¹' timeChamber n β=simplex n β := by
  ext t
  cases n with
  | zero => simp [timeChamber,simplex,StrictMono,hβ]
  | succ n =>
    have zero : times _ t 0=t 0 := by
      rw [times_apply,show Finset.Iic (0 : Fin (n+1))={0} from Finset.Iic_bot, Finset.sum_singleton]
    have last : times _ t (Fin.last n)=∑ j, t j := by
      rw [times_apply]
      have eq : Finset.Iic (Fin.last n) = Finset.univ := by ext i; simp [Fin.le_last]
      rw [eq]
    constructor
    · rintro ⟨hm,h⟩
      constructor
      · intro j
        refine Fin.cases (motive := fun i => 0<t i) (by simpa only [zero] using (h 0).1) (fun i => ?_) j
        have hgt := hm (Fin.castSucc_lt_succ i)
        rw [adjacent] at hgt
        linarith
      · exact last ▸ (h _).2
    · rintro ⟨pos,sum⟩
      have hm : StrictMono (times _ t) := Fin.strictMono_iff_lt_succ.mpr
        (fun i => by rw [adjacent]; linarith [pos i.succ])
      refine ⟨hm,fun i => ⟨?_,?_⟩⟩
      · exact ((show 0<times _ t 0 by rw [zero]; exact pos 0)).trans_le (hm.monotone (Fin.zero_le i))
      · exact (hm.monotone (Fin.le_last i)).trans_lt (last ▸ sum)

/-- The ordered-time simplex has exactly the Lebesgue measure used in the
remainder bound, with no factorial multiplying a second time ordering. -/
theorem physical_time_measure {β : ℝ} (hβ : 0<β) (n : ℕ) :
    MeasurePreserving (times n) (volume.restrict (simplex n β)) (volume.restrict (timeChamber n β)) := by
  have h := times_measurePreserving n
  refine ⟨h.measurable,?_⟩
  rw [←times_preimage hβ, ←Measure.restrict_map h.measurable (timeChamber_measurable n β),h.map_eq]

end UV.ThermalPair.Duhamel
