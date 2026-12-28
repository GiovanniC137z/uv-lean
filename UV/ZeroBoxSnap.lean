import UV.ZeroBoxLattice

/-! Realize each normalized spatial sum as an integral over disjoint cells, retaining the continuous geometric-time momentum. The displacement shrinks with the same mesh on every incidence. -/

noncomputable section
open MeasureTheory Filter Set UV.SectorPlane UV.CommonSink
open scoped Topology
namespace UV.BoxLimit

set_option maxHeartbeats 1200000

local notation "V" => OSFourSpace

abbrev Mode := Fin 3 → ℤ
def index (d : ℝ) (x : Spatial) : Mode := fun j => ⌊x j / d⌋
def node (d : ℝ) (k : Mode) : Spatial := WithLp.toLp 2 (fun j => d*(k j:ℝ))

def sample (d : ℝ) (p : V) :=
  orderedPhotonChart.symm (p 0,node d (index d (point p)))

theorem index_meas (d : ℝ) : Measurable (index d) := by
  apply measurable_pi_lambda
  intro j
  exact (((EuclideanSpace.proj j : Spatial →L[ℝ] ℝ).continuous.measurable).div_const d).floor

theorem sample_meas (d : ℝ) : Measurable (sample d) :=
  orderedPhotonChart.symm.measurable.comp
    ((EuclideanSpace.proj 0 : V →L[ℝ] ℝ).continuous.measurable.prodMk
      ((measurable_of_countable (node d)).comp
        ((index_meas d).comp orderedPhotonChart.measurable.snd)))

theorem sample_time (d : ℝ) (x : V) : sample d x 0=x 0 := by
  rw [←ordered_photon_chart_time (p:=sample d x),sample,MeasurableEquiv.apply_symm_apply]

theorem sample_point (d : ℝ) (x : V) :
    point (sample d x) = node d (index d (point x)) := by
  rw [point,sample,MeasurableEquiv.apply_symm_apply]

theorem grid_sample (d : ℝ) (x : V) : Grid d (point (sample d x)) := by
  rw [sample_point]
  exact fun j => ⟨index d (point x) j,rfl⟩

variable {d : ℝ} (hd : 0<d)

include hd

theorem index_cell (x : Spatial) (k : Mode) :
    index d x=k ↔ ∀ j,x j ∈ Ico (d*(k j:ℝ)) (d*((k j:ℝ)+1)) := by
  rw [funext_iff]
  apply forall_congr'
  intro j
  rw [index,Int.floor_eq_iff,le_div_iff₀ hd,div_lt_iff₀ hd,mul_comm _ d,mul_comm _ d]
  rfl

theorem sample_error (x : V) : ‖sample d x - x‖ ≤ 4*d := by
  have he (j : Fin 4) : ‖(sample d x-x) j‖ ≤ d := by
    cases j using Fin.cases with
    | zero => simp [sample_time,hd.le]
    | succ j =>
      have h := (index_cell hd (point x) _).mp rfl j
      change ‖sample d x j.succ-x j.succ‖ ≤ _
      rw [←ordered_photon_chart_space (p:=sample d x) (j:=j),
        ←ordered_photon_chart_space (p:=x) (j:=j)]
      change ‖point (sample d x) j-point x j‖ ≤ _
      rw [sample_point,Real.norm_eq_abs]
      change |d*(index d (point x) j:ℝ)-point x j|≤d
      exact abs_le.mpr ⟨by linarith [h.2],by linarith [h.1]⟩
  let u := sample d x-x
  have hu : u = ∑ j : Fin 4,EuclideanSpace.single j (u j) := by
    ext i
    change u i = (EuclideanSpace.proj i : V →L[ℝ] ℝ) (∑ j : Fin 4,EuclideanSpace.single j (u j))
    rw [map_sum]
    change _ = ∑ j : Fin 4,(EuclideanSpace.single j (u j)) i
    simp [EuclideanSpace.single_apply]
  calc
    ‖u‖ = _ := congrArg norm hu
    _ ≤ ∑ j : Fin 4,‖(EuclideanSpace.single j (u j):V)‖ := norm_sum_le _ _
    _ ≤ ∑ _ : Fin 4,d := Finset.sum_le_sum fun i _ => by simpa using he i
    _ = _ := by simp

end UV.BoxLimit