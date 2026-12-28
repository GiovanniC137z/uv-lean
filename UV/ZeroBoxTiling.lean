import UV.ZeroBoxMeasure

/-! The charged loop grid in spatial momentum. Its translates tile the full three-plane, with no omitted charged mode. Only photon harmonic modes are excluded. -/

noncomputable section
open MeasureTheory Filter Set UV.SectorPlane UV.CommonSink
open scoped Topology
namespace UV.BoxLimit

set_option maxHeartbeats 1200000

local notation "V" => OSFourSpace

open scoped ENNReal

def floorAt (d : ℝ) := node d ∘ index d
def tile (d : ℝ) : Set Spatial := index d ⁻¹' {0}
def tileMass (d : ℝ) := (volume : Measure Spatial).restrict (tile d)

theorem floor_meas (d : ℝ) : Measurable (floorAt d) :=
  (measurable_of_countable (node d)).comp (index_meas d)

theorem tile_meas (d : ℝ) : MeasurableSet (tile d) :=
  index_meas d (measurableSet_singleton _)

variable {d : ℝ} (hd : 0<d)

include hd

theorem tile_volume : volume (tile d) = ENNReal.ofReal (d^3) := by
  rw [tile,(index_volume hd).measure_preimage (measurableSet_singleton _).nullMeasurableSet,
    Measure.smul_apply,Measure.count_singleton,smul_eq_mul,mul_one]

theorem tile_finite : IsFiniteMeasure (tileMass d) :=
  ⟨by rw [tileMass,Measure.restrict_apply_univ,tile_volume hd];exact ENNReal.ofReal_lt_top⟩

theorem tile_real : (tileMass d).real univ = d^3 := by
  rw [Measure.real,tileMass,Measure.restrict_apply_univ,tile_volume hd,ENNReal.toReal_ofReal
    (by positivity)]

theorem small_tile {x : Spatial} (hx : x ∈ tile d) (i : Fin 3) : ‖x i‖ ≤ d := by
  have h := (index_cell hd x 0).mp hx i
  simp only [Pi.zero_apply,Int.cast_zero,mul_zero,zero_add,mul_one,mem_Ico] at h
  rw [Real.norm_of_nonneg h.1]
  exact h.2.le

theorem floor_shift (x : Spatial) : ‖floorAt d x - x‖ ≤ 3*d := by
  let u := floorAt d x-x
  have he (j : Fin 3) : ‖u j‖ ≤ d := by
    have h := (index_cell hd x _).mp rfl j
    change ‖d*(index d x j:ℝ)-x j‖≤d
    rw [Real.norm_eq_abs]
    exact abs_le.mpr ⟨by linarith [h.2],by linarith [h.1]⟩
  have hu : u = ∑ j : Fin 3,EuclideanSpace.single j (u j) := by
    ext i
    change u i = (EuclideanSpace.proj i : Spatial →L[ℝ] ℝ) (∑ j : Fin 3,EuclideanSpace.single j (u j))
    rw [map_sum]
    change _ = ∑ j : Fin 3,(EuclideanSpace.single j (u j)) i
    simp [EuclideanSpace.single_apply]
  calc
    ‖u‖ = _ := congrArg norm hu
    _ ≤ ∑ j : Fin 3,‖(EuclideanSpace.single j (u j):Spatial)‖ := norm_sum_le _ _
    _ ≤ ∑ _ : Fin 3,d := Finset.sum_le_sum fun i _ => by simpa using he i
    _ = _ := by simp

theorem tile_series {f : Spatial → ℂ} (hf : Integrable f) :
    HasSum (fun k => ∫ y,f (y+node d k) ∂tileMass d) (∫ x,f x) := by
  classical
  let D := fun k : Mode => index d ⁻¹' {k}
  have hD (k) : MeasurableSet (D k) := index_meas d (measurableSet_singleton k)
  have hall : ⋃ k,D k = univ := eq_univ_of_forall fun x => mem_iUnion.mpr ⟨index d x,rfl⟩
  have hdis : Pairwise (fun i j => Disjoint (D i) (D j)) :=
    fun _ _ hne => Set.disjoint_left.mpr fun _ hi hj => hne (hi.symm.trans hj)
  have hpre (k : Mode) : (fun x : Spatial => x+node d k) ⁻¹' (D k) = tile d := by
    ext x
    change index d (x+node d k)=k ↔ index d x=0
    rw [index_cell hd,index_cell hd]
    apply forall_congr'
    intro j
    change x j + d*(k j:ℝ) ∈ Ico _ _ ↔ _
    simp only [Pi.zero_apply,Int.cast_zero,mul_zero,zero_add,mul_one,mem_Ico]
    constructor <;> rintro ⟨h,h'⟩ <;> constructor <;> linarith
  have hs := hasSum_integral_iUnion hD hdis hf.integrableOn
  rw [hall,setIntegral_univ] at hs
  apply hs.congr_fun
  intro k
  have he := (measurePreserving_add_right volume (node d k)).setIntegral_preimage_emb
    (Homeomorph.addRight _).measurableEmbedding f (D k)
  rwa [hpre k] at he

theorem floor_sum (f : Spatial → ℂ) (hf : Integrable (fun x => f (floorAt d x))) :
    (∫ x, f (floorAt d x)) = d^3 • (∑' k : Mode, f (node d k)) := by
  have h : Measurable (fun k => f (node d k)) := measurable_of_countable _
  have hi := (integrable_map_measure h.aestronglyMeasurable
    (index_meas d).aemeasurable (μ:=(volume : Measure Spatial))).mpr hf
  have he := integral_map (index_meas d).aemeasurable h.aestronglyMeasurable
    (μ:=(volume : Measure Spatial))
  rw [(index_volume hd).map_eq] at he hi
  rw [integral_countable' hi] at he
  simp only [Measure.real,Measure.smul_apply,Measure.count_singleton,smul_eq_mul,mul_one,
    ENNReal.toReal_ofReal (show 0≤d^3 by positivity)] at he
  rw [Complex.real_smul]
  simp only [Complex.real_smul,tsum_mul_left] at he
  exact he.symm

end UV.BoxLimit