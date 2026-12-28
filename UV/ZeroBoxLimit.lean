import UV.ZeroBoxConvergence
import UV.ZeroBoxFar
import UV.ZeroBoxMeasure

/-! Limit of the photon-grid part with all moving nonexceptional transfers, in the presence of a bounded convergent integrated vertex multiplier. Each Maxwell or instantaneous photon is included with both of its actual marks. -/

noncomputable section
open MeasureTheory Filter Set UV.SectorPlane UV.CommonSink
open scoped Topology
namespace UV.BoxLimit

set_option maxHeartbeats 1200000

local notation "V" => OSFourSpace

open UV.SectorPlane.CTPacketGraph
variable {E : Type} {n : ℕ} [Fintype E] [DecidableEq E]
  (G : CTPacketGraph E n) (R : WilsonIncidenceBasis G.Row)
variable {v a δ : ℝ} (g : GradedGaugeCutoff v) (L : E → CTPhoton)
  (hv : 0<v) (ha : 0<a)

structure MeshData (G : CTPacketGraph E n) (d : ℕ → ℝ) (b : ℕ → Fin n → V)
    (t : Fin n → V) : Prop where
  positive : ∀ i,0<d i
  small : ∀ i,d i≤1
  zero : Tendsto d atTop (𝓝 0)
  limit : Tendsto b atTop (𝓝 t)
  grid : ∀ i j,Grid (d i) (point (b i j))
  unmarked : ∀ i j,j∉G.marked → b i j=0
  regular : G.Nonexceptional t

variable {d : ℕ → ℝ} {b : ℕ → Fin n → V} {t : Fin n → V}
  {Y : ℕ → Chart R → ℂ} {y : Chart R → ℂ} (h : MeshData G d b t)
  (hm : ∀ i,Measurable (Y i)) (hy : Measurable y) {A : ℝ} (hA : 0≤A)
  (hb : ∀ i z,‖Y i z‖≤A)
  (hc : ∀ᵐ z : Chart R,Tendsto (fun i => Y i (sample (d i) ∘ z)) atTop (𝓝 (y z)))

include hv ha h hm hy hA hb hc in
theorem fixed_limit :
    Tendsto (fun i => ∫ z,Y i (emit (d i) ∘ z)*photon G R g L a (b i) (emit (d i) ∘ z)
      ∂Measure.pi (fun _ : R.Chord => ticks (d i))) atTop
      (𝓝 (∫ z,y z*photon G R g L a t z)) := by
  have H i := lattice_eq (h.positive i) ((hm i).mul (photon_meas G R g L (b i) (a:=a)))
  simp_rw [H]
  obtain ⟨δ,hδ,hf⟩ := far_eventually G h.limit h.regular
  obtain ⟨N,hN⟩ := eventually_atTop.1 hf
  let k := fun i => i+N
  have ht : Tendsto k atTop atTop := tendsto_add_atTop_nat N
  have ht' : Tendsto (fun i => b (k i)) atTop (𝓝 t) := h.limit.comp ht
  let B := K v a δ
  let C := budget R
  apply (tendsto_add_atTop_iff_nat N).mp
  refine moving_majorant (H:=fun i z => A*major R v a B C (b (k i)) z)
    (h:=fun z => A*major R v a B C t z) ?_ ((hy.mul
      (photon_meas G R g L t)).aestronglyMeasurable)
    (fun i => (major_int R v ha B C _).const_mul A)
    ((major_int R v ha B C _).const_mul A) ?_ ?_ ?_ ?_
  · intro i
    exact (((hm (k i)).mul (photon_meas G R g L (b (k i)) (a:=a))).comp
      (measurable_pi_lambda _ (fun j => (sample_meas (d (k i))).comp
        (measurable_pi_apply j)))).aestronglyMeasurable
  · intro i
    have hfar := hN (k i) (Nat.le_add_left _ _)
    filter_upwards [ae_nonzero G R (far_ne G hδ hfar (h.unmarked (k i)))] with z hz
    rw [norm_mul]
    exact mul_le_mul (hb _ _) (sampled G R g L hv ha (h.positive _) (h.small _)
      (h.grid _) hδ hfar z hz) (norm_nonneg _) hA
  · filter_upwards [hc,ae_nonzero G R h.regular] with z hz hz'
    exact (hz.comp ht).mul ((photon_cont G R g L hv h.limit
      (sample_tendsto h.positive h.zero z) hz').comp ht)
  · filter_upwards [major_tendsto G R ht' h.regular v a B C] with z hz
    exact hz.const_mul _
  · intro i
    rw [integral_const_mul,integral_const_mul,major_eq R v ha B C _ t]

end UV.BoxLimit