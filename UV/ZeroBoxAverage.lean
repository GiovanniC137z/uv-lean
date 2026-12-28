import UV.ZeroBoxTiling

/-! Averaging all offsets in one reciprocal cell recovers the Lebesgue integral. All inequalities below keep the spatial shift arbitrary. -/

noncomputable section
open MeasureTheory Filter Set UV.SectorPlane UV.CommonSink
open scoped Topology
namespace UV.BoxLimit

set_option maxHeartbeats 1200000

local notation "V" => OSFourSpace

def sumAt (d : ℝ) (f : Spatial → ℂ) (a : Spatial) :=
  ∫ x,f (floorAt d x+a)

structure Sampled (A : ℝ) (f : Spatial → ℂ) : Prop where
  meas : Measurable f
  int : Integrable f
  cost : (∫ x,‖f x‖)≤A
  grid : ∀ d : ℝ,0<d → d≤1 → ∀ a : Spatial,
    Integrable (fun x => f (floorAt d x+a)) ∧ (∫ x,‖f (floorAt d x+a)‖)≤A

variable {A B d : ℝ} {f g : Spatial → ℂ}

theorem Sampled.nn (h : Sampled A f) : 0≤A :=
  (integral_nonneg fun _ => norm_nonneg _).trans h.cost

theorem Sampled.mono (h : Sampled A f) (he : A≤B) : Sampled B f :=
  ⟨h.meas,h.int,h.cost.trans he,fun d hd hd' a =>
    ⟨(h.grid d hd hd' a).1,(h.grid d hd hd' a).2.trans he⟩⟩

theorem Sampled.add (h : Sampled A f) (k : Sampled B g) :
    Sampled (A+B) (fun p => f p + g p) := by
  have bound {f g : Spatial → ℂ} (hf : Integrable f) (hg : Integrable g)
      (ha : (∫ p,‖f p‖)≤A) (hb : (∫ p,‖g p‖)≤B) :
      (∫ p,‖f p+g p‖)≤A+B := by
    apply (integral_mono (hf.add hg).norm (hf.norm.add hg.norm)
      (fun x => norm_add_le _ _)).trans
    simp only [Pi.add_apply,integral_add hf.norm hg.norm]
    exact add_le_add ha hb
  refine ⟨h.meas.add k.meas,h.int.add k.int,bound h.int k.int h.cost k.cost,?_⟩
  intro d hd hd' a
  obtain ⟨i,hi⟩ := h.grid _ hd hd' a
  obtain ⟨j,hj⟩ := k.grid _ hd hd' a
  exact ⟨i.add j,bound i j hi hj⟩

variable (h : Sampled A f) (hd : 0<d) (hd' : d≤1)

include h hd hd'

theorem Sampled.moving {T : Type} [MeasurableSpace T] {μ : Measure T} [IsFiniteMeasure μ]
    {b : T → Spatial} (hb : Measurable b) :
    Integrable (fun z : Spatial × T => f (floorAt d z.1+b z.2)) (volume.prod μ) := by
  have hm := h.meas.comp (((floor_meas d).comp measurable_fst).add (hb.comp measurable_snd))
  apply (integrable_prod_iff' hm.aestronglyMeasurable).mpr
  refine ⟨ae_of_all _ fun t => (h.grid _ hd hd' (b t)).1,?_⟩
  apply (integrable_const A).mono' hm.stronglyMeasurable.norm.integral_prod_left'.aestronglyMeasurable
  filter_upwards with t
  rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  exact (h.grid _ hd hd' (b t)).2

theorem Sampled.average :
    Integrable (sumAt d f) (tileMass d) ∧
    (∫ y,sumAt d f y ∂tileMass d) = d^3 • ∫ x,f x := by
  haveI := tile_finite hd
  have hi := h.moving hd hd' (μ:=tileMass d) (measurable_id (α:=Spatial))
  refine ⟨hi.integral_prod_right,?_⟩
  unfold sumAt
  rw [integral_integral_swap (f:=fun y x => f (floorAt d x+y)) hi.swap]
  let H := fun x : Spatial => ∫ y,f (x+y) ∂tileMass d
  have he := floor_sum hd H hi.integral_prod_left
  refine he.trans ?_
  congr 1
  rw [← (tile_series hd h.int).tsum_eq]
  apply tsum_congr
  intro k
  exact integral_congr_ae (ae_of_all _ fun y => congrArg f (add_comm _ _))

theorem Sampled.error (ht : ∀ y ∈ tile d,‖sumAt d f 0-sumAt d f y‖≤B) :
    ‖sumAt d f 0 - ∫ x,f x‖ ≤ B := by
  haveI := tile_finite hd
  have hh : ∀ᵐ y ∂tileMass d, ‖sumAt d f 0-sumAt d f y‖≤B :=
    (ae_restrict_mem (tile_meas d)).mono ht
  have hi := (h.average hd hd').1
  have hn := norm_integral_le_of_norm_le_const hh
  rw [integral_sub (integrable_const _) hi,integral_const,(h.average hd hd').2,tile_real hd,
    ←smul_sub,norm_smul,Real.norm_of_nonneg (by positivity)] at hn
  rw [mul_comm B] at hn
  exact le_of_mul_le_mul_left hn (show 0<d^3 by positivity)

end UV.BoxLimit