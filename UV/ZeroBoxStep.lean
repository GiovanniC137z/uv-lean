import UV.ZeroBoxAverage

/-! An axis derivative gives an exact finite increment on every lattice translate. Its Lebesgue integral vanishes by translation invariance. This argument also works for the one-carrier contact after the grading cancellation. -/

noncomputable section
open MeasureTheory Filter Set UV.SectorPlane UV.CommonSink
open scoped Topology
namespace UV.BoxLimit

set_option maxHeartbeats 1200000

local notation "V" => OSFourSpace

def axis (i : Fin 3) : UnitVector Spatial :=
  ⟨EuclideanSpace.single i 1,by simp⟩

def segment := (volume : Measure ℝ).restrict (Ioc 0 1)
instance segment_probability : IsProbabilityMeasure segment :=
  ⟨by simp [segment,Real.volume_Ioc]⟩

def Slope (i : Fin 3) (f g : Spatial → ℂ) :=
  ∀ (x : Spatial) (t : ℝ),HasDerivAt (fun s : ℝ => f (x+s • (axis i).val))
    (g (x+t • (axis i).val)) t

variable {i : Fin 3} {A B d : ℝ} {f g : Spatial → ℂ}
  (h : Sampled A f) (k : Sampled B g) (hb : ∀ p,‖g p‖≤B) (he : Slope i f g)

include k hb he in
theorem increment (x : Spatial) (s : ℝ) :
    f (x+s • (axis i).val)-f x =
      s • ∫ t : ℝ,g (x+(t*s) • (axis i).val) ∂segment := by
  let v := (axis i).val
  have hm : Measurable (fun t : ℝ => g (x+(t*s) • v)) :=
    k.meas.comp (measurable_const.add ((measurable_id.mul_const s).smul_const _))
  have hi : Integrable (fun t : ℝ => g (x+(t*s) • v)) segment :=
    (integrable_const B).mono' hm.aestronglyMeasurable (ae_of_all _ fun _ => hb _)
  have hd (t : ℝ) : HasDerivAt (fun t : ℝ => f (x+(t*s) • v))
      (s • g (x+(t*s) • v)) t := by
    simpa only [Function.comp_def,id_eq,one_mul] using
      (he x (t*s)).scomp t ((hasDerivAt_id t).mul_const s)
  have ht : IntervalIntegrable (fun t : ℝ => s • g (x+(t*s) • v)) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr (hi.smul s)
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0:ℝ)) (b := 1)
    (fun t _ => hd t) ht
  rw [intervalIntegral.integral_of_le zero_le_one,integral_smul,one_mul,zero_mul,zero_smul,
    add_zero] at hh
  exact hh.symm

include h k hb he in
theorem slope_zero : (∫ x,g x)=0 := by
  let v := (axis i).val
  have hm : Measurable (fun z : Spatial × ℝ => g (z.1+z.2 • v)) :=
    k.meas.comp (measurable_fst.add (measurable_snd.smul_const _))
  have hi : Integrable (fun z : Spatial × ℝ => g (z.1+z.2 • v)) (volume.prod segment) := by
    apply (integrable_prod_iff' hm.aestronglyMeasurable).mpr
    refine ⟨ae_of_all _ fun t => k.int.comp_add_right (t • v),?_⟩
    simp only [integral_add_right_eq_self (fun x => ‖g x‖)]
    exact integrable_const _
  have hs (x : Spatial) : f (x+v)-f x = ∫ t,g (x+t • v) ∂segment := by
    simpa only [one_smul,mul_one] using increment k hb he x 1
  have hw := integral_congr_ae (μ:=(volume : Measure Spatial)) (ae_of_all _ hs)
  rw [integral_sub (h.int.comp_add_right _) h.int,integral_add_right_eq_self,sub_self,
    integral_integral_swap (f:=fun x t => g (x+t • v)) hi] at hw
  simpa only [integral_add_right_eq_self g,integral_const,Measure.real,measure_univ,ENNReal.toReal_one,one_smul] using hw.symm

include h k hb he in
theorem mesh_increment (hd : 0<d) (hd' : d≤1) (a : Spatial) (s : ℝ) :
    sumAt d f (a+s • (axis i).val)-sumAt d f a =
      s • ∫ t : ℝ,sumAt d g (a+(t*s) • (axis i).val) ∂segment := by
  let v := (axis i).val
  have hm : Measurable (fun t : ℝ => a+(t*s) • v) :=
    measurable_const.add ((measurable_id.mul_const s).smul_const _)
  have hi := k.moving hd hd' hm (μ:=segment)
  unfold sumAt
  rw [←integral_sub (h.grid _ hd hd' _).1 (h.grid _ hd hd' _).1,
    integral_integral_swap (f:=fun t x => g (floorAt d x+(a+(t*s) • v))) hi.swap,
    ←integral_smul]
  apply integral_congr_ae
  filter_upwards with p
  simp only [←add_assoc]
  exact increment k hb he _ _

end UV.BoxLimit