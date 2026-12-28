import UV.OpticalEndpointCircleSides

/-! Independence in the space of continuous paths after subtraction of the common angular value. The result is pointwise in both (possibly very unequal) clock durations. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open Real UV.OpticalPairVolume

set_option maxHeartbeats 1600000

open ProbabilityTheory
namespace CircleClock

def side (a b : ℝ) (r : Bool) (f : Curve) : Curve where
  toFun s := f (stamp (a+b) (moment a b r s))-f (stamp (a+b) a)
  continuous_toFun := by
    apply Continuous.sub _ continuous_const
    apply f.continuous.comp
    apply (stamp_c _).comp
    cases r <;> unfold moment <;> simp <;> fun_prop

def anchored (f : Curve) : Curve := f-ContinuousMap.const _ (f 1)
def both (a b : ℝ) (f : Curve) := (side a b false f,side a b true f)

theorem side_c (a b : ℝ) (r : Bool) : Continuous (side a b r) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  let g := fun u : unitInterval=>stamp (a+b) (moment a b r u)
  have hg : Continuous g := by
    apply (stamp_c _).comp
    cases r <;> unfold moment <;> simp <;> fun_prop
  exact (continuous_eval.comp (continuous_fst.prodMk (hg.comp continuous_snd))).sub
    ((continuous_eval_const _).comp continuous_fst)

theorem both_c (a b : ℝ) : Continuous (both a b) :=
  (side_c _ _ _).prodMk (side_c _ _ _)

theorem anchored_c : Continuous anchored := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact continuous_eval.sub ((continuous_eval_const _).comp continuous_fst)

theorem side_obs (a b : ℝ) (r : Bool) (u : unitInterval) :
    ∀ᵐ z ∂noise, side a b r (stretch (a+b) z) u=z (feature a b r u) := by
  filter_upwards [stretch_read (a+b) (stamp (a+b) (moment a b r u)),stretch_read (a+b) (stamp (a+b) a),
    sub_eval (spot (a+b) (moment a b r u)) (spot (a+b) a)] with z h k e
  exact (congrArg₂ (·-·) h k).trans e.symm

theorem anchored_obs (c : ℝ) (u : unitInterval) :
    ∀ᵐ z ∂noise, anchored (stretch c z) u=z (endMark c u) := by
  filter_upwards [stretch_read c u,stretch_read c 1,
    sub_eval (unit c u) (unit c 1)] with z h k e
  exact (congrArg₂ (·-·) h k).trans e.symm

theorem noise_zero : ∀ᵐ z ∂noise,z 0=0 := by
  simpa only [sub_self] using sub_eval 0 0

theorem stretch_fixed (c : ℝ) : Measurable (stretch c) :=
  measurable_const.smul path_measurable

theorem split {a b : ℝ} (ha : 0<a) (hb : 0<b) :
    noise.map (fun z=>both a b (stretch (a+b) z))=
    (noise.prod noise).map (fun z=> (anchored (stretch a z.1),anchored (stretch b z.2))) := by
  obtain ⟨d,hd⟩ := TopologicalSpace.exists_dense_seq unitInterval
  let I := Bool × ℕ
  let f (x : Curve × Curve) (i : I) := if i.1 then x.2 (d i.2) else x.1 (d i.2)
  have cf : Continuous f := continuous_pi fun i=> by
    by_cases k : i.1=true <;> simp [f,k] <;> fun_prop
  have inj : Function.Injective f := by
    intro x y e
    exact Prod.ext
      (ContinuousMap.ext fun t=>congrFun (hd.equalizer x.1.continuous y.1.continuous
        (funext fun n=>congrFun e (false,n))) t)
      (ContinuousMap.ext fun t=>congrFun (hd.equalizer x.2.continuous y.2.continuous
        (funext fun n=>congrFun e (true,n))) t)
  let u (i : I) := feature a b i.1 (d i.2)
  let L (i : I) := if i.1 then (0:V) else endMark a (d i.2)
  let R (i : I) := if i.1 then endMark b (d i.2) else (0:V)
  refine same_law f cf inj _ ((both_c a b).measurable.comp (stretch_fixed (a+b))) _
    ((anchored_c.measurable.comp ((stretch_fixed a).comp measurable_fst)).prodMk
      (anchored_c.measurable.comp ((stretch_fixed b).comp measurable_snd))) u L R ?_ ?_ ?_
  · rintro ⟨r,i⟩
    cases r <;> exact side_obs _ _ _ _
  · rintro ⟨r,i⟩
    cases r
    · filter_upwards [Measure.quasiMeasurePreserving_fst.ae (anchored_obs a (d i)),
        Measure.quasiMeasurePreserving_snd.ae noise_zero] with z hz h
      simpa only [f,L,R,Bool.false_eq_true,if_false,h,add_zero] using hz
    · filter_upwards [Measure.quasiMeasurePreserving_fst.ae noise_zero,
        Measure.quasiMeasurePreserving_snd.ae (anchored_obs b (d i))] with z h hz
      simpa only [f,L,R,if_true,h,zero_add] using hz
  · rintro ⟨r,i⟩ ⟨s,j⟩
    cases r <;> cases s <;> simp only [L,R,u,if_true,Bool.false_eq_true,if_false,inner_zero_right,
      inner_zero_left,add_zero,zero_add]
    · exact left_pair ha hb _ _
    · exact cross_pair ha hb _ _
    · rw [real_inner_comm,cross_pair ha hb]
    · exact right_pair ha hb _ _

end CircleClock

end UV.OpticalMoment
