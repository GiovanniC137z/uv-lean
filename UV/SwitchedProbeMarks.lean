import UV.SwitchedProbeReadout
import UV.SwitchedReturnShort
import UV.SwitchedReturnWindingSum

/-! Arbitrarily many background insertions on the two oriented spatial
links, at their respective slab times and depths. -/
noncomputable section
namespace UV.ClosedReturn
open Real MeasureTheory Set ProbabilityTheory UV.NeutralTipCharge UV.SectorPlane
open scoped RealInnerProductSpace
attribute [local instance] Real.fact_zero_lt_one

abbrev SlabProbe (T : ℝ) := C(Icc (0:ℝ) T × ProbeTorus, Spatial)

/-- Each derivative of the combined Wilson phase sees both signed links.
A product keeps all distributions of marks, including repeated hits on one link. -/
def probeMarks {T : ℝ} {m : ℕ} (L : ℝ) (B : Fin m → SlabProbe T)
    (s t : Icc (0:ℝ) T) (r u : ℝ) (x z w : Spatial) :=
  ∏ i, (probeChord L (B i) s r x z + probeChord L (B i) t u (x+z) w)

theorem probe_marks_bound {T : ℝ} {m : ℕ} (L : ℝ) (B : Fin m → SlabProbe T)
    (s t : Icc (0:ℝ) T) (r u : ℝ) (x z w : Spatial) :
    |probeMarks L B s t r u x z w| ≤ (∏ i, ‖B i‖)*(‖z‖+‖w‖)^m := by
  rw [probeMarks,Finset.abs_prod]
  calc
    _ ≤ ∏ i, (‖B i‖*(‖z‖+‖w‖)) := by
      apply Finset.prod_le_prod (fun _ _ => abs_nonneg _)
      intro i _
      exact (abs_add_le ..).trans ((add_le_add (probe_chord_bound L (B i) s r x z)
        (probe_chord_bound L (B i) t u (x+z) w)).trans_eq (mul_add ..).symm)
    _ = _ := by rw [Finset.prod_mul_distrib]; simp

set_option maxHeartbeats 1800000 in
theorem probe_marks_measurable {S : Type*} [MeasurableSpace S] {T : ℝ} {m : ℕ}
    (L : ℝ) (B : Fin m → SlabProbe T) {s t : S→Icc (0:ℝ) T} {r u : S→ℝ}
    {x z w : S→Spatial} (ms : Measurable s) (mt : Measurable t) (mr : Measurable r)
    (mu : Measurable u) (mx : Measurable x) (mz : Measurable z) (mw : Measurable w) :
    Measurable (fun a => probeMarks L B (s a) (t a) (r a) (u a) (x a) (z a) (w a)) := by
  apply Finset.measurable_prod (f:=fun i a => probeChord L (B i) (s a) (r a) (x a) (z a) +
    probeChord L (B i) (t a) (u a) (x a+z a) (w a)) Finset.univ
  intro i _
  exact ((probe_chord_continuous L (B i)).measurable.comp ((ms.prodMk mr).prodMk (mx.prodMk mz))).add
    ((probe_chord_continuous L (B i)).measurable.comp ((mt.prodMk mu).prodMk ((mx.add mz).prodMk mw)))

abbrev ShortSample := (ℝ×ℝ)×ℝ×Spatial

/-- The short contractible comparison remains absolutely integrable with
any finite number of smooth (indeed continuous) external spatial probes. -/
theorem switched_short_probes {T d κ : ℝ} (hd : 0<d) (hk : 0<κ) (n m : ℕ)
    (B : Fin m → SlabProbe T) (s t : ShortSample → Icc (0:ℝ) T) (x : ShortSample → Spatial)
    (ms : Measurable s) (mt : Measurable t) (mx : Measurable x) :
    let μ := ((volume.prod volume).restrict shortDwell).prod ((gaussianReal 0 1).prod (heatStepLaw κ))
    Integrable (fun a : ShortSample =>
      let b := a.1.1; let τ := a.1.2; let u := b+sqrt (2*τ)*|a.2.1|
      let z := sqrt b • a.2.2
      probeMarks (2*π/d) B (s a) (t a) b u (x a) z (-z) *
        (returnHalfVariance d b u τ z ^ n * twoBandDisplacementDensity (sqrt (κ*u)) (-z))) μ := by
  intro μ
  let b := fun a : ShortSample => a.1.1
  let τ := fun a : ShortSample => a.1.2
  let u := fun a : ShortSample => b a+sqrt (2*τ a)*|a.2.1|
  let z := fun a : ShortSample => sqrt (b a) • a.2.2
  let H := fun a : ShortSample => returnHalfVariance d (b a) (u a) (τ a) (z a)^n
  let G := fun a : ShortSample => twoBandDisplacementDensity (sqrt (κ*u a)) (-(z a))
  let Q := fun a : ShortSample => probeMarks (2*π/d) B (s a) (t a) (b a) (u a) (x a) (z a) (-(z a))
  let D := ∏ i, ‖B i‖
  have hD : 0≤D := Finset.prod_nonneg fun _ _ => norm_nonneg _
  have unmarked := switched_short_joint hd hk n
  have marked := switched_short_chord_moment hd hk n m
  have mQ : Measurable Q := probe_marks_measurable _ B ms mt (by fun_prop) (by dsimp [u,b,τ]; fun_prop)
    mx (by dsimp [z,b]; fun_prop) (by dsimp [z,b]; fun_prop)
  have inW : ∀ᵐ a ∂μ, a.1∈shortDwell := by
    letI := heat_step_probability hk
    apply Measure.quasiMeasurePreserving_fst.ae
    exact ae_restrict_mem ((measurable_fst measurableSet_Ioo).inter ((measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_lt measurable_snd (measurable_fst.pow_const 5))))
  apply (marked.norm.const_mul (D*2^m)).mono' (mQ.aestronglyMeasurable.mul unmarked.aestronglyMeasurable)
  filter_upwards [inW] with a ha
  have zs : ‖z a‖≤‖a.2.2‖ := by
    change ‖sqrt (b a) • a.2.2‖ ≤ _
    rw [norm_smul,Real.norm_of_nonneg (sqrt_nonneg _)]
    apply mul_le_of_le_one_left (norm_nonneg _)
    exact (sqrt_le_one.mpr ha.1.2.le)
  have qbd := probe_marks_bound (2*π/d) B (s a) (t a) (b a) (u a) (x a) (z a) (-(z a))
  rw [norm_neg] at qbd
  have big : |Q a| ≤ D*(2*‖a.2.2‖)^m := qbd.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (by linarith only [zs]) _) hD)
  change ‖Q a*(H a*G a)‖ ≤ D*2^m*‖H a*‖a.2.2‖^m*G a‖
  simp only [norm_mul,Real.norm_eq_abs,abs_pow,abs_norm] at *
  rw [mul_pow] at big
  have bd := mul_le_mul_of_nonneg_right big (mul_nonneg (abs_nonneg (H a)) (abs_nonneg (G a)))
  linarith only [bd]

/-- Absolute integral of the signed marked pair, with the same winding
gap penalty as for the unmarked heat envelope. The two links meet at x+z. -/
theorem switched_winding_probes {T κ L : ℝ} (hk : 0<κ) (hL : 0<L) {m : ℕ}
    (B : Fin m → SlabProbe T) (s t : Icc (0:ℝ) T) (x : Spatial) :
    ∃ C>0, ∀ {b R r u gap : ℝ}, 0<b → b≤r → b≤u → r≤1 → u≤1 → r≤2*R → u≤2*R → 0≤gap →
    let μ := (Measure.count : Measure OrderedHopWinding).prod (volume : Measure Spatial)
    let f := fun a : OrderedHopWinding×Spatial =>
      let v := orderedHopLattice L a.1
      let z := a.2
      let w := v-z
      if gap≤‖v‖ then probeMarks L B s t r u x z w * twoBandDisplacementDensity (sqrt (κ*r)) z *
        twoBandDisplacementDensity (sqrt (κ*u)) w else 0
    Integrable f μ ∧ (∫ a,|f a| ∂μ) ≤
      (∏ i, ‖B i‖)*C*(b^(-(3/2):ℝ))^2*exp (-(gap^2/(32*κ*R))) := by
  obtain ⟨C,hC,hW⟩ := switched_winding_sum hk hL m
  refine ⟨C,hC,?_⟩
  intro b R r u gap hb br bu r₁ u₁ rb ub hg μ f
  let v := fun a : OrderedHopWinding×Spatial => orderedHopLattice L a.1
  let w := fun a : OrderedHopWinding×Spatial => v a-a.2
  let W := fun a : OrderedHopWinding×Spatial => if gap≤‖v a‖ then
    (1+‖a.2‖+‖w a‖)^m*twoBandDisplacementDensity (sqrt (κ*r)) a.2*
      twoBandDisplacementDensity (sqrt (κ*u)) (w a) else 0
  let D := ∏ i, ‖B i‖
  have nn : 0≤D := Finset.prod_nonneg fun _ _ => norm_nonneg _
  have mv : Measurable v := (measurable_of_countable (orderedHopLattice L)).comp measurable_fst
  have mw : Measurable w := mv.sub measurable_snd
  have md (p : ℝ) : Measurable (twoBandDisplacementDensity (sqrt (κ*p))) := by
    unfold twoBandDisplacementDensity; fun_prop
  have mq := probe_marks_measurable L B (measurable_const (a:=s)) (measurable_const (a:=t))
    (measurable_const (a:=r)) (measurable_const (a:=u)) (measurable_const (a:=x)) measurable_snd mw
  have mf : Measurable f := Measurable.ite (measurableSet_le measurable_const mv.norm)
    ((mq.mul ((md r).comp measurable_snd)).mul ((md u).comp mw)) measurable_const
  have bd (a) : ‖f a‖ ≤ D*W a := by
    by_cases h : gap≤‖v a‖
    swap
    · simp only [f,W,if_neg h,norm_zero,mul_zero,le_refl,v] at *
    have hq := probe_marks_bound L B s t r u x a.2 (w a)
    have q := hq.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (show ‖a.2‖+‖w a‖≤1+‖a.2‖+‖w a‖ by linarith) m) nn)
    have pos (p : ℝ) (y : Spatial) : 0≤twoBandDisplacementDensity (sqrt (κ*p)) y := by
      unfold twoBandDisplacementDensity; positivity
    dsimp only [f,W]; rw [if_pos h,if_pos h,norm_mul,norm_mul,Real.norm_eq_abs,
      Real.norm_of_nonneg (pos _ _),Real.norm_of_nonneg (pos _ _)]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right q (pos _ _)) (pos _ _)).trans_eq
      (by dsimp [D,w,v]; ring)
  obtain ⟨iw,bound⟩ := hW hb br bu r₁ u₁ rb ub hg
  change Integrable W μ at iw
  have ifin := (iw.const_mul D).mono' mf.aestronglyMeasurable (ae_of_all _ bd)
  refine ⟨ifin,?_⟩
  have cmp := integral_mono ifin.norm (iw.const_mul D) bd
  rw [integral_const_mul] at cmp
  simpa only [Real.norm_eq_abs,D,mul_assoc] using cmp.trans (mul_le_mul_of_nonneg_left bound nn)

end UV.ClosedReturn
