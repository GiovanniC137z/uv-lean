import UV.ShapeScreen

/-! Fixed-shape four-dimensional soft limit at a moving external momentum, including the second term produced by the shared conditional vacuum. -/

noncomputable section
open Real Set Filter MeasureTheory
open scoped ENNReal Topology RealInnerProductSpace
open UV.HeatLinkDeterminant UV.HeatLinkMarks
namespace UV.FixedShape
local notation "V" => OSFourSpace
variable {a m δ σ : ℝ}



open UV.CarrierResponse

structure Isotropic (S : V → ℝ) (C : ℝ) : Prop where
  cont : Continuous S
  positive : ∀ x, 0 ≤ S x
  bound : ∀ x, S x ≤ C
  radial : ∀ x y, ‖x‖=‖y‖ → S x=S y

variable {S : V → ℝ} {C : ℝ} {v : V}
def channel (a : ℝ) (S : V → ℝ) (v q p : V) :=
  photon a p * (S (q-p)*‖transverse p v‖^2+3/2*S 0)
def averaged (a : ℝ) (S : V → ℝ) (p : V) :=
  photon a p * (3/4*S p+3/2*S 0)

theorem channel_measurable (h : Isotropic S C) (a : ℝ) (v q : V) :
    Measurable (channel a S v q) := by
  have := h.cont.measurable
  unfold channel photon transverse
  fun_prop

theorem channel_continuous (h : Isotropic S C) (a : ℝ) (v q : V) {p : V} (hp : p≠0) :
    ContinuousAt (fun x : V × V => channel a S v x.1 x.2) (q,p) := by
  have := h.cont
  have hn : ‖(q,p).2‖^2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr hp)
  unfold channel photon transverse
  fun_prop (disch := exact hn)

theorem Isotropic.channel_bound (h : Isotropic S C) (a : ℝ) (hv : ‖v‖=1) (q p : V) :
    ‖channel a S v q p‖ ≤ (C+3/2*C)*photon a p := by
  have hp : 0 ≤ photon a p := by unfold photon; positivity
  have hu := h.positive (q-p)
  have hz := h.positive 0
  rw [channel,Real.norm_of_nonneg (by positivity),mul_comm _ (photon a p)]
  apply mul_le_mul_of_nonneg_left _ hp
  exact add_le_add ((mul_le_of_le_one_right hu (screen_bound p hv)).trans (h.bound _))
    (mul_le_mul_of_nonneg_left (h.bound 0) (by norm_num))

theorem Isotropic.angle (h : Isotropic S C) (ha : 0<a) (hv : ‖v‖=1) :
    (∫ p, channel a S v 0 p) = ∫ p, averaged a S p := by
  let W := fun p => photon a p*S p
  have hph := (continuum_soft_edge_budgets ha).1
  have hi : Integrable W := by
    apply (hph.mul_const C).mono'
      (hph.aestronglyMeasurable.mul h.cont.aestronglyMeasurable)
    filter_upwards with p
    have hp : 0 ≤ photon a p := by unfold photon; positivity
    change ‖photon a p * S p‖ ≤ _
    rw [Real.norm_of_nonneg (mul_nonneg hp (h.positive _))]
    exact mul_le_mul_of_nonneg_left (h.bound _) hp
  have hW (x y : V) (he : ‖x‖=‖y‖) : W x=W y := by
    dsimp [W,photon]; rw [he,h.radial x y he]
  let T := fun p => photon a p*(3/2*S 0)
  have ht : Integrable T := hph.mul_const _
  have hs : Integrable (fun p => W p*‖transverse p v‖^2) := by
    refine hi.norm.mono' (hi.aestronglyMeasurable.mul ?_) ?_
    · apply Measurable.aestronglyMeasurable; unfold transverse; fun_prop
    filter_upwards with p
    change ‖W p*‖transverse p v‖^2‖ ≤ _
    rw [norm_mul,Real.norm_of_nonneg (sq_nonneg _)]
    exact mul_le_of_le_one_right (norm_nonneg _) (screen_bound p hv)
  have hf : channel a S v 0 = fun p => W p*‖transverse p v‖^2+T p := by
    funext p
    rw [channel,h.radial (0-p) p (by simp),mul_add,←mul_assoc]
  have hg : averaged a S = fun p => 3/4*W p+T p := by
    funext p; unfold averaged W T; ring
  rw [hf,hg,integral_add hs ht,integral_add (hi.const_mul _) ht,
    integral_const_mul,isotropic_screen W hi hW hv]

theorem channel_path {ι : Type*} {l : Filter ι} (h : Isotropic S C) (a : ℝ) (v : V)
    {x : V} (hx : x ≠ 0) {q y : ι → V} (hq : Tendsto q l (𝓝 0)) (hy : Tendsto y l (𝓝 x)) :
    Tendsto (fun i => channel a S v (q i) (y i)) l (𝓝 (channel a S v 0 x)) := by
  have hh := (channel_continuous h a v 0 hx).tendsto.comp (hq.prodMk_nhds hy)
  simpa only [Function.comp_def] using hh

theorem soft_limit {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {d : ι → ℝ}
    (b : NormalReciprocalBasis) (c : ι → NormalReciprocalBasis)
    (hd : Tendsto d l (𝓝[>] 0)) (hc : ∀ᶠ i in l, ∀ j,c i j=d i • b j)
    (h : Isotropic S C) (ha : 0<a) (hv : ‖v‖=1) {q : ι → V} (hq : Tendsto q l (𝓝 0)) :
    Tendsto (fun i => (∑' k : NormalReciprocalLattice (c i), channel a S v (q i) k)/physical b (d i))
      l (𝓝 ((∫ p, averaged a S p)/(2*π)^4)) := by
  have hC := (h.positive 0).trans (h.bound 0)
  have H := expanding b c hd hc (fun i => channel a S v (q i)) (channel a S v 0)
    (fun i => channel_measurable h a v (q i))
    (fun x hx => channel_path h a v hx hq (y:=fun i => sample b (d i) x) ((sample_tendsto b x).comp hd))
    (C:=C+3/2*C) ha (by positivity) (.of_forall fun i => h.channel_bound a hv (q i))
  rw [h.angle ha hv] at H
  exact H

end UV.FixedShape
