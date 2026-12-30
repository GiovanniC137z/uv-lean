import UV.NeutralStep

/-! Discrete upper comparison with a classical solution. The variation
of its time derivative on the compact time strip is the only error. -/

noncomputable section
open Real Set Filter MeasureTheory
open scoped ENNReal Topology RealInnerProductSpace
namespace UV.NeutralGaussian

open UV.CollarEigenmode UV.ExpandedNormalWord UV.ExpandedRadialOperator
open UV.ExpandedSpectralHeat UV.ExpandedBoundedRadialKernel
open UV.ExpandedNeutralRadial UV.ExpandedPositiveHeatGreen UV.ChargedSurvival
open UV.ContinueCollarHSIdentity (radialMeasure)
local notation "μ" => radialMeasure
local notation "I" => Icc (0:ℝ) 1
local notation "J" => Ioc (0:ℝ) 1

structure Strip (T : ℝ) (f g w : ℝ → ℝ → ℝ) : Prop where
  cont : ∀ t∈Icc 0 T,Continuous (f t)
  zero : ∀ t∈Icc 0 T,0≤f t 0
  one : ∀ t∈Icc 0 T,0≤f t 1
  time : ∀ t∈Icc 0 T,∀ x∈I,HasDerivAt (fun r => f r x) (w t x) t
  ctime : ContinuousOn (Function.uncurry w) (Icc 0 T ×ˢ I)
  space : ∀ t∈Icc 0 T, ∀ x∈Ioo 0 1,HasDerivAt (f t) (g t x) x ∧
    HasDerivAt (g t) (V x*f t x+w t x) x

variable {T : ℝ} {f g w : ℝ → ℝ → ℝ}

def UniformStep (T : ℝ) (f w : ℝ → ℝ → ℝ) (ε δ : ℝ) :=
  ∀ a b : ℝ,0≤a → a<b → b≤T → b-a<δ → ∀ x∈I,
    f a x+(b-a)*w b x ≤ f b x+(b-a)*ε

theorem Strip.uniform (m : Strip T f g w) {ε : ℝ} (hε : 0<ε) :
    ∃ δ : ℝ,0<δ ∧ UniformStep T f w ε δ := by
  obtain ⟨δ,hδ,H⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous m.ctime) ε hε
  refine ⟨δ,hδ,?_⟩
  intro a b ha hab hb he x hx
  have hsub : Icc a b ⊆ Icc 0 T := Icc_subset_Icc ha hb
  obtain ⟨c,hc,h⟩ := exists_hasDerivAt_eq_slope (fun r => f r x)
    (fun r => w r x) hab (fun r hr => (m.time r (hsub hr) x hx).continuousAt.continuousWithinAt)
    (fun r hr => m.time r (hsub (Ioo_subset_Icc_self hr)) x hx)
  have hclose : dist (b,x) (c,x)<δ := by
    rw [Prod.dist_eq,dist_self,Real.dist_eq,abs_of_pos (sub_pos.mpr hc.2)]
    exact max_lt (by linarith [hc.1]) hδ
  have h' : dist (w b x) (w c x) < ε := H _ ⟨⟨ha.trans hab.le,hb⟩,hx⟩ _
    ⟨hsub (Ioo_subset_Icc_self hc),hx⟩ hclose
  rw [Real.dist_eq] at h'
  have hh := mul_le_mul_of_nonneg_left (abs_lt.mp h').2.le (sub_nonneg.mpr hab.le)
  rw [eq_div_iff (sub_pos.mpr hab).ne'] at h
  linarith

theorem Strip.compare (m : Strip T f g w) {ε δ : ℝ} (hε : 0<ε)
    (H : UniformStep T f w ε δ) {u v d : ℝ → ℝ} {a t : ℝ}
    (s : Step u d v V t) (ha : 0≤a) (ht : 0<t) (hb : a+t≤T)
    (hδ : t<δ) (hv : ∀ x∈I,v x≤f a x+a*ε) :
    ∀ x∈I,u x≤f (a+t) x+(a+t)*ε := by
  have hm : a+t∈Icc 0 T := ⟨by positivity,hb⟩
  have hs := H a (a+t) ha (by linarith) hb (by linarith)
  have h := UV.ExpandedRadialOperator.scalar_barrier_principle (h:=1)
    (fun x => f (a+t) x+(a+t)*ε-u x) (fun x => g (a+t) x-d x)
    (((m.cont _ hm).add continuous_const).sub s.cont).continuousOn
    (by simp only [s.zero,sub_zero];exact add_nonneg (m.zero _ hm) (by positivity))
    (by simp only [s.one,sub_zero];exact add_nonneg (m.one _ hm) (by positivity))
    (fun x hx => (((m.space _ hm x hx).1).add_const _).sub (s.ode x hx).1)
    (fun x hx hn => by
      refine ⟨_,?_,((m.space _ hm x hx).2).sub (s.ode x hx).2⟩
      have hd := sub_neg.mp hn
      have hV : 0≤V x := div_nonneg (by norm_num) (sq_nonneg _)
      have h1 : V x*f (a+t) x ≤ V x*u x := mul_le_mul_of_nonneg_left
        ((le_add_of_nonneg_right (by positivity : 0≤(a+t)*ε)).trans hd.le) hV
      have h2 : t*w (a+t) x < u x-v x := by
        linarith [hv x (Ioo_subset_Icc_self hx),hs x (Ioo_subset_Icc_self hx)]
      have h3 := (lt_inv_mul_iff₀ ht).mpr h2
      linarith only [h1,h3])
  exact fun x hx => sub_nonneg.mp (h x hx)

end UV.NeutralGaussian
