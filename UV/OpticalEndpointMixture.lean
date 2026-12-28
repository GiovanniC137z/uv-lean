import UV.OpticalEndpointPaired

/-! Mixtures of products of one endpoint per line on one side of the Fourier estimate. A common variable may carry arbitrarily many marks. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open Real

set_option maxHeartbeats 1600000

namespace Product

variable {X : Type} [MeasurableSpace X] {μ : Measure X} {n : ℕ}

structure Mix (X : Type) [MeasurableSpace X] (n : ℕ) where
  sample : Type
  [ms : MeasurableSpace sample]
  ρ : Measure sample
  [sf : SFinite ρ]
  w : sample → ℝ≥0∞
  u : sample → Modes X n → ℝ≥0∞
  wm : Measurable w
  um : Measurable (Function.uncurry u)

attribute [instance] Mix.ms Mix.sf

namespace Mix

def eval (A : Mix X n) (z : Modes X n) := ∫⁻ x,A.u x z ∂A.ρ

theorem eval_m (A : Mix X n) : Measurable A.eval := A.um.lintegral_prod_left'

def certified (A : Mix X n) (μ : Measure X) (R : ℝ≥0∞) (l : List (Fin n)) (K : ℝ≥0∞) :=
  (∫⁻ x,A.w x ∂A.ρ) ≤ K ∧
  (∀ᵐ x ∂A.ρ,∃ d : Fin n→X→ℝ≥0∞,
    (∀ i∈l,Measurable (d i) ∧ (∫⁻ u,d i u ∂μ)≤R) ∧
    ∀ z,A.u x z=A.w x*factors l d z)

theorem combine {l k : List (Fin n)} (hj : (l++k).Nodup)
    {R : ℝ≥0∞} {d e : Fin n→X→ℝ≥0∞}
    (hd : ∀ i∈l,Measurable (d i) ∧ (∫⁻ u,d i u ∂μ)≤R)
    (he : ∀ i∈k,Measurable (e i) ∧ (∫⁻ u,e i u ∂μ)≤R) :
    ∃ f : Fin n→X→ℝ≥0∞, (∀ i∈l++k,Measurable (f i) ∧ (∫⁻ u,f i u ∂μ)≤R) ∧
      ∀ z,factors (l++k) f z=factors l d z*factors k e z := by
  let f (i : Fin n) := if i∈l then d i else e i
  have a (i) (hi : i∈l) : f i=d i := if_pos hi
  have b (i) (hi : i∈k) : f i=e i :=
    if_neg fun g=>(List.nodup_append.mp hj).2.2 i g i hi rfl
  refine ⟨f,?_,fun z=>?_⟩
  · intro i h
    rcases List.mem_append.mp h with p|p
    · rw [a _ p]
      exact hd _ p
    · rw [b _ p]
      exact he _ p
  · rw [factors_append,factors_agree _ a,factors_agree _ b]

def pair (A B : Mix X n) : Mix X n where
  sample := A.sample × B.sample
  ρ := A.ρ.prod B.ρ
  w x := A.w x.1*B.w x.2
  u x z := A.u x.1 z*B.u x.2 z
  wm := (A.wm.comp measurable_fst).mul (B.wm.comp measurable_snd)
  um := (A.um.comp (measurable_fst.fst.prodMk measurable_snd)).mul
    (B.um.comp (measurable_fst.snd.prodMk measurable_snd))

theorem eval_pair (A B : Mix X n) (z : Modes X n) :
    (A.pair B).eval z=A.eval z*B.eval z :=
  lintegral_prod_mul (A.um.comp (measurable_prodMk_right (y:=z))).aemeasurable
    (B.um.comp (measurable_prodMk_right (y:=z))).aemeasurable

variable {A B : Mix X n} {l k : List (Fin n)} {R K H : ℝ≥0∞}

theorem certified.pair (a : A.certified μ R l K) (b : B.certified μ R k H) (h : (l++k).Nodup) :
    (A.pair B).certified μ R (l++k) (K*H) := by
  refine ⟨(lintegral_prod_mul A.wm.aemeasurable B.wm.aemeasurable).trans_le
    (mul_le_mul' a.1 b.1),?_⟩
  change ∀ᵐ x ∂A.ρ.prod B.ρ, _
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae a.2,Measure.quasiMeasurePreserving_snd.ae b.2]
    with x hx hy
  obtain ⟨d,hd,ad⟩ := hx
  obtain ⟨e,he,be⟩ := hy
  obtain ⟨f,hf,u⟩ := combine h hd he
  refine ⟨f,hf,fun z=>?_⟩
  change A.u x.1 z*B.u x.2 z=A.w x.1*B.w x.2*_
  rw [ad,be,u,mul_mul_mul_comm]

theorem certified.finish [SigmaFinite μ] (a : A.certified μ R l K) (h : exactList l) :
    (∫⁻ z,A.eval z ∂tuples μ n)≤K*R^n := by
  change (∫⁻ z,∫⁻ x,Function.uncurry A.u (x,z) ∂A.ρ ∂tuples μ n)≤K*R^n
  rw [←lintegral_prod_symm _ A.um.aemeasurable,lintegral_prod _ A.um.aemeasurable]
  dsimp only [Function.uncurry]
  refine le_trans ?_ (mul_le_mul' a.1 (le_refl (R^n)))
  rw [←lintegral_mul_const _ A.wm]
  apply lintegral_mono_ae
  filter_upwards [a.2] with x hx
  obtain ⟨d,u,p⟩ := hx
  have c (i : Fin n) : i∈l := (List.Perm.mem_iff h).mpr (List.mem_ofFn.mpr ⟨i,rfl⟩)
  simp_rw [p,factors_full h]
  rw [lintegral_const_mul _ (factors_m d (fun i=>(u i (c i)).1)),
    independent μ d (fun i=>(u i (c i)).1)]
  apply mul_le_mul' le_rfl
  simpa using Finset.prod_le_prod' (s:=Finset.univ) (fun i _=>(u i (c i)).2)

end Mix

end Product

end UV.OpticalMoment
