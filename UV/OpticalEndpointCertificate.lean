import UV.OpticalEndpointMixture

/-! At most one endpoint of each photon per side. Both sides of the estimate may involve the same independent variables, including a split time. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open Real

set_option maxHeartbeats 1600000

namespace Product

variable {X : Type} [MeasurableSpace X] {μ : Measure X} {n : ℕ}
  {R H K : ℝ≥0∞} {l r j k : List (Fin n)} {F G : Modes X n→ℝ≥0∞}

def Bound (μ : Measure X) (R : ℝ≥0∞) (l r : List (Fin n)) (K : ℝ≥0∞)
    (F : Modes X n→ℝ≥0∞) :=
  Measurable F ∧ (l.Nodup → r.Nodup → ∃ A B : Mix X n,
    A.certified μ R l K ∧ B.certified μ R r K ∧ ∀ z,F z^2≤A.eval z*B.eval z)

theorem Bound.mul (f : Bound μ R l r K F) (g : Bound μ R j k H G) :
    Bound μ R (l++j) (r++k) (K*H) (fun z=>F z*G z) := by
  refine ⟨f.1.mul g.1,fun hl hr=>?_⟩
  obtain ⟨A,B,a,b,h⟩ := f.2 (List.nodup_append.mp hl).1 (List.nodup_append.mp hr).1
  obtain ⟨C,D,c,d,u⟩ := g.2 (List.nodup_append.mp hl).2.1 (List.nodup_append.mp hr).2.1
  refine ⟨A.pair C,B.pair D,a.pair c hl,b.pair d hr,fun z=>?_⟩
  rw [mul_pow,Mix.eval_pair,Mix.eval_pair]
  exact (mul_le_mul' (h z) (u z)).trans_eq (by ac_rfl)

theorem Bound.mono (f : Bound μ R l r K F) (g : Measurable G) (u : ∀ z,G z≤F z) (h : K≤H) :
    Bound μ R l r H G := by
  refine ⟨g,fun hl hr=>?_⟩
  obtain ⟨A,B,a,b,c⟩ := f.2 hl hr
  exact ⟨A,B,⟨a.1.trans h,a.2⟩,⟨b.1.trans h,b.2⟩,
    fun z=>(ENNReal.pow_le_pow_left (u z)).trans (c z)⟩

theorem exactList.nd (h : exactList l) : l.Nodup :=
  (List.Perm.nodup_iff h).mpr (List.nodup_ofFn.mpr Function.injective_id)

theorem Bound.finish [SigmaFinite μ] (f : Bound μ R l r K F)
    (p : exactList l) (q : exactList r) :
    (∫⁻ z,F z ∂tuples μ n) ≤ 2*(K*R^n) := by
  obtain ⟨A,B,a,b,u⟩ := f.2 p.nd q.nd
  rw [two_mul]
  refine le_trans (b:=∫⁻ z,A.eval z+B.eval z ∂tuples μ n)
    (lintegral_mono (fun z=>square_control (u z))) ?_
  rw [lintegral_add_left A.eval_m]
  exact add_le_add (a.finish p) (b.finish q)

def bareMix (X : Type) [MeasurableSpace X] (n : ℕ) (K : ℝ≥0∞) : Mix X n where
  sample := Unit
  ρ := Measure.dirac ()
  w _ := K
  u _ _ := K
  wm := measurable_const
  um := measurable_const

theorem bare_certified (μ : Measure X) (R K : ℝ≥0∞) (n : ℕ) :
    (bareMix X n K).certified μ R [] K := by
  constructor
  · simp [bareMix]
  · exact ae_of_all _ fun _=>⟨fun _ _=>0,by simp,fun z=>by simp [bareMix,factors]⟩

theorem simple_bound (μ : Measure X) (R K : ℝ≥0∞) (n : ℕ) :
    Bound μ R ([]:List (Fin n)) [] K (fun _=>K) := by
  have c:=bare_certified μ R K n
  refine ⟨measurable_const,fun _ _=>⟨_,_,c,c,fun z=>?_⟩⟩
  simp [Mix.eval,bareMix,sq]

end Product

end UV.OpticalMoment
