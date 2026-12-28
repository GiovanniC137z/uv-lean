import UV.OpticalEndpointFubini

/-! Two-sided bounds before integrating a shared parameter. The elementary polarization estimate works without any preliminary finiteness assumptions. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open Real

set_option maxHeartbeats 1600000

namespace Product

variable {X : Type} {n : ℕ}

theorem pair_payment {u v a b c d : ℝ≥0∞} (h : u^2≤a*b) (k : v^2≤c*d) :
    u*v≤a*d+b*c := by
  apply square_control
  rw [mul_pow]
  exact (mul_le_mul' h k).trans_eq (by ac_rfl)

theorem integrated_pair [MeasurableSpace X] (μ : Measure X) [SFinite μ] {u a b : X→ℝ≥0∞}
    (m : Measurable u) (p : Measurable a) (q : Measurable b) (h : ∀ x,u x^2≤a x*b x) :
    (∫⁻ x,u x ∂μ)^2 ≤ 2*((∫⁻ x,a x ∂μ)*(∫⁻ x,b x ∂μ)) := by
  rw [sq,←lintegral_prod_mul m.aemeasurable m.aemeasurable]
  calc
    _ ≤ ∫⁻ z,a z.1*b z.2+b z.1*a z.2 ∂μ.prod μ :=
      lintegral_mono fun z=>pair_payment (h z.1) (h z.2)
    _ = _ := by
      have e : Measurable (fun z : X×X=>a z.1*b z.2) := (p.comp measurable_fst).mul (q.comp measurable_snd)
      rw [lintegral_add_left e,
        lintegral_prod_mul p.aemeasurable q.aemeasurable,
        lintegral_prod_mul q.aemeasurable p.aemeasurable,two_mul,mul_comm (∫⁻ x,b x ∂μ)]

abbrev Modes (X : Type) (n : ℕ) := Fin n → X

def factors (l : List (Fin n)) (d : Fin n→X→ℝ≥0∞) (z : Modes X n) :=
  (l.map (fun i=>d i (z i))).prod

def exactList (l : List (Fin n)) : Prop := l.Perm (List.ofFn id)

theorem factors_full {l : List (Fin n)} (h : exactList l) (d : Fin n→X→ℝ≥0∞)
    (z : Modes X n) : factors l d z=∏ i,d i (z i) := by
  rw [factors,(List.Perm.map _ h).prod_eq,List.map_ofFn,List.prod_ofFn]
  rfl

theorem factors_append (l k : List (Fin n)) (d : Fin n→X→ℝ≥0∞) (z : Modes X n) :
    factors (l++k) d z=factors l d z*factors k d z := by simp [factors]

theorem factors_agree (l : List (Fin n)) {d e : Fin n→X→ℝ≥0∞}
    (h : ∀ i∈l,d i=e i) (z : Modes X n) : factors l d z=factors l e z := by
  unfold factors
  congr 1
  exact List.map_congr_left fun i hi=>by rw [h i hi]

end Product

end UV.OpticalMoment
