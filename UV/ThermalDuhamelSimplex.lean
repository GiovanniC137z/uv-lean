import UV.ThermalPairForm
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! Fixed-order Euclidean time integration in the gaps between successive
insertions. The final heat interval carries no short-time insertion cost. -/

noncomputable section

namespace UV.ThermalPair.Duhamel
open Real Set MeasureTheory
open scoped ComplexInnerProductSpace

/-- The first n heat gaps. The remaining gap is β minus their sum. -/
def simplex (n : ℕ) (β : ℝ) : Set (Fin n → ℝ) :=
  {t | (∀ i, 0<t i) ∧ ∑ i, t i < β}

theorem simplex_measurable (n : ℕ) (β : ℝ) : MeasurableSet (simplex n β) := by
  change MeasurableSet ({t : Fin n → ℝ | ∀ i, 0<t i} ∩ {t : Fin n → ℝ | (∑ i, t i)<β})
  apply MeasurableSet.inter
  · simpa only [setOf_forall] using MeasurableSet.iInter (fun i : Fin n =>
      (measurableSet_lt measurable_const (measurable_pi_apply i) : MeasurableSet {t : Fin n → ℝ | 0<t i}))
  · exact measurableSet_lt (by fun_prop) measurable_const

def gaps {n : ℕ} (β : ℝ) (t : Fin n → ℝ) : Fin (n+1) → ℝ :=
  Fin.snoc t (β-∑ i, t i)

theorem longest_gap {n : ℕ} {β : ℝ} {t : Fin n → ℝ} (ht : t∈simplex n β) :
    (∀ j, 0<gaps β t j) ∧ ∃ j, β/(n+1) ≤ gaps β t j := by
  have sum : ∑ j, gaps β t j=β := by
    rw [Fin.sum_univ_castSucc]; simp [gaps]
  constructor
  · exact fun j => Fin.lastCases (by simpa [gaps] using sub_pos.mpr ht.2)
      (fun i => by simpa [gaps] using ht.1 i) j
  · by_contra! h
    have lt := Finset.sum_lt_sum_of_nonempty (s := (Finset.univ : Finset (Fin (n+1))))
      Finset.univ_nonempty (fun i _ => h i)
    rw [sum,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at lt
    push_cast at lt
    have hn : (0:ℝ)<n+1 := by positivity
    field_simp at lt
    linarith

/-- Cost of a single regularized insertion, allowing at least half its gap. -/
def short (t : ℝ) : ℝ := 1+(Real.sqrt (t/2))⁻¹

theorem short_integrable {β : ℝ} (hβ : 0<β) : IntegrableOn short (Ioo 0 β) := by
  have h := (intervalIntegral.integrableOn_Ioo_rpow_iff hβ).mpr (show (-1:ℝ)< -(1/2:ℝ) by norm_num)
  have q : EqOn (fun t : ℝ => 1 + sqrt 2 * t ^ (-(1/2):ℝ)) short (Ioo 0 β) := by
    intro t ht
    dsimp only
    rw [short,sqrt_div ht.1.le,inv_div,Real.rpow_neg ht.1.le,←Real.sqrt_eq_rpow,div_eq_mul_inv]
  have hconst : IntegrableOn (fun _ : ℝ => (1:ℝ)) (Ioo 0 β) := integrableOn_const measure_Ioo_lt_top.ne
  exact IntegrableOn.congr_fun (hconst.add (h.const_mul (sqrt 2))) q measurableSet_Ioo

/-- All short intervals integrate simultaneously in the physical gap simplex. -/
theorem simplex_short_integrable (n : ℕ) {β : ℝ} (hβ : 0<β) :
    IntegrableOn (fun t : Fin n → ℝ => ∏ i, short (t i)) (simplex n β) := by
  let f := (Ioo 0 β).indicator short
  have hi : Integrable f := (integrable_indicator_iff measurableSet_Ioo).mpr (short_integrable hβ)
  have hp : Integrable (fun t : Fin n → ℝ => ∏ i, f (t i)) := Integrable.fintype_prod (fun _ => hi)
  apply hp.integrableOn.congr_fun _ (simplex_measurable n β)
  intro t ht
  apply Finset.prod_congr rfl
  intro i _
  have su := Finset.single_le_sum (f:=t) (fun j _ => (ht.1 j).le) (Finset.mem_univ i)
  exact indicator_of_mem (s := Ioo 0 β) ⟨ht.1 i,su.trans_lt ht.2⟩ _

end UV.ThermalPair.Duhamel
