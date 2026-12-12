import UV.RelativeOrbitContacts
import UV.RelativeOrbitGrading

/-! Per-volume translation-invariant matter coefficients. We integrate
over the continuous orbit base and divide by the number of starting
momenta. Only *differences* of the two traces are ever integrated. -/
noncomputable section
open MeasureTheory Finset Filter
open scoped Topology Classical
namespace UV.SectorPlane.RelativeOrbit
variable {ι : Type} (q : ι → P) (d : ι → ℕ) (a : ι → ℂ)
  (u : ∀ i, Fin (d i) → UnitVector Spatial) (b : ι → Spatial) (p : ∀ i, Fin (d i) → Spatial)
  {m σ C : ℝ} (g : ℝ)

abbrev Terms (ι : Type) (r : ℕ) := (n : Fin r) × (Fin (n.val+1) → ι)
def labels {r : ℕ} (v : Terms ι r) := List.ofFn v.2
theorem length_le {r : ℕ} (v : Terms ι r) : (labels v).length ≤ r := by
  simp only [labels,List.length_ofFn]
  exact v.1.isLt

theorem degree_cutoff (l : List ι) : l.length ≤ grade d l := Nat.le_add_right _ _

def cyclic {r : ℕ} (v : Terms ι r) : ℂ :=
  if grade d (labels v) = r then
    -((-1:ℂ)^(v.1.val+1) * weight a (labels v)) / ((v.1.val:ℂ)+1) else 0

def sectionTerm (m σ : ℝ) {r : ℕ} (v : Terms ι r) (S : Finset P) (x : P) :=
  cyclic d a v * raw q (liftV (contact d u b p g σ)) (onsite d) S m g σ (labels v) x

def loopTerm (m σ : ℝ) {r : ℕ} (v : Terms ι r) (x : P) :=
  if shift q (labels v) = 0 then cyclic d a v * physical q d u b p g m σ (labels v) x else 0

theorem term_bound (hm : 0<m) (hσ : 0<σ) (h : Budget d u b p g σ C)
    {r : ℕ} (v : Terms ι r) :
    Integrable (loopTerm q d a u b p g m σ v) ∧
    (∫ x, ‖loopTerm q d a u b p g m σ v x‖) ≤
      ‖cyclic d a v‖ * |wordBound m g σ C (labels v).length| := by
  obtain ⟨hi,hb⟩ := physical_bound q d u b p g hm hσ h (labels v)
  unfold loopTerm
  by_cases ht : shift q (labels v) = 0
  · simp only [if_pos ht,norm_mul,integral_const_mul]
    exact ⟨hi.const_mul (cyclic d a v),mul_le_mul_of_nonneg_left (hb.trans (le_abs_self _)) (norm_nonneg _)⟩
  · simp only [if_neg ht,norm_zero,integral_zero]
    exact ⟨integrable_zero _ _ _,mul_nonneg (norm_nonneg _) (abs_nonneg _)⟩

theorem term_limit (hm : 0<m) (hσ : 0<σ) (h : Budget d u b p g σ C)
    {r : ℕ} (v : Terms ι r) (S : ℕ → Finset P)
    (hS : ∀ l : List ι, l.length ≤ r →
      Tendsto (fun j => (hits q (S j) l : ℝ) / (S j).card) atTop (𝓝 1)) :
    let A := sectionTerm q d a u b p g m σ v
    (∀ j, Integrable (A (S j))) ∧
      Tendsto (fun j => (∫ x, A (S j) x) / ((S j).card:ℂ)) atTop
        (𝓝 (∫ x, loopTerm q d a u b p g m σ v x)) := by
  intro A
  have hh := density q (insert (liftV (contact d u b p g σ)) m g σ)
    (insert (onsite d) m 0 σ) (labels v) S (hS _ (length_le v))
      (physical_bound q d u b p g hm hσ h (labels v)).1
  refine ⟨fun j => (hh.1 j).const_mul _,?_⟩
  have ht := hh.2.const_mul (cyclic d a v)
  by_cases hs : shift q (labels v) = 0 <;>
    simpa only [A,sectionTerm,raw,loopTerm,hs,ite_true,ite_false,integral_const_mul,
      mul_div_assoc,physical,word,integral_zero,mul_zero] using ht

variable [Fintype ι]
/-- One sequence of actual finite momentum sections works for all
orderings and contacts at the chosen order. The L¹ constant is chosen
before the transfers, offsets, unit polarizations and link momenta. -/
theorem native_relative (hm : 0<m) (hσ : 0<σ) (r : ℕ) :
    ∃ M : ℝ, ∀ (q : ι → P) u b p,
      let A := fun S x => ∑ v : Terms ι r, sectionTerm q d a u b p g m σ v S x
      let T := fun x => ∑ v : Terms ι r, loopTerm q d a u b p g m σ v x
      (∀ v : Terms ι r, Integrable (loopTerm q d a u b p g m σ v)) ∧
      Integrable T ∧ (∫ x, ‖T x‖) ≤ M ∧
      ∃ S : ℕ → Finset P, (∀ j, 0 < (S j).card) ∧ (∀ j, Integrable (A (S j))) ∧
        Tendsto (fun j => (∫ x, A (S j) x) / ((S j).card:ℂ)) atTop (𝓝 (∫ x, T x)) := by
  obtain ⟨C,hC⟩ := budget d g hσ
  refine ⟨∑ v : Terms ι r, ‖cyclic d a v‖ * |wordBound m g σ C (labels v).length|,?_⟩
  intro q u b p A T
  have h := hC u b p
  have ht (v : Terms ι r) := term_bound q d a u b p g hm hσ h v
  have hi : Integrable T := integrable_finset_sum _ fun v _ => (ht v).1
  refine ⟨fun v => (ht v).1,hi,?_,?_⟩
  · have hn := integrable_finset_sum univ fun v _ => (ht v).1.norm
    apply (integral_mono hi.norm hn (fun x => norm_sum_le _ _)).trans
    rw [integral_finset_sum _ (fun v _ => (ht v).1.norm)]
    exact sum_le_sum fun v _ => (ht v).2
  obtain ⟨S,hp,hs⟩ := sections q r
  have hl (v : Terms ι r) := term_limit q d a u b p g hm hσ h v S hs
  refine ⟨S,hp,fun j => integrable_finset_sum _ fun v _ => (hl v).1 j,?_⟩
  have he (j) : (∫ x, A (S j) x) =
      ∑ v : Terms ι r, ∫ x, sectionTerm q d a u b p g m σ v (S j) x :=
    integral_finset_sum _ fun v _ => (hl v).1 j
  unfold T
  rw [integral_finset_sum _ (fun v _ => (ht v).1)]
  simp_rw [he,Finset.sum_div]
  exact tendsto_finset_sum _ fun v _ => (hl v).2
end UV.SectorPlane.RelativeOrbit
