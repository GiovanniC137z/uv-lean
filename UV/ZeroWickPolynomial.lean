import UV.ZeroWickWords
import UV.HeatLinkSourceMatrix

/-! Closure of finite word expansions under electric coefficient
extraction, charged multiplication and signed peripheral permutations. -/

noncomputable section
open Polynomial Matrix UV.HeatLinkMarks UV.HeatLinkMarks.ElectricOrders
namespace UV.HeatLinkMaxwell

variable {I : Type} {F : I → Sample → ℂ} {f g : Sample → ℂ[X]}

def JetExpansion (F : I → Sample → ℂ) (p : Sample → ℂ[X]) :=
  ∀ n, Expansion F (fun ω => (p ω).coeff n)

theorem jet_constant (F : I → Sample → ℂ) (p : ℂ[X]) : JetExpansion F (fun _ => p) :=
  fun n => expansion_constant F (p.coeff n)

theorem jet_monomial {h : Sample → ℂ} (hh : Expansion F h) (k : ℕ) :
    JetExpansion F (fun ω => monomial k (h ω)) := by
  intro n
  by_cases hkn : k = n
  · simp only [coeff_monomial,hkn,if_true]
    exact hh
  · simp only [coeff_monomial,if_neg hkn]
    exact expansion_constant F 0

theorem jet_product (hf : JetExpansion F f) (hg : JetExpansion F g) :
    JetExpansion F (fun ω => f ω * g ω) := by
  intro n
  simp only [coeff_mul]
  exact expansion_sum _ (fun x _ => expansion_mul (hf x.1) (hg x.2))

theorem jet_negative (hf : JetExpansion F f) :
    JetExpansion F (fun ω => -f ω) := by
  simpa only [neg_one_mul] using jet_product (jet_constant F (-1)) hf

theorem jet_sum {J : Type} (S : Finset J) {u : J → Sample → ℂ[X]}
    (h : ∀ j ∈ S, JetExpansion F (u j)) :
    JetExpansion F (fun ω => ∑ j ∈ S, u j ω) := by
  intro n
  simp only [Polynomial.finset_sum_coeff]
  exact expansion_sum _ fun i hi => h i hi n

theorem jet_prod {J : Type} (S : Finset J) {u : J → Sample → ℂ[X]}
    (h : ∀ j ∈ S, JetExpansion F (u j)) :
    JetExpansion F (fun ω => ∏ j ∈ S, u j ω) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using jet_constant F 1
  | @insert j S hj ih =>
    simp only [Finset.prod_insert hj]
    exact jet_product (h j (Finset.mem_insert_self ..))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

variable {J E : Type} [Fintype J] [DecidableEq J] [Fintype E] [DecidableEq E]

omit [DecidableEq J] in
theorem jet_matrix (B : Matrix J J ℂ[X]) {A : Sample → Matrix J J ℂ[X]}
    (h : ∀ i j, JetExpansion F (fun ω => A ω i j)) (i j : J) :
    JetExpansion F (fun ω => (B * A ω) i j) := by
  simp only [Matrix.mul_apply]
  exact jet_sum _ (fun k _ => jet_product (jet_constant F (B i k)) (h k j))

omit [DecidableEq J] in
theorem jet_words {A : Sample → Matrix J J ℂ[X]} (h : ∀ i j, JetExpansion F (fun ω => A ω i j))
    (U : Matrix E J ℂ[X]) (V : Matrix J E ℂ[X]) (k : ℕ) :
    JetExpansion F (fun ω => words (A ω) U V k) := by
  unfold words
  apply jet_sum
  intro p _
  apply jet_product
  · apply jet_product (jet_constant F _)
    apply jet_sum
    intro q _
    apply jet_sum
    intro τ _
    apply jet_product (jet_constant F _)
    exact jet_prod _ fun i _ => h _ _
  · apply jet_sum
    intro σ _
    apply jet_product (jet_constant F _)
    apply jet_sum
    intro len _
    apply jet_prod
    intro i _
    apply jet_sum
    intro q _
    apply jet_product _ (jet_constant F _)
    apply jet_product (jet_constant F _)
    apply jet_prod
    intro r _
    exact jet_negative (h _ _)

end UV.HeatLinkMaxwell