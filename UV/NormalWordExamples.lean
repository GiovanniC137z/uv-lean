import UV.NormalWordBoxes

/-! Two opposite shifts and four alternating shifts in an exceptional
angular sector. The block inequalities are also necessary at equality. -/

noncomputable section
open MeasureTheory Set Finset
namespace UV.NormalWord

theorem two_shift_block_integral (P : ℝ) :
    IntegrableOn (blockDensity (fun _ : Fin 1 => 1+(P-16)/3) (fun _ : Fin 1 => (0:Fin 1)) (fun _ => 0))
      (Set.pi Set.univ (fun _ => Ici (1:ℝ))) ↔ P < 10 := by
  rw [block_integral_iff]
  constructor
  · intro h
    have H := h Finset.univ univ_nonempty
    simp [cutExponent] at H
    linarith
  · intro hp S hS
    have heq : S = Finset.univ := by
      ext b
      obtain ⟨i,hi⟩ := hS
      exact ⟨fun _ => Finset.mem_univ b, fun _ => Subsingleton.elim i b ▸ hi⟩
    rw [heq]
    simp [cutExponent]
    linarith

/-- Each of two neutral intervals joins the two different paired blocks. -/
theorem four_shift_block_integral (P₀ P₁ : ℝ) :
    let d := fun b : Fin 2 => if b=0 then 1+(P₀-16)/3 else 1+(P₁-16)/3
    IntegrableOn (blockDensity d (fun _ : Fin 2 => (0:Fin 2)) (fun _ => 1))
      (Set.pi Set.univ (fun _ => Ici (1:ℝ))) ↔ P₀ < 13 ∧ P₁ < 13 ∧ P₀+P₁ < 20 := by
  dsimp only
  rw [block_integral_iff]
  have allsets (S : Finset (Fin 2)) (h : S.Nonempty) :
      S = {0} ∨ S = {1} ∨ S = Finset.univ := by
    by_cases h0 : 0 ∈ S <;> by_cases h1 : 1 ∈ S
    · exact Or.inr (Or.inr (by ext b; fin_cases b <;> simp [h0,h1]))
    · exact Or.inl (by ext b; fin_cases b <;> simp [h0,h1])
    · exact Or.inr (Or.inl (by ext b; fin_cases b <;> simp [h0,h1]))
    · obtain ⟨b,hb⟩ := h
      fin_cases b <;> contradiction
  constructor
  · intro h
    have h0 := h {0} (singleton_nonempty _)
    have h1 := h {1} (singleton_nonempty _)
    have h2 := h Finset.univ univ_nonempty
    norm_num [cutExponent,Fin.sum_univ_two] at h0 h1 h2
    exact ⟨by linarith,by linarith,by linarith⟩
  · rintro ⟨h0,h1,h2⟩ S hs
    rcases allsets S hs with rfl | rfl | rfl <;> norm_num [cutExponent,Fin.sum_univ_two] <;> linarith

end UV.NormalWord
