import UV.WilsonRelativeVertices
import UV.WilsonProperSource

/-! Two independent external variations of the finite relative Wilson
source, with one common Taylor parameter for the internal photon field. -/
noncomputable section

namespace UV.WilsonRelative
open Finset
open scoped Classical BigOperators

variable {V : Type*} [Fintype V]

private def kept (S : Finset V) (w : V → ℂ) := ∑ v, if v ∉ S then w v else 0

private theorem onto_indicator {D : Type*} [Fintype D] (f : D → V) :
    (∑ S : Finset V, (-1 : ℂ)^S.card * (if ∀ i, f i ∉ S then 1 else 0)) =
      if Function.Surjective f then 1 else 0 := by
  let g := fun v : V => if ∃ i, f i = v then (0:ℂ) else 1
  have hv (S : Finset V) : (∏ v ∈ S, g v) = if ∀ i, f i ∉ S then 1 else 0 := by
    split_ifs with h
    · apply Finset.prod_eq_one
      intro v hv
      exact if_neg (fun ⟨i,hi⟩ => h i (hi ▸ hv))
    · push_neg at h
      obtain ⟨i,hi⟩ := h
      exact Finset.prod_eq_zero hi (if_pos ⟨i,rfl⟩)
  have h := Finset.prod_sub (fun _ : V => (1:ℂ)) g Finset.univ
  simp only [Finset.prod_const_one,mul_one,Finset.powerset_univ,hv] at h
  rw [←h]
  by_cases hs : Function.Surjective f
  · rw [if_pos hs]
    apply Finset.prod_eq_one
    intro v _
    simp [g,if_pos (hs v)]
  · rw [if_neg hs]
    obtain ⟨v,hv⟩ := not_forall.mp hs
    exact Finset.prod_eq_zero (Finset.mem_univ v) (by simp [g,hv])

private theorem kept_owners {D : Type*} [Fintype D] [DecidableEq D] (w : D → V → ℂ) :
    (∑ S : Finset V, (-1:ℂ)^S.card * ∏ j, kept S (w j)) =
      ∑ f : D → V, if Function.Surjective f then ∏ j,w j (f j) else 0 := by
  simp only [kept,Fintype.prod_sum,Fintype.prod_ite_zero,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro f _
  calc
    _ = (∑ S : Finset V, (-1:ℂ)^S.card * (if ∀ i, f i ∉ S then 1 else 0)) * ∏ j,w j (f j) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro S _
      split_ifs <;> ring
    _ = _ := by rw [onto_indicator f]; split_ifs <;> simp

/-- Exactly p common internal-field marks and two independent external
variations. Onto assignments exclude each polygon's zero-field term. -/
def externalInternalOwners (p : ℕ) (w : V → ℂ) (U : Fin 2 → V → ℂ) :=
  ∑ f : Fin p ⊕ Fin 2 → V, if Function.Surjective f then
    ((∏ i : Fin p, w (f (.inl i))) * ∏ j : Fin 2, U j (f (.inr j))) else 0

private theorem split_owners (p : ℕ) (w : V → ℂ) (U : Fin 2 → V → ℂ) :
    (∑ S : Finset V, (-1:ℂ)^S.card * ((kept S w)^p * ∏ j,kept S (U j))) =
      externalInternalOwners p w U := by
  let F := Sum.elim (fun _ : Fin p => w) U
  have h := kept_owners F
  simpa only [F,Fintype.prod_sum_type,Sum.elim_inl,Sum.elim_inr,Finset.prod_const,
    Finset.card_univ,Fintype.card_fin,externalInternalOwners] using h

private theorem finite_relative_exp (w : V → ℂ) :
    (∏ v, (Complex.exp (w v)-1)) =
      ∑ S : Finset V, (-1:ℂ)^S.card * Complex.exp (kept S w) := by
  rw [Finset.prod_sub (fun v : V => Complex.exp (w v)) (fun _ => 1)]
  simp only [Finset.powerset_univ,Finset.prod_const_one,mul_one,←Complex.exp_sum]
  apply Finset.sum_congr rfl
  intro S _
  simp [kept,Finset.sum_ite,Finset.filter_not,Finset.filter_mem_eq_inter]

open private mixed_exponential from UV.WilsonRelativeVertices

/-- The actual Taylor series after the two external derivatives. Its pth
term retains precisely 1/p!, including p=0. The polygon multiplicity has
its own factorial in exponential_insertions. -/
theorem relative_two_external_taylor (w : V → ℂ) (U : Fin 2 → V → ℂ) (z : ℂ) :
    HasSum (fun p : ℕ => externalInternalOwners p w U * (z^p / p.factorial))
      (wilsonModeVariation (List.ofFn (fun i : Fin 2 => i))
        (fun t => ∏ v, (Complex.exp (z*w v + ∑ i, t i * U i v)-1)) 0) := by
  have expr (t : Fin 2 → ℂ) : (∏ v, (Complex.exp (z*w v + ∑ i, t i * U i v)-1)) =
      ∑ S : Finset V, ((-1:ℂ)^S.card * Complex.exp (z*kept S w)) *
        Complex.exp (∑ j,t j*kept S (U j)) := by
    rw [finite_relative_exp]
    apply Finset.sum_congr rfl
    intro S _
    have e : kept S (fun v => z*w v + ∑ i,t i*U i v) = z*kept S w + ∑ j,t j*kept S (U j) := by
      unfold kept
      simp only [Finset.sum_ite,Finset.sum_const_zero,add_zero,Finset.sum_add_distrib,Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
    rw [e,Complex.exp_add,mul_assoc]
  simp_rw [expr]
  have h := mixed_exponential (Finset.univ : Finset (Finset V))
    (fun S => (-1:ℂ)^S.card * Complex.exp (z*kept S w)) (fun S j => kept S (U j))
    (List.ofFn (fun i : Fin 2 => i)) 0
  simp only [List.map_ofFn,List.prod_ofFn,Function.comp_apply,Pi.zero_apply,zero_mul,Finset.sum_const_zero,
    Complex.exp_zero,mul_one] at h
  rw [h]
  have H (S : Finset V) := (NormedSpace.expSeries_div_hasSum_exp ℂ (z * kept S w)).mul_left
    ((∏ j,kept S (U j)) * (-1:ℂ)^S.card)
  simp only [←Complex.exp_eq_exp_ℂ,mul_assoc] at H
  apply (hasSum_sum (s := Finset.univ) (fun S _ => H S)).congr_fun
  intro p
  rw [←split_owners,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro S _
  simp only [mul_pow]
  ring

theorem externalInternalOwners_phase (p : ℕ) (w : V → ℂ) (U : Fin 2 → V → ℂ) :
    externalInternalOwners p (fun v => Complex.I*w v) (fun j v => Complex.I*U j v) =
      Complex.I^(p+2) * externalInternalOwners p w U := by
  simp only [externalInternalOwners,Finset.mul_sum,Finset.prod_mul_distrib,Finset.prod_const,
    Finset.card_univ,Fintype.card_fin]
  apply Finset.sum_congr rfl
  intro f _
  split_ifs <;> simp [pow_add]
  ring

/-- Insert two independent Fourier probes into actual Wilson polygons.
The internal test field has arbitrary finite Fourier support. All complex
Wick contractions act only on the p internal factors in this series. -/
theorem polygon_two_external_taylor {k : ℕ} (N : V → ℕ) (d : (v : V) → Fin (N v) → OSFourSpace)
    (u : Fin (k+2) → SectorPlane.UnitVector OSFourSpace) (q : Fin (k+2) → OSFourSpace)
    (h : Fin k → ℂ) (z : ℂ) :
    let M := fun v i => wilsonFiniteMark (d v) (u i) (q i)
    let w := fun v => ∑ i : Fin k,h i*M v (finSumFinEquiv (.inl i))
    let U := fun (j : Fin 2) v => M v (finSumFinEquiv (.inr j))
    HasSum (fun p : ℕ => (Complex.I^(p+2) * externalInternalOwners p w U) * (z^p / p.factorial))
      (wilsonModeVariation (List.ofFn (fun i : Fin 2 => i))
        (fun t => ∏ v,(wilsonFourierLinks 0 (d v) u q ((Sum.elim (fun i => z*h i) t) ∘ finSumFinEquiv.symm)-1)) 0) := by
  intro M w U
  have he (v : V) (t : Fin 2 → ℂ) : wilsonFourierLinks 0 (d v) u q
      (Sum.elim (fun i => z*h i) t ∘ finSumFinEquiv.symm) =
      Complex.exp (z*(Complex.I*w v) + ∑ j,t j*(Complex.I*U j v)) := by
    rw [wilson_fourier_links_factor]
    have hf (j : Fin (N v)) : wilsonLinkPhase (0:WilsonContinuousConnection)
        (wilsonFiniteStart (d v) j) (d v j) = 1 := by simp [wilsonLinkPhase,wilsonLineIntegral]
    simp only [hf,Finset.prod_const_one,one_mul]
    apply congrArg Complex.exp
    change Complex.I * (∑ i : Fin (k+2), (Sum.elim (fun i => z*h i) t ∘ finSumFinEquiv.symm) i * M v i) = _
    rw [←Equiv.sum_comp finSumFinEquiv (fun i : Fin (k+2) => (Sum.elim (fun i => z*h i) t ∘ finSumFinEquiv.symm) i * M v i),
      Fintype.sum_sum_type]
    simp only [Function.comp_apply,Equiv.symm_apply_apply,Sum.elim_inl,Sum.elim_inr,w,U,mul_add,
      Finset.mul_sum,mul_assoc,mul_left_comm]
  simp_rw [he]
  simpa only [externalInternalOwners_phase] using
    relative_two_external_taylor (fun v => Complex.I*w v) (fun j v => Complex.I*U j v) z

/-- The relative-source sign and ordered-polygon factorial combine with
the actual two-probe Taylor factor to give the registered proper weight. -/
theorem proper_taylor_multiplier {p : ℕ} (x : WilsonWickChoice p) :
    ((-1:ℂ)^(x.1.1.val+1)/(x.1.1.val+1).factorial) *
      (Complex.I^(p+2)/p.factorial) = UV.WilsonReplica.properWeight x := by
  unfold UV.WilsonReplica.properWeight
  ring

end UV.WilsonRelative
