import UV.ThermalPairForm
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! Nuclear decompositions of finite Duhamel words in the full spectral
Hilbert space. The cost is the sum of the individual rank-one trace norms. -/

noncomputable section
namespace UV.ThermalPair.Duhamel
open Real
open scoped ComplexInnerProductSpace
variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

abbrev Op (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] := H →L[ℂ] H

/-- A concrete nuclear decomposition and an upper bound for its cost. -/
def NuclearCost (ι : Type*) (T : Op H) (K : ℝ) : Prop :=
  ∃ u v : ι → H,
    Summable (fun i => ‖u i‖*‖v i‖) ∧ (∑' i, ‖u i‖*‖v i‖) ≤ K ∧
    HasSum (fun i => (innerSL ℂ (u i)).smulRight (v i)) T

omit [CompleteSpace H] in
theorem NuclearCost.mono {T : Op H} {K C : ℝ} (h : NuclearCost ι T K) (hc : K≤C) :
    NuclearCost ι T C := by
  obtain ⟨u,v,hs,hk,ht⟩ := h
  exact ⟨u,v,hs,hk.trans hc,ht⟩

/-- Extract the absolute heat trace as an actual nuclear decomposition in
operator norm. The diagonal heat relation is checked on a complete basis. -/
theorem heat_nuclear (b : HilbertBasis ι ℂ H) (Q : Op H) (E : ι → ℝ) (τ : ℝ)
    (diag : ∀ i, Q (b i)=(exp (-τ*E i):ℂ) • b i)
    (hs : Summable (fun i => exp (-τ*E i))) :
    NuclearCost ι Q (∑' i, exp (-τ*E i)) := by
  let u := fun i => b i
  let v := fun i => Q (b i)
  let R := fun i => (innerSL ℂ (u i)).smulRight (v i)
  have cost (i : ι) : ‖u i‖*‖v i‖=exp (-τ*E i) := by
    dsimp only [u,v]
    rw [diag,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (exp_pos _),
      b.orthonormal.norm_eq_one,one_mul,mul_one]
  have hcost : Summable (fun i => ‖u i‖*‖v i‖) := hs.congr (fun i => (cost i).symm)
  have sr : Summable R := hcost.of_norm_bounded (fun i => by simp [R,ContinuousLinearMap.norm_smulRight_apply])
  refine ⟨u,v,hcost,(tsum_congr cost).le,?_⟩
  suffices he : (∑' i, R i)=Q from he ▸ sr.hasSum
  ext x
  have hl := (ContinuousLinearMap.apply ℂ H x).hasSum sr.hasSum
  apply hl.unique
  convert (b.hasSum_repr x).mapL Q using 1
  funext i
  simp [u,v,R,b.repr_apply_apply]

/-- Multiplication on either side by bounded operators preserves the
nuclear expansion with an explicit product bound. -/
theorem NuclearCost.sandwich {T : Op H} {K : ℝ} (h : NuclearCost ι T K) (L R : Op H) :
    NuclearCost ι (L * T * R) (‖L‖*K*‖R‖) := by
  obtain ⟨u,v,hs,hk,ht⟩ := h
  let U := fun i => R.adjoint (u i)
  let V := fun i => L (v i)
  let A := fun i => (innerSL ℂ (U i)).smulRight (V i)
  have hnorm (i) : ‖U i‖*‖V i‖ ≤ (‖L‖*‖R‖)*(‖u i‖*‖v i‖) := by
    have hR := R.adjoint.le_opNorm (u i)
    rw [ContinuousLinearMap.adjoint.norm_map] at hR
    exact (mul_le_mul hR (L.le_opNorm _) (norm_nonneg _) (by positivity)).trans_eq (by ring)
  have sm := hs.mul_left (‖L‖*‖R‖)
  have sn := sm.of_nonneg_of_le (fun i => mul_nonneg (norm_nonneg (U i)) (norm_nonneg (V i))) hnorm
  have sa : Summable A := sn.of_norm_bounded (fun i => by simp [A,ContinuousLinearMap.norm_smulRight_apply])
  refine ⟨U,V,sn,?_,?_⟩
  · refine (sn.tsum_le_tsum hnorm sm).trans ?_
    rw [tsum_mul_left]
    exact (mul_le_mul_of_nonneg_left hk (by positivity)).trans_eq (by ring)
  · suffices he : (∑' i, A i) = L*T*R from he ▸ sa.hasSum
    ext x
    apply ((ContinuousLinearMap.apply ℂ H x).hasSum sa.hasSum).unique
    have h0 := ((ContinuousLinearMap.apply ℂ H (R x)).hasSum ht).mapL L
    convert h0 using 1
    funext i
    simp [A,U,V,ContinuousLinearMap.adjoint_inner_left]


/-- The factors are ordered by insertion time. Multiplication is operator composition. -/
def word : {n : ℕ} → (Fin n → Op H) → Op H
  | 0, _ => 1
  | _+1, F => F 0 * word (fun j => F j.succ)

variable [Nontrivial H]

private theorem word_norm : ∀ {n : ℕ} (F : Fin n → Op H) (w : Fin n → ℝ)
    (_bound : ∀ j, ‖F j‖≤w j), ‖word F‖≤∏ j, w j := by
  intro n
  induction n with
  | zero => intro F w _; simp [word]
  | succ n ih =>
    intro F w bound
    rw [Fin.prod_univ_succ]
    exact (norm_mul_le _ _).trans (mul_le_mul (bound 0)
      (ih _ _ (fun j => bound j.succ)) (norm_nonneg _) ((norm_nonneg _).trans (bound 0)))

/-- Placing one nuclear heat block anywhere in a noncommutative word is
enough. All remaining costs are ordinary operator norms. -/
theorem word_nuclear {Z : ℝ} (hz : 0≤Z) : ∀ {n : ℕ} (F : Fin n → Op H)
    (w : Fin n → ℝ) (j : Fin n) (_wpos : ∀ i, 0≤w i)
    (_bound : ∀ i, i≠j → ‖F i‖≤w i) (_cut : NuclearCost ι (F j) (Z*w j)),
    NuclearCost ι (word F) (Z*∏ i, w i) := by
  intro n
  induction n with
  | zero => intro F w j; exact Fin.elim0 j
  | succ n ih =>
    intro F w j wp bound cut
    rw [Fin.prod_univ_succ]
    refine Fin.cases ?_ (fun k => ?_) j cut bound
    · intro cut bound
      have htail := word_norm (fun i => F i.succ) (fun i => w i.succ)
        (fun i => bound i.succ (Fin.succ_ne_zero _))
      have h := cut.sandwich (1 : Op H) (word (fun i => F i.succ))
      simp only [one_mul,norm_one] at h
      apply h.mono
      exact (mul_le_mul_of_nonneg_left htail (mul_nonneg hz (wp 0))).trans_eq (by ring)
    · intro cut bound
      have h := (ih _ _ k (fun i => wp i.succ)
        (fun i hi => bound i.succ (fun eq => hi (Fin.succ_injective _ eq))) cut).sandwich (F 0) 1
      simp only [mul_one,norm_one] at h
      apply h.mono
      exact (mul_le_mul_of_nonneg_right (bound 0 (Fin.succ_ne_zero _).symm)
        (mul_nonneg hz (Finset.prod_nonneg (fun i _ => wp i.succ)))).trans_eq (by ring)

end UV.ThermalPair.Duhamel
