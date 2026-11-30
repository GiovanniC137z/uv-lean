import UV.ThermalPairOscillator
import Mathlib.Analysis.SpecificLimits.Normed

/-! Exact thermal normal-ordered ladder moments of one free photon mode. -/

noncomputable section
namespace UV.ThermalPair.Oscillator
open Real

variable {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℂ M]

/-- The balanced ladder word has the descending factorial as its
diagonal on every occupation of the full algebraic core. -/
theorem balanced_ladder_apply (p : ℕ) (v : Core M) (n : ℕ) :
    (((raise : Module.End ℂ (Core M))^p) (((lower : Module.End ℂ (Core M))^p) v)) n =
      (n.descFactorial p:ℂ) • v n := by
  induction p generalizing v n with
  | zero => simp
  | succ p ih =>
    rw [pow_succ' (raise : Module.End ℂ (Core M)), pow_succ (lower : Module.End ℂ (Core M)),
      Module.End.mul_apply,Module.End.mul_apply]
    cases n with
    | zero => simp
    | succ n =>
      have hsq : rootN (n+1)*rootN (n+1)=((n+1:ℕ):ℂ) := by
        unfold rootN
        rw [←Complex.ofReal_mul,Real.mul_self_sqrt (Nat.cast_nonneg _),Complex.ofReal_natCast]
      simp only [raise_succ,ih,lower_apply,smul_smul,Nat.succ_descFactorial_succ,Nat.cast_mul]
      congr 1
      calc
        _ = (rootN (n+1)*rootN (n+1))*((n.descFactorial p):ℂ) := by ring
        _ = _ := by rw [hsq]

private theorem lower_power_zero (p : ℕ) (v : Core M) (n : ℕ) (h : v (n+p)=0) :
    (((lower : Module.End ℂ (Core M))^p) v) n=0 := by
  induction p generalizing n with
  | zero => simpa using h
  | succ p ih =>
    rw [pow_succ' (lower : Module.End ℂ (Core M)),Module.End.mul_apply,lower_apply,
      ih (n+1) (by simpa only [Nat.add_assoc,add_comm 1 p] using h),smul_zero]

private theorem raise_power_zero (p : ℕ) (v : Core M) (n : ℕ) (h : n<p ∨ v (n-p)=0) :
    (((raise : Module.End ℂ (Core M))^p) v) n=0 := by
  induction p generalizing n with
  | zero => simpa using h
  | succ p ih =>
    rw [pow_succ' (raise : Module.End ℂ (Core M)),Module.End.mul_apply]
    cases n with
    | zero => exact raise_zero _
    | succ n =>
      rw [raise_succ,ih n ?_,smul_zero]
      exact h.elim (fun hn => Or.inl (by omega)) (fun eq => Or.inr (by simpa only [Nat.succ_sub_succ_eq_sub] using eq))

/-- Unequal creation and annihilation counts give a zero number-state
diagonal throughout the whole oscillator basis. -/
theorem unbalanced_ladder_diagonal {p j : ℕ} (h : p≠j) (n : ℕ) :
    (((raise : Module.End ℂ (Core ℂ))^p) (((lower : Module.End ℂ (Core ℂ))^j) (Finsupp.single n 1))) n=0 := by
  apply raise_power_zero
  by_cases hn : n<p
  · exact Or.inl hn
  · apply Or.inr
    apply lower_power_zero
    exact Finsupp.single_eq_of_ne (by omega)

theorem geometric_factorial_moment {q : ℝ} (hq : 0≤q) (hq₁ : q<1) (p : ℕ) :
    HasSum (fun n : ℕ => (1-q)*q^n*(n.descFactorial p:ℝ))
      ((p.factorial:ℝ)*(q/(1-q))^p) := by
  have hr : ‖q‖<1 := (Real.norm_of_nonneg hq).symm ▸ hq₁
  let f (n : ℕ) := (1-q)*q^n*(n.descFactorial p:ℝ)
  let c := (1-q)*q^p*(p.factorial:ℝ)
  have e (n : ℕ) : f (n+p) = c*((n+p).choose p*q^n) := by
    dsimp only [f,c]
    rw [Nat.descFactorial_eq_factorial_mul_choose,Nat.cast_mul,pow_add]
    ring
  have ht : Summable (fun n => f (n+p)) :=
    ((summable_choose_mul_geometric_of_norm_lt_one p hr).mul_left c).congr (fun n => (e n).symm)
  have hs : Summable f := (summable_nat_add_iff p).1 ht
  have zero : ∑ n ∈ Finset.range p, f n=0 := by
    apply Finset.sum_eq_zero
    intro n hn
    simp [f,Nat.descFactorial_of_lt (Finset.mem_range.1 hn)]
  have formula := hs.sum_add_tsum_nat_add p
  rw [zero,zero_add] at formula
  have eq : (∑' n,f n)=(p.factorial:ℝ)*(q/(1-q))^p := by
    rw [←formula]
    simp_rw [e,tsum_mul_left,tsum_choose_mul_geometric_of_norm_lt_one p hr]
    dsimp only [c]
    rw [div_pow,pow_succ]
    have nz : 1-q≠0 := (sub_pos.mpr hq₁).ne'
    field_simp [nz]
  exact eq ▸ hs.hasSum

/-- The physical Bose occupation trace of every balanced normal-ordered
word, normalized by the same positive-temperature partition function. -/
theorem thermal_balanced_ladder_moment {β k : ℝ} (hβ : 0<β) (hk : 0<k) (p : ℕ) :
    let q := exp (-β*k)
    HasSum (fun n : ℕ => ((1-q)*q^n:ℝ) •
      (((raise : Module.End ℂ (Core ℂ))^p) (((lower : Module.End ℂ (Core ℂ))^p) (Finsupp.single n 1))) n)
      (((p.factorial:ℝ)*(q/(1-q))^p:ℝ):ℂ) := by
  intro q
  have hq : 0≤q := (exp_pos _).le
  have hq₁ : q<1 := exp_lt_one_iff.mpr (by nlinarith [mul_pos hβ hk])
  have h := Complex.ofRealCLM.hasSum (geometric_factorial_moment hq hq₁ p)
  apply h.congr_fun
  intro n
  rw [balanced_ladder_apply,Finsupp.single_eq_same]
  simp [Complex.ofReal_mul]

/-- The complete single-mode normal-ordered thermal moments have
exactly the balanced Bose Wick factor, including at order zero. -/
theorem thermal_normal_ordered_ladder_moment {β k : ℝ} (hβ : 0<β) (hk : 0<k) (p j : ℕ) :
    let q := exp (-β*k)
    HasSum (fun n : ℕ => ((1-q)*q^n:ℝ) •
      (((raise : Module.End ℂ (Core ℂ))^p) (((lower : Module.End ℂ (Core ℂ))^j) (Finsupp.single n 1))) n)
      (if p=j then (((p.factorial:ℝ)*(q/(1-q))^p:ℝ):ℂ) else 0) := by
  intro q
  by_cases h : p=j
  · subst j
    simpa only [if_pos rfl] using thermal_balanced_ladder_moment hβ hk p
  · simp only [if_neg h]
    refine (hasSum_zero : HasSum (fun _ : ℕ => (0:ℂ)) 0).congr_fun ?_
    intro n
    rw [unbalanced_ladder_diagonal h n,smul_zero]

end UV.ThermalPair.Oscillator
