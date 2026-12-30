import UV.VisitNuclearSeries

/-! Uniform control of the logarithm of an ordinary Fredholm pivot.
Every trace, including the first one, occurs. -/
noncomputable section
namespace UV.VisitCycle
open Filter UV.ThermalPair.Duhamel
open scoped ComplexInnerProductSpace Topology
variable {X H K G : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
  {l : Filter X} {o : X}

variable {A : X → Op H} {I : Type*} {r : ℝ}

theorem StrongPair.power (a : StrongPair l o A) (n : ℕ) :
    StrongPair l o (fun x => A x ^ n) := by
  induction n with
  | zero => simp only [pow_zero]; exact .const _
  | succ n ih =>
    simp only [pow_succ]
    exact ih.comp a

omit [CompleteSpace H] in
theorem op_power_bound {T : Op H} (small : ‖T‖ ≤ r) (n : ℕ) : ‖T^n‖ ≤ r^n := by
  induction n with
  | zero =>
    rw [pow_zero,pow_zero]
    exact ContinuousLinearMap.norm_id_le
  | succ n ih =>
    rw [pow_succ,pow_succ]
    exact (norm_mul_le ..).trans (mul_le_mul ih small (norm_nonneg _) ((norm_nonneg _).trans ih))

theorem Dyadic.power (h : Dyadic l o 1 A) (a : StrongPair l o A) (bound : ∀ x, ‖A x‖ ≤ 1)
    (n : ℕ) : Dyadic l o 1 (fun x => A x ^ (n+1)) := by
  have ha : Dyadic l o 0 (fun x => A x ^ n) := .bounded zero_le_one fun x =>
    (op_power_bound (bound x) n).trans_eq (one_pow _)
  simp only [pow_succ]
  exact ha.comp h (a.power _) a le_rfl zero_le_one (zero_add _).symm.le

theorem Dyadic.pivot_limit (h : Dyadic l o 1 A) (a : StrongPair l o A)
    (b : HilbertBasis I ℂ H) (small : r < 1) (bound : ∀ x, ‖A x‖ ≤ r) :
    Tendsto (fun x => pivotDet b (A x)) l (𝓝 (pivotDet b (A o))) := by
  have nn := (norm_nonneg _).trans (bound o)
  obtain ⟨⟨C,hc,hn⟩,tr⟩ := h.nuclear_limit (I:=I) bound
  have ps (x : X) (n : ℕ) : ‖A x ^ n‖ ≤ 1 :=
    (op_power_bound (bound x) n).trans (pow_le_one₀ nn small.le)
  let f (x : X) (n : ℕ) := diagonalTrace b (A x ^ (n+2)) / ((n:ℂ)+2)
  have lim (n : ℕ) : Tendsto (fun x => f x n) l (𝓝 (f o n)) := by
    have t := ((h.power a (fun x => (bound x).trans small.le) (n+1)).nuclear_limit
      (fun x => ps x (n+2))).2 b
    exact t.div_const _
  have major (x : X) (n : ℕ) : ‖f x n‖ ≤ r^n*C := by
    have q : 1 ≤ ‖(n:ℂ)+2‖ := by
      rw [←Nat.cast_ofNat (R:=ℂ) (n:=2),←Nat.cast_add,Complex.norm_natCast]
      exact_mod_cast Nat.le_add_left 1 (n+1)
    dsimp only [f]
    rw [norm_div,pow_succ]
    have t := (hn x).choose_spec.sandwich (A x ^ (n+1)) 1
    rw [mul_one] at t
    refine ((div_le_self (norm_nonneg _) q).trans (nuclear_trace_bound t b)).trans ?_
    refine (mul_le_of_le_one_right (by positivity) (show ‖(1:Op H)‖ ≤ 1 from
      ContinuousLinearMap.norm_id_le)).trans ?_
    exact mul_le_mul_of_nonneg_right ((op_power_bound (bound x) (n+1)).trans
      (pow_le_pow_of_le_one nn small.le (Nat.le_succ n))) hc
  have s := tendsto_tsum_of_dominated_convergence
    ((summable_geometric_of_lt_one nn small).mul_right C) lim (.of_forall major)
  exact Complex.continuous_exp.continuousAt.tendsto.comp ((tr b).neg.sub s)

omit [CompleteSpace H] [CompleteSpace K] in
/-- Recover the exact Schatten exponent. Shifting the dyadic index absorbs the
constant in the rank bound, without losing any positive part of the weight. -/
theorem Dyadic.schatten {B : X → H →L[ℂ] K} {w : ℝ} (h : Dyadic l o w B) (x : X) :
    Schatten w (B x) := by
  intro hw
  obtain ⟨k,C,m,hC,hm,ss,f⟩ := h
  let a n := approxNo (B x) n ^ w⁻¹
  have nonneg (n) : 0 ≤ a n := Real.rpow_nonneg (approxNo_nn _ _) _
  have dec : Antitone a := fun _ _ le =>
    Real.rpow_le_rpow (approxNo_nn _ _) (approxNo_mono _ le) (by positivity)
  apply (summable_condensed_iff_of_nonneg nonneg (fun _ _ _ le => dec le)).mp
  apply (summable_nat_add_iff k).mp
  apply (ss.mul_right ((2:ℝ)^k * C^w⁻¹)).of_nonneg_of_le
    (fun i => mul_nonneg (by positivity) (nonneg _))
  intro i
  obtain ⟨F,rank,err⟩ := f i
  have hk : k * 2^i ≤ 2^(i+k) := by
    rw [add_comm,pow_add]
    exact Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le
  have near := (approxNo_mono (B x) hk).trans ((approxNo_best _ _ (rank.rank x)).trans (err x))
  have pow := Real.rpow_le_rpow (approxNo_nn _ _) near (inv_nonneg.mpr hw.le)
  have hi := (hm i).1.le
  rw [Real.mul_rpow hC (Real.rpow_nonneg hi _),Real.rpow_rpow_inv hi hw.ne'] at pow
  exact (mul_le_mul_of_nonneg_left pow (by positivity : (0:ℝ) ≤ 2^(i+k))).trans_eq
    (by rw [pow_add]; ring)

/-- The limit really is an ordinary nonzero Fredholm determinant, evaluated
in any complete basis and through its genuine finite coordinate sections. -/
def OrdinaryPivot (b : HilbertBasis I ℂ H) (U : Op H) : Prop :=
  (∃ J : Type, ∃ C, NuclearCost J U C) ∧ IsUnit (1-U) ∧ pivotDet b U ≠ 0 ∧
  Schatten 1 U ∧
  ∀ [DecidableEq I], Tendsto (fun s : Finset I => (1-UV.SectorPlane.schurSection b s U).det)
    atTop (𝓝 (pivotDet b U))

theorem OrdinaryPivot.basis_independent {J : Type*} {b : HilbertBasis I ℂ H} {U : Op H}
    (h : OrdinaryPivot b U) (c : HilbertBasis J ℂ H) : pivotDet b U = pivotDet c U := by
  obtain ⟨_,_,n⟩ := h.1
  exact pivot_det_basis b c n

theorem Dyadic.ordinary (h : Dyadic l o 1 A) (b : HilbertBasis I ℂ H) (small : r < 1)
    (bound : ∀ x, ‖A x‖ ≤ r) (x : X) : OrdinaryPivot b (A x) := by
  obtain ⟨C,_,hn⟩ := (h.nuclear_limit (I:=I) bound).1
  obtain ⟨J,n⟩ := hn x
  have s := (bound x).trans_lt small
  refine ⟨⟨J,C,n⟩,isUnit_one_sub_of_norm_lt_one s,Complex.exp_ne_zero _,h.schatten x,?_⟩
  intro _
  exact (nuclear_pivot_sections b n s).2

end UV.VisitCycle
