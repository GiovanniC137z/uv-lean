import UV.VisitSchatten

/-! Turning the endpoint dyadic estimate into a genuine summable rank-one
expansion. Uniformity in the parameter is needed when eliminating slots
*after* compressing all the original arrows. -/
noncomputable section
namespace UV.VisitCycle
open Filter UV.ThermalPair.Duhamel
open scoped ComplexInnerProductSpace Topology
variable {X H K G : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
  {l : Filter X} {o : X}

variable {A : X → Op H} {d : ℕ} {I : Type*}

theorem RankBound.nuclear {T : Op H} (r : RankBound d T) :
    ∃ J : Type, NuclearCost J T ((d:ℝ) * ‖T‖) := by
  obtain ⟨n,u,v,small,h,eq⟩ := r.expansion
  refine ⟨Fin n,u,v,(hasSum_fintype _).summable,?_,?_⟩
  · rw [tsum_fintype]
    refine (Finset.sum_le_sum (fun i _ => h i)).trans ?_
    simpa using mul_le_mul_of_nonneg_right (show (n:ℝ) ≤ d by exact_mod_cast small)
      (norm_nonneg T)
  · convert hasSum_fintype (fun i => (innerSL ℂ (u i)).smulRight (v i)) using 1
    ext y
    simpa only [ContinuousLinearMap.sum_apply,ContinuousLinearMap.smulRight_apply,innerSL_apply]
      using eq y

omit [CompleteSpace H] in
theorem Modes.trace (h : Modes l o d A) (b : HilbertBasis I ℂ H) :
    Tendsto (fun x => diagonalTrace b (A x)) l (𝓝 (diagonalTrace b (A o))) := by
  obtain ⟨J,_,u,v,_,hu,hv,eq⟩ := h
  have tr (x : X) : diagonalTrace b (A x) = ∑ i, ⟪u i x,v i x⟫ := by
    rw [diagonalTrace_of_rank_series b (fun i => u i x) (fun i => v i x)
      ((hasSum_fintype _).summable) _,tsum_fintype]
    convert hasSum_fintype (fun i => (innerSL ℂ (u i x)).smulRight (v i x)) using 1
    ext y
    simpa only [ContinuousLinearMap.sum_apply,ContinuousLinearMap.smulRight_apply,innerSL_apply]
      using eq x y
  simp only [tr]
  exact tendsto_finset_sum _ fun i _ => (hu i).inner (hv i)

omit [CompleteSpace H] in
theorem nuclear_trace_bound {J : Type*} {T : Op H} {C : ℝ} (a : NuclearCost J T C)
    (b : HilbertBasis I ℂ H) : ‖diagonalTrace b T‖ ≤ C :=
  (norm_tsum_le_tsum_norm (a.diagonal b).1).trans (a.diagonal b).2

omit [CompleteSpace H] in
private theorem trace_of_nuclear_series {J : ℕ → Type} {C : ℕ → ℝ} {T : ℕ → Op H}
    {U : Op H} (s : Summable C) (nuc : ∀ n, NuclearCost (J n) (T n) (C n))
    (ser : HasSum T U) (b : HilbertBasis I ℂ H) :
    diagonalTrace b U = ∑' n, diagonalTrace b (T n) := by
  let f := fun (n : ℕ) i => ⟪b i,T n (b i)⟫
  have h : Summable (fun p : ℕ × I => ‖f p.1 p.2‖) := by
    apply (summable_prod_of_nonneg (fun _ => norm_nonneg _)).2
    exact ⟨fun n => ((nuc n).diagonal b).1,s.of_nonneg_of_le
      (fun n => tsum_nonneg (fun _ => norm_nonneg _)) (fun n => ((nuc n).diagonal b).2)⟩
  have hi (i : I) : ⟪b i,U (b i)⟫ = ∑' n, f n i := by
    exact (((ContinuousLinearMap.apply ℂ H (b i)).hasSum ser).mapL
      (innerSL ℂ (b i))).tsum_eq.symm
  unfold diagonalTrace
  simp_rw [hi]
  exact Summable.tsum_comm (f:=f) h.of_norm

/-- Successive low-rank differences are summable in nuclear cost, even for
arbitrary moving cutoffs. Rank grows at most geometrically, and the
corresponding geometric factor is precisely the one in the endpoint test. -/
theorem Dyadic.nuclear_slices (h : Dyadic l o 1 A) {M : ℝ} (bound : ∀ x, ‖A x‖ ≤ M) :
    ∃ (C : ℕ → ℝ) (T : ℕ → X → Op H), Summable C ∧
    (∀ n, ∃ d, Modes l o d (T n)) ∧
    (∀ x n, ∃ J : Type, NuclearCost J (T n x) (C n)) ∧
    (∀ x, HasSum (fun n => T n x) (A x)) := by
  obtain ⟨k,c,m,hc,hm,sm,hF⟩ := h
  choose F r e using hF
  simp only [Real.rpow_one] at e
  let B : ℕ → X → Op H := fun n => Nat.casesOn n (fun _ => 0) F
  let T (n : ℕ) (x : X) := B (n+1) x - B n x
  let R : ℕ → ℕ := fun n => Nat.casesOn n k (fun j => k*2^(j+1)+k*2^j)
  have md (n) : Modes l o (R n) (T n) := by
    cases n with
    | zero => simpa [R,T,B] using r 0
    | succ n => exact (r (n+1)).sub (r n)
  let C : ℕ → ℝ := fun n => Nat.casesOn n ((k:ℝ)*(c*m 0 + M))
    (fun j => (3*(k:ℝ)*c) * ((2:ℝ)^(j+1)*m (j+1)+2^j*m j))
  have sc : Summable C := by
    exact (summable_nat_add_iff 1).mp (((sm.comp_injective
      (show Function.Injective (fun j : ℕ => j+1) from Nat.succ_injective)).add sm).mul_left (3*k*c))
  have nc (x : X) (n : ℕ) : ∃ J : Type, NuclearCost J (T n x) (C n) := by
    obtain ⟨J,hj⟩ := ((md n).rank x).nuclear
    refine ⟨J,hj.mono ?_⟩
    cases n with
    | zero =>
      change (k:ℝ) * ‖F 0 x - 0‖ ≤ k * (c * m 0 + M)
      rw [sub_zero]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have a := norm_sub_le (F 0 x - A x) (-A x)
      rw [sub_neg_eq_add,sub_add_cancel,norm_neg,norm_sub_rev] at a
      exact a.trans (add_le_add (e 0 x) (bound x))
    | succ n =>
      have u := norm_sub_le (A x-F n x) (A x-F (n+1) x)
      rw [sub_sub_sub_cancel_left] at u
      have b : ‖T (n+1) x‖ ≤ c*m n+c*m (n+1) := u.trans (add_le_add (e n x) (e (n+1) x))
      apply (mul_le_mul_of_nonneg_left b (Nat.cast_nonneg (R (n+1)))).trans
      change ((↑(k*2^(n+1) + k*2^n : ℕ)):ℝ) * _ ≤ (3*(k:ℝ)*c) * _
      push_cast
      rw [pow_succ]
      have hpos := (hm (n+1)).1
      nlinarith only [show 0 ≤ (k:ℝ)*2^n*c*m (n+1) by positivity]
  have ms : Summable m := sm.of_nonneg_of_le (fun n => (hm n).1.le) fun n =>
    le_mul_of_one_le_left (hm n).1.le (one_le_pow₀ (by norm_num))
  refine ⟨C,T,sc,fun n => ⟨_,md n⟩,nc,fun x => ?_⟩
  choose J j using nc x
  have st := (VisitCycleTraceRepair.nuclear_arrow_sum J (fun n => T n x) C j sc).1
  apply st.of_norm.hasSum_iff_tendsto_nat.mpr
  have tel (n : ℕ) : ∑ i ∈ Finset.range n, T i x = B n x := by
    simpa only [show B 0 x = 0 from rfl,sub_zero] using
      Finset.sum_range_sub (fun i => B i x) n
  simp_rw [tel]
  apply (tendsto_add_atTop_iff_nat 1).mp
  have diff : Tendsto (fun n => A x - F n x) atTop (𝓝 0) := by
    apply squeeze_zero_norm (fun n => e n x)
    simpa using ms.tendsto_atTop_zero.const_mul c
  simpa using (tendsto_const_nhds (x:=A x)).sub diff

/-- Weight one gives an actual nuclear expansion and convergence of the
trace in every Hilbert basis, with one common nuclear bound. -/
theorem Dyadic.nuclear_limit (h : Dyadic l o 1 A) {M : ℝ} (bound : ∀ x, ‖A x‖ ≤ M) :
    (∃ C : ℝ, 0 ≤ C ∧ ∀ x, ∃ J : Type, NuclearCost J (A x) C) ∧
    ∀ b : HilbertBasis I ℂ H, Tendsto (fun x => diagonalTrace b (A x)) l (𝓝 (diagonalTrace b (A o))) := by
  obtain ⟨C,T,sc,md,nc,hs⟩ := h.nuclear_slices bound
  have sum (x : X) : ∃ J : Type, NuclearCost J (A x) (∑' n,C n) := by
    choose J j using nc x
    exact ⟨Sigma J,(hs x).tsum_eq ▸ (VisitCycleTraceRepair.nuclear_arrow_sum J _ C j sc).2⟩
  have nn : 0 ≤ ∑' n,C n := by
    obtain ⟨J,u,v,_,hu,_⟩ := sum o
    exact (tsum_nonneg fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)).trans hu
  refine ⟨⟨_,nn,sum⟩,fun b => ?_⟩
  have e (x : X) : diagonalTrace b (A x) = ∑' n, diagonalTrace b (T n x) := by
    choose J j using nc x
    exact trace_of_nuclear_series sc j (hs x) b
  simp_rw [e]
  exact tendsto_tsum_of_dominated_convergence sc (fun n => (md n).choose_spec.trace b)
    (.of_forall fun x n => nuclear_trace_bound (nc x n).choose_spec b)

end UV.VisitCycle
