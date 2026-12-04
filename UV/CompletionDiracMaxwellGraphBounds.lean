import UV.CompletionDiracMaxwellFiniteGraphs
import UV.ChargedDirichletRoutingCore
import Mathlib.Data.Fintype.Pi
import Mathlib.Order.Filter.AtTopBot.Finset
import Lean.Util.CollectAxioms

/-! Absolute routing bounds for the actual finite Maxwell graph factors.

The spin factors, two charged Poisson factors and unsmoothed Maxwell
covariance are those in the exact finite determinant expansion. Their
majorant is derived here and then composed with the existing sharp
charged-line sum. Pairing and routing constraints are retained until
after taking absolute values.
-/

noncomputable section
open MeasureTheory Matrix Real Set Filter
open UV.ChargedDirichlet
open UV.MarkedRoot.OrderedAction
open UV.RevisionCurvatureDeterminant (latticeFrequency)
open scoped Matrix.Norms.L2Operator ENNReal ComplexConjugate

namespace UV.ExpandedFredholm

private theorem maxwell_matrix_entry_bound (A : DiracMatrix) (i j : Fin 4) :
    ‖A i j‖ ≤ ‖A‖ := by
  let v := EuclideanSpace.single j (1 : ℂ)
  have h := Matrix.l2_opNorm_mulVec A v
  have he : ‖v‖ = 1 := by simp [v]
  rw [he, mul_one] at h
  let w := (EuclideanSpace.equiv (Fin 4) ℂ).symm (A *ᵥ v)
  have hv : (v : Fin 4 → ℂ) = Pi.single j 1 := rfl
  have hi : w i = A i j := by
    change (A *ᵥ (v : Fin 4 → ℂ)) i = _
    rw [hv, Matrix.mulVec_single_one]
    rfl
  rw [← hi]
  exact (PiLp.norm_apply_le w i).trans h

private theorem maxwell_free_propagator_norm {m : ℝ} (hm : 0 < m)
    (k : DiracMomentum) :
    ‖freeDiracPropagator m k‖ = (Real.sqrt (m ^ 2 + ‖k‖ ^ 2))⁻¹ := by
  let a := ‖k‖ ^ 2 + m ^ 2
  have ha : 0 < a := add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hm)
  have hs : (freeDiracNumerator m k)ᴴ = freeDiracSymbol m k := by
    simp [freeDiracNumerator, freeDiracSymbol, Matrix.conjTranspose_smul,
      (dirac_slash_isHermitian k).eq]
  have hn := Matrix.l2_opNorm_conjTranspose_mul_self (freeDiracNumerator m k)
  rw [hs, freeDiracSymbol_mul_numerator, norm_smul, norm_one, mul_one,
    Complex.norm_real, Real.norm_of_nonneg ha.le] at hn
  have hnorm : ‖freeDiracNumerator m k‖ = Real.sqrt a :=
    ((Real.sqrt_eq_iff_mul_self_eq ha.le (norm_nonneg _)).mpr hn).symm
  change ‖((a : ℂ)⁻¹) • freeDiracNumerator m k‖ = _
  rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg ha.le, hnorm]
  rw [show m ^ 2 + ‖k‖ ^ 2 = a by dsimp [a]; ring]
  field_simp
  exact Real.sq_sqrt ha.le

private theorem maxwell_gamma_opnorm (μ : Fin 4) : ‖euclideanGamma μ‖ = 1 := by
  have hs : euclideanGamma μ * euclideanGamma μ = (1 : DiracMatrix) := by
    apply smul_right_injective DiracMatrix (by norm_num : (2 : ℂ) ≠ 0)
    simpa only [if_pos rfl, two_smul] using euclideanGamma_clifford μ μ
  have hn := Matrix.l2_opNorm_conjTranspose_mul_self (euclideanGamma μ)
  rw [(euclideanGamma_isHermitian μ).eq, hs, norm_one] at hn
  nlinarith [norm_nonneg (euclideanGamma μ)]

theorem maxwell_momentum_lattice_length (k : MaxwellMomentum) :
    ‖maxwellMomentum k‖ = latticeFrequency k := by
  simp [maxwellMomentum, EuclideanSpace.norm_eq, latticeFrequency, Real.norm_eq_abs]

theorem maxwell_dirac_vertex_coefficient_bound {m : ℝ} (hm : 0 < m)
    (L : ℝ) (i j : MaxwellMomentum × Fin 4) (μ : Fin 4) :
    ‖maxwellDiracVertexCoefficient m L i j μ‖ ≤
      (maxwellPoisson L i.1 * maxwellPoisson L j.1) *
        (Real.sqrt (m ^ 2 + ‖maxwellMomentum i.1‖ ^ 2))⁻¹ := by
  rw [maxwellDiracVertexCoefficient, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (mul_nonneg (maxwell_poisson_pos _ _).le
      (maxwell_poisson_pos _ _).le)]
  apply mul_le_mul_of_nonneg_left _
    (mul_nonneg (maxwell_poisson_pos _ _).le (maxwell_poisson_pos _ _).le)
  exact (maxwell_matrix_entry_bound _ _ _).trans
    ((norm_mul_le _ _).trans_eq (by
      rw [maxwell_free_propagator_norm hm, maxwell_gamma_opnorm, mul_one]))

theorem maxwell_wick_covariance_bound (p q : MaxwellMomentum) (μ ν : Fin 4) :
    ‖maxwellWickCovariance p q μ ν‖ ≤ 2 := by
  unfold maxwellWickCovariance
  split_ifs
  · by_cases hp : p = 0
    · simp [hp, maxwellMomentum, maxwellTransverseEntry]
    have hr := maxwell_nonzero_momentum_gap hp
    rw [Complex.norm_real, Real.norm_eq_abs, abs_div,
      abs_of_nonneg (sq_nonneg ‖maxwellMomentum p‖)]
    apply (div_le_iff₀ (sq_pos_of_pos (zero_lt_one.trans_le hr))).mpr
    have h := maxwell_transverse_entry_bound p μ ν
    nlinarith
  · norm_num

theorem maxwell_vertex_cycle_product_bound {ι : Type*} [Fintype ι]
    {m : ℝ} (hm : 0 < m) (L : ℝ) (q : ι → MaxwellMomentum)
    (a μ : ι → Fin 4) (σ : Equiv.Perm ι) :
    ‖∏ i, maxwellDiracVertexCoefficient m L (q (σ i), a (σ i)) (q i, a i) (μ i)‖ ≤
      ∏ i, lineWeight m L (q i) := by
  classical
  rw [norm_prod]
  calc
    _ ≤ ∏ i, (maxwellPoisson L (q (σ i)) * maxwellPoisson L (q i)) *
        (Real.sqrt (m ^ 2 + ‖maxwellMomentum (q (σ i))‖ ^ 2))⁻¹ :=
      Finset.prod_le_prod (s := Finset.univ) (fun i _ => norm_nonneg
        (maxwellDiracVertexCoefficient m L (q (σ i), a (σ i)) (q i, a i) (μ i))) (fun i _ =>
        maxwell_dirac_vertex_coefficient_bound hm L (q (σ i), a (σ i)) (q i, a i) (μ i))
    _ = _ := by
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib,
        Equiv.prod_comp σ (fun i => maxwellPoisson L (q i)),
        Equiv.prod_comp σ (fun i =>
          (Real.sqrt (m ^ 2 + ‖maxwellMomentum (q i)‖ ^ 2))⁻¹),
        ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro i _
      simp only [maxwellPoisson, maxwell_momentum_lattice_length,
        ← Real.exp_add, lineWeight, div_eq_mul_inv]
      congr 2
      ring

def maxwellClosedPairingAmplitude {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m L : ℝ) (q : ι → MaxwellMomentum) (a μ : ι → Fin 4)
    (σ : Equiv.Perm ι) (P : List (ι × ι)) : ℂ :=
  (((Equiv.Perm.sign σ : ℤ) : ℂ) *
    ∏ i, maxwellDiracVertexCoefficient m L (q (σ i), a (σ i)) (q i, a i) (μ i)) *
    (P.map fun e => maxwellWickCovariance
      (q (σ e.1) - q e.1) (q (σ e.2) - q e.2) (μ e.1) (μ e.2)).prod

/-- The Wick term in each principal determinant minor is exactly the
finite sum of the physical graph amplitudes bounded below. The outer
matching list retains its positional multiplicities. -/
theorem maxwell_closed_wick_pairing_expansion {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m L : ℝ) (q : ι → MaxwellMomentum) (a : ι → Fin 4)
    (σ : Equiv.Perm ι) :
    ((Equiv.Perm.sign σ : ℤ) : ℂ) *
      maxwellFiniteVertexWick (fun i => q (σ i) - q i)
        (fun i => maxwellDiracVertexCoefficient m L (q (σ i), a (σ i)) (q i, a i)) =
      ∑ μ : ι → Fin 4,
        ((UV.CurvatureWick.matchings (Finset.univ.toList : List ι).length
          (Finset.univ.toList : List ι)).map fun P =>
          maxwellClosedPairingAmplitude m L q a μ σ P).sum := by
  classical
  simp only [maxwellFiniteVertexWick, Finset.mul_sum, pairingSum,
    maxwellClosedPairingAmplitude, List.sum_map_mul_left, mul_assoc]
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext μ
  simp

/-- Relabeling the finite charged positions preserves every signed
pairing amplitude, including the list order and multiplicity of pairs. -/
theorem maxwell_closed_pairing_reindex {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ]
    (e : ι ≃ κ) (m L : ℝ) (q : ι → MaxwellMomentum) (a μ : ι → Fin 4)
    (σ : Equiv.Perm ι) (P : List (ι × ι)) :
    maxwellClosedPairingAmplitude m L (q ∘ e.symm) (a ∘ e.symm)
      (μ ∘ e.symm) (e.permCongr σ) (P.map (Prod.map e e)) =
      maxwellClosedPairingAmplitude m L q a μ σ P := by
  classical
  unfold maxwellClosedPairingAmplitude
  rw [Equiv.Perm.sign_permCongr]
  have hv : (∏ j : κ, maxwellDiracVertexCoefficient m L
      ((q ∘ e.symm) ((e.permCongr σ) j), (a ∘ e.symm) ((e.permCongr σ) j))
      ((q ∘ e.symm) j, (a ∘ e.symm) j) ((μ ∘ e.symm) j)) =
      ∏ i : ι, maxwellDiracVertexCoefficient m L
        (q (σ i), a (σ i)) (q i, a i) (μ i) := by
    rw [← Equiv.prod_comp e]
    apply Finset.prod_congr rfl
    intro i _
    simp only [Function.comp_apply, Equiv.permCongr_apply, e.symm_apply_apply]
  rw [hv]
  simp only [List.map_map, Function.comp_def, Prod.map_fst, Prod.map_snd,
    Equiv.permCongr_apply, e.symm_apply_apply]

/-- The degree-n coefficient of the literal finite partition is a
finite sum of precisely these physical signed graph amplitudes. -/
theorem maxwell_dirac_finite_coefficient_pairing_expansion (m L : ℝ)
    (s : Finset (MaxwellMomentum × Fin 4)) (n : ℕ) :
    (maxwellDiracFiniteGraphPolynomial m L s).coeff n =
      ∑ t : Finset s, ∑ σ : Equiv.Perm t,
        if t.card = n then Complex.I ^ t.card *
          ∑ μ : t → Fin 4,
            ((UV.CurvatureWick.matchings (Finset.univ.toList : List t).length
              (Finset.univ.toList : List t)).map fun P =>
              maxwellClosedPairingAmplitude m L
                (fun i : t => i.val.val.1) (fun i : t => i.val.val.2) μ σ P).sum
        else 0 := by
  classical
  rw [maxwell_dirac_finite_graph_polynomial_coeff]
  apply Finset.sum_congr rfl
  intro t _
  apply Finset.sum_congr rfl
  intro σ _
  split_ifs with h
  · congr 1
    exact maxwell_closed_wick_pairing_expansion m L
      (fun i : t => i.val.val.1) (fun i : t => i.val.val.2) σ
  · rfl

/-- Standard ordered charged positions give the same physical graph
amplitudes, now with every repeated charged index included and the
factorial coefficient established by determinant alternation. -/
theorem maxwell_dirac_finite_coefficient_ordered_pairings (m L : ℝ)
    (s : Finset (MaxwellMomentum × Fin 4)) (n : ℕ) :
    (maxwellDiracFiniteGraphPolynomial m L s).coeff n =
      (Complex.I ^ n * (n.factorial : ℂ)⁻¹) *
        ∑ q : Fin n → s, ∑ σ : Equiv.Perm (Fin n), ∑ μ : Fin n → Fin 4,
          ((UV.CurvatureWick.matchings (Finset.univ.toList : List (Fin n)).length
            (Finset.univ.toList : List (Fin n))).map fun P =>
            maxwellClosedPairingAmplitude m L
              (fun i => (q i).val.1) (fun i => (q i).val.2) μ σ P).sum := by
  classical
  rw [maxwell_dirac_finite_graph_coefficient_ordered]
  congr 1
  apply Finset.sum_congr rfl
  intro q _
  unfold maxwellFiniteLinearDetWick
  apply Finset.sum_congr rfl
  intro σ _
  exact maxwell_closed_wick_pairing_expansion m L
    (fun i => (q i).val.1) (fun i => (q i).val.2) σ

/-- Every actual spin-resolved closed Wick term has the sharp charged
line majorant. The finite photon constant is independent of every
carrier cutoff and of the common depth. -/
theorem maxwell_closed_pairing_amplitude_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m : ℝ} (hm : 0 < m) (L : ℝ) (q : ι → MaxwellMomentum)
    (a μ : ι → Fin 4) (σ : Equiv.Perm ι) (P : List (ι × ι)) :
    ‖maxwellClosedPairingAmplitude m L q a μ σ P‖ ≤
      2 ^ P.length * ∏ i, lineWeight m L (q i) := by
  have hsign : ‖((Equiv.Perm.sign σ : ℤ) : ℂ)‖ = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  have hp : ‖(P.map fun e => maxwellWickCovariance
      (q (σ e.1) - q e.1) (q (σ e.2) - q e.2) (μ e.1) (μ e.2)).prod‖ ≤
      (2 : ℝ) ^ P.length := by
    induction P with
    | nil => simp
    | cons e P ih =>
      simp only [List.map_cons, List.prod_cons, norm_mul, List.length_cons, pow_succ']
      exact mul_le_mul (maxwell_wick_covariance_bound _ _ _ _) ih
        (norm_nonneg _) (by norm_num)
  rw [maxwellClosedPairingAmplitude, norm_mul, norm_mul, hsign, one_mul]
  exact (mul_le_mul (maxwell_vertex_cycle_product_bound hm L q a μ σ) hp
    (norm_nonneg _) (Finset.prod_nonneg fun i _ => lineWeight_nonnegative _ _ _)).trans_eq
      (mul_comm _ _)

abbrev MaxwellClosedRouting {I : ℕ} (σ : Equiv.Perm (Fin I))
    (ok : (Fin I → MaxwellMomentum) → (Fin I → MaxwellMomentum) → Prop) :=
  Routing (fun i => Sum.inl i) (fun i => Sum.inl (σ i)) ok

/-- In the closed determinant expansion the photon transfers are
derived differences of the ordered charged momenta. This equivalence
identifies its unrestricted sums with the actual routing construction. -/
def maxwellClosedMatterRoutingEquiv {I : ℕ} (σ : Equiv.Perm (Fin I)) :
    (Fin I → MaxwellMomentum) ≃ MaxwellClosedRouting σ (fun _ _ => True) where
  toFun q :=
    { matter := q
      photon := fun i => q (σ i) - q i
      balance := fun _ => rfl
      compatible := trivial }
  invFun r := r.matter
  left_inv _ := rfl
  right_inv _ := matter_injective rfl

theorem maxwell_closed_graph_absolute_sum {I : ℕ} {m L : ℝ}
    (hm : 0 < m) (hL : 0 < L) (σ : Equiv.Perm (Fin I)) (a μ : Fin I → Fin 4)
    (P : List (Fin I × Fin I))
    (ok : (Fin I → MaxwellMomentum) → (Fin I → MaxwellMomentum) → Prop) :
    (∑' r : MaxwellClosedRouting σ ok,
      ENNReal.ofReal ‖maxwellClosedPairingAmplitude m L r.matter a μ σ P‖) < ⊤ := by
  obtain ⟨C, hC, hsum⟩ := routing_sum (a := fun i => Sum.inl i)
    (b := fun i => Sum.inl (σ i)) (ok := ok) hm
  apply lt_of_le_of_lt (b := ENNReal.ofReal ((2 : ℝ) ^ P.length) *
    ∑' r : MaxwellClosedRouting σ ok, routingMass m L r)
  · rw [← ENNReal.tsum_mul_left]
    apply ENNReal.tsum_le_tsum
    intro r
    apply (ENNReal.ofReal_le_ofReal (maxwell_closed_pairing_amplitude_bound
      hm L r.matter a μ σ P)).trans_eq
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_prod_of_nonneg]
    · rfl
    · exact fun i _ => lineWeight_nonnegative _ _ _
  · exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      ((hsum L hL).trans_lt ENNReal.ofReal_lt_top)

theorem maxwell_closed_graph_tuple_absolute_sum {I : ℕ} {m L : ℝ}
    (hm : 0 < m) (hL : 0 < L) (σ : Equiv.Perm (Fin I)) (a μ : Fin I → Fin 4)
    (P : List (Fin I × Fin I)) :
    (∑' q : Fin I → MaxwellMomentum,
      ENNReal.ofReal ‖maxwellClosedPairingAmplitude m L q a μ σ P‖) < ⊤ := by
  apply lt_of_eq_of_lt ((maxwellClosedMatterRoutingEquiv σ).tsum_eq
    (fun r => ENNReal.ofReal ‖maxwellClosedPairingAmplitude m L r.matter a μ σ P‖))
  exact maxwell_closed_graph_absolute_sum hm hL σ a μ P (fun _ _ => True)

theorem maxwell_closed_graph_tuple_norm_summable {I : ℕ} {m L : ℝ}
    (hm : 0 < m) (hL : 0 < L) (σ : Equiv.Perm (Fin I)) (a μ : Fin I → Fin 4)
    (P : List (Fin I × Fin I)) :
    Summable (fun q : Fin I → MaxwellMomentum =>
      ‖maxwellClosedPairingAmplitude m L q a μ σ P‖) := by
  simpa only [ENNReal.toReal_ofReal (norm_nonneg _)] using
    ENNReal.summable_toReal (maxwell_closed_graph_tuple_absolute_sum hm hL σ a μ P).ne

/-- Each literal graph in the ordered determinant coefficient has an
absolutely convergent unrestricted charged-lattice sum. -/
theorem maxwell_closed_graph_tuple_summable {I : ℕ} {m L : ℝ}
    (hm : 0 < m) (hL : 0 < L) (σ : Equiv.Perm (Fin I)) (a μ : Fin I → Fin 4)
    (P : List (Fin I × Fin I)) :
    Summable (fun q : Fin I → MaxwellMomentum =>
      maxwellClosedPairingAmplitude m L q a μ σ P) := by
  exact (maxwell_closed_graph_tuple_norm_summable hm hL σ a μ P).of_norm

def maxwellMatterTupleCutoff (I : ℕ) (s : Finset MaxwellMomentum) :
    Finset (Fin I → MaxwellMomentum) := Fintype.piFinset (fun _ => s)

theorem maxwell_matter_tuple_cutoff_cofinal (I : ℕ) :
    Tendsto (maxwellMatterTupleCutoff I) atTop atTop := by
  classical
  apply Monotone.tendsto_atTop_finset
  · intro s t h q hq
    exact Fintype.mem_piFinset.mpr fun i => h (Fintype.mem_piFinset.mp hq i)
  · intro q
    refine ⟨Finset.univ.image q, Fintype.mem_piFinset.mpr ?_⟩
    intro i
    exact Finset.mem_image_of_mem q (Finset.mem_univ i)

/-- Actual componentwise Fourier cutoffs exhaust the signed graph sum;
this is a fixed-graph limit, independent of the order of enumeration. -/
theorem maxwell_closed_graph_cutoff_tendsto {I : ℕ} {m L : ℝ}
    (hm : 0 < m) (hL : 0 < L) (σ : Equiv.Perm (Fin I)) (a μ : Fin I → Fin 4)
    (P : List (Fin I × Fin I)) :
    Tendsto (fun s : Finset MaxwellMomentum =>
      ∑ q ∈ maxwellMatterTupleCutoff I s, maxwellClosedPairingAmplitude m L q a μ σ P)
      atTop (nhds (∑' q, maxwellClosedPairingAmplitude m L q a μ σ P)) :=
  (maxwell_closed_graph_tuple_summable hm hL σ a μ P).hasSum.comp
    (maxwell_matter_tuple_cutoff_cofinal I)

/-- The full absolute tail beyond a Fourier cutoff tends to zero.
Any further cutoff error is bounded by this same nonnegative tail. -/
theorem maxwell_closed_graph_absolute_tail_tendsto {I : ℕ} {m L : ℝ}
    (hm : 0 < m) (hL : 0 < L) (σ : Equiv.Perm (Fin I)) (a μ : Fin I → Fin 4)
    (P : List (Fin I × Fin I)) :
    Tendsto (fun s : Finset MaxwellMomentum =>
      (∑' q, ‖maxwellClosedPairingAmplitude m L q a μ σ P‖) -
        ∑ q ∈ maxwellMatterTupleCutoff I s,
          ‖maxwellClosedPairingAmplitude m L q a μ σ P‖) atTop (nhds 0) := by
  have h := (maxwell_closed_graph_tuple_norm_summable hm hL σ a μ P).hasSum.comp
    (maxwell_matter_tuple_cutoff_cofinal I)
  simpa only [sub_self] using (tendsto_const_nhds (x := ∑' q, ‖maxwellClosedPairingAmplitude m L q a μ σ P‖)).sub h

theorem maxwell_closed_graph_uniform_tail_bound {I : ℕ} {m L : ℝ}
    (hm : 0 < m) (hL : 0 < L) (σ : Equiv.Perm (Fin I)) (a μ : Fin I → Fin 4)
    (P : List (Fin I × Fin I)) (s : Finset MaxwellMomentum)
    (T : Finset (Fin I → MaxwellMomentum))
    (hT : ∀ q ∈ T, q ∉ maxwellMatterTupleCutoff I s) :
    ‖∑ q ∈ T, maxwellClosedPairingAmplitude m L q a μ σ P‖ ≤
      (∑' q, ‖maxwellClosedPairingAmplitude m L q a μ σ P‖) -
        ∑ q ∈ maxwellMatterTupleCutoff I s,
          ‖maxwellClosedPairingAmplitude m L q a μ σ P‖ := by
  classical
  have hs := maxwell_closed_graph_tuple_norm_summable hm hL σ a μ P
  have hd : Disjoint (maxwellMatterTupleCutoff I s) T := by
    exact Finset.disjoint_left.mpr fun q hq hqT => hT q hqT hq
  have hb := hs.sum_le_tsum ((maxwellMatterTupleCutoff I s) ∪ T)
    (fun _ _ => norm_nonneg _)
  rw [Finset.sum_union hd] at hb
  exact (norm_sum_le T _).trans (by linarith)

/-- A single common positive depth is integrated only once. The exact
order-3I inverse moment from the existing routing theorem suffices. -/
theorem maxwell_closed_graph_shared_depth {I : ℕ} {m : ℝ}
    (hm : 0 < m) (σ : Equiv.Perm (Fin I)) (a μ : Fin I → Fin 4)
    (P : List (Fin I × Fin I))
    (ok : (Fin I → MaxwellMomentum) → (Fin I → MaxwellMomentum) → Prop)
    (ν : Measure ℝ) [IsFiniteMeasure ν]
    (moment : (∫⁻ L in Ioc (0 : ℝ) 1, ENNReal.ofReal ((L⁻¹) ^ (3 * I)) ∂ν) < ⊤) :
    (∫⁻ L in Ioi (0 : ℝ), ∑' r : MaxwellClosedRouting σ ok,
      ENNReal.ofReal ‖maxwellClosedPairingAmplitude m L r.matter a μ σ P‖ ∂ν) < ⊤ := by
  have hb (L : ℝ) :
      (∑' r : MaxwellClosedRouting σ ok,
        ENNReal.ofReal ‖maxwellClosedPairingAmplitude m L r.matter a μ σ P‖) ≤
        ENNReal.ofReal ((2 : ℝ) ^ P.length) *
          ∑' r : MaxwellClosedRouting σ ok, routingMass m L r := by
    rw [← ENNReal.tsum_mul_left]
    apply ENNReal.tsum_le_tsum
    intro r
    apply (ENNReal.ofReal_le_ofReal (maxwell_closed_pairing_amplitude_bound
      hm L r.matter a μ σ P)).trans_eq
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_prod_of_nonneg]
    · rfl
    · exact fun i _ => lineWeight_nonnegative _ _ _
  apply lt_of_le_of_lt (lintegral_mono hb)
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (routing_shared_depth (a := fun i => Sum.inl i)
      (b := fun i => Sum.inl (σ i)) (ok := ok) hm ν moment)

theorem maxwell_closed_graph_tuple_shared_depth {I : ℕ} {m : ℝ}
    (hm : 0 < m) (σ : Equiv.Perm (Fin I)) (a μ : Fin I → Fin 4)
    (P : List (Fin I × Fin I)) (ν : Measure ℝ) [IsFiniteMeasure ν]
    (moment : (∫⁻ L in Ioc (0 : ℝ) 1, ENNReal.ofReal ((L⁻¹) ^ (3 * I)) ∂ν) < ⊤) :
    (∫⁻ L in Ioi (0 : ℝ), ∑' q : Fin I → MaxwellMomentum,
      ENNReal.ofReal ‖maxwellClosedPairingAmplitude m L q a μ σ P‖ ∂ν) < ⊤ := by
  have he (L : ℝ) := (maxwellClosedMatterRoutingEquiv σ).tsum_eq
    (fun r => ENNReal.ofReal ‖maxwellClosedPairingAmplitude m L r.matter a μ σ P‖)
  apply lt_of_eq_of_lt (lintegral_congr he)
  exact maxwell_closed_graph_shared_depth hm σ a μ P (fun _ _ => True) ν moment

/-- Incidence of an ordinary vector-coupled charged graph. Each internal
matter line has one incoming and one outgoing end. The other charged
ports carry fixed external momenta. Disconnected components, closed
cycles and self-contractions are allowed by these finite bijections. -/
structure MaxwellGraphIncidence (I E : ℕ) where
  incoming : Fin (I + E) ≃ Fin I ⊕ Fin E
  outgoing : Fin (I + E) ≃ Fin I ⊕ Fin E
  incomingExternal : Fin E → MaxwellMomentum
  outgoingExternal : Fin E → MaxwellMomentum

def MaxwellGraphIncidence.inPort {I E : ℕ} (g : MaxwellGraphIncidence I E) :
    Fin (I + E) → Port I :=
  fun v => Sum.map id g.incomingExternal (g.incoming v)

def MaxwellGraphIncidence.outPort {I E : ℕ} (g : MaxwellGraphIncidence I E) :
    Fin (I + E) → Port I :=
  fun v => Sum.map id g.outgoingExternal (g.outgoing v)

def maxwellGraphVertexProduct {I E : ℕ} (g : MaxwellGraphIncidence I E)
    (m L : ℝ) (q : Fin I → MaxwellMomentum)
    (a b μ : Fin (I + E) → Fin 4) : ℂ :=
  ∏ v, maxwellDiracVertexCoefficient m L
    (portValue q (g.outPort v), a v) (portValue q (g.inPort v), b v) (μ v)

private theorem maxwell_poisson_le_one {L : ℝ} (hL : 0 ≤ L) (k : MaxwellMomentum) :
    maxwellPoisson L k ≤ 1 := by
  apply Real.exp_le_one_iff.mpr
  nlinarith [mul_nonneg hL (norm_nonneg (maxwellMomentum k))]

private theorem maxwell_poisson_inverse_mass_bound {m L : ℝ}
    (hm : 0 < m) (hL : 0 ≤ L) (k : MaxwellMomentum) :
    maxwellPoisson L k * (Real.sqrt (m ^ 2 + ‖maxwellMomentum k‖ ^ 2))⁻¹ ≤ m⁻¹ := by
  have hr : m ≤ Real.sqrt (m ^ 2 + ‖maxwellMomentum k‖ ^ 2) :=
    (Real.le_sqrt hm.le (by positivity)).mpr (by linarith [sq_nonneg ‖maxwellMomentum k‖])
  exact (mul_le_mul (maxwell_poisson_le_one hL k) (inv_anti₀ hm hr)
    (inv_nonneg.mpr (Real.sqrt_nonneg _)) zero_le_one).trans_eq (one_mul _)

/-- Two visit factors attach to every internal charged line. Each
external outgoing free inverse contributes only the fixed mass factor;
external Poisson factors are bounded by one, without a depth tail
assumption. -/
theorem maxwell_graph_vertex_product_bound {I E : ℕ} {m L : ℝ}
    (hm : 0 < m) (hL : 0 ≤ L) (g : MaxwellGraphIncidence I E)
    (q : Fin I → MaxwellMomentum) (a b μ : Fin (I + E) → Fin 4) :
    ‖maxwellGraphVertexProduct g m L q a b μ‖ ≤
      (m⁻¹) ^ E * ∏ i, lineWeight m L (q i) := by
  classical
  let u := fun k => maxwellPoisson L k *
    (Real.sqrt (m ^ 2 + ‖maxwellMomentum k‖ ^ 2))⁻¹
  let v := maxwellPoisson L
  have hu (k : MaxwellMomentum) : 0 ≤ u k := mul_nonneg (maxwell_poisson_pos _ _).le (inv_nonneg.mpr (Real.sqrt_nonneg _))
  have hv (k : MaxwellMomentum) : 0 ≤ v k := (maxwell_poisson_pos _ _).le
  have hport (f : MaxwellMomentum → ℝ) (e : Fin E → MaxwellMomentum)
      (x : Fin I ⊕ Fin E) :
      f (portValue q (Sum.map id e x)) = Sum.elim (fun i => f (q i)) (fun j => f (e j)) x := by
    cases x <;> rfl
  have ho : (∏ j, u (portValue q (g.outPort j))) =
      (∏ i, u (q i)) * ∏ e, u (g.outgoingExternal e) := by
    simp only [MaxwellGraphIncidence.outPort, hport]
    rw [Equiv.prod_comp g.outgoing, Fintype.prod_sum_type]
    rfl
  have hi : (∏ j, v (portValue q (g.inPort j))) =
      (∏ i, v (q i)) * ∏ e, v (g.incomingExternal e) := by
    simp only [MaxwellGraphIncidence.inPort, hport]
    rw [Equiv.prod_comp g.incoming, Fintype.prod_sum_type]
    rfl
  have heu : (∏ e, u (g.outgoingExternal e)) ≤ (m⁻¹) ^ E := by
    simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
      (Finset.prod_le_prod (s := Finset.univ) (fun e _ => hu (g.outgoingExternal e))
        (fun e _ => maxwell_poisson_inverse_mass_bound hm hL (g.outgoingExternal e)))
  have hev : (∏ e, v (g.incomingExternal e)) ≤ 1 := by
    exact Finset.prod_le_one (fun e _ => hv (g.incomingExternal e))
      (fun e _ => maxwell_poisson_le_one hL (g.incomingExternal e))
  have hinternal : (∏ i, u (q i)) * (∏ i, v (q i)) =
      ∏ i, lineWeight m L (q i) := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    dsimp only [u, v]
    rw [mul_right_comm]
    simp only [maxwellPoisson, maxwell_momentum_lattice_length,
      ← Real.exp_add, lineWeight, div_eq_mul_inv]
    congr 2
    ring
  have hext : (∏ e, u (g.outgoingExternal e)) *
      (∏ e, v (g.incomingExternal e)) ≤ (m⁻¹) ^ E :=
    (mul_le_mul heu hev (Finset.prod_nonneg fun e _ => hv _)
      (pow_nonneg (inv_nonneg.mpr hm.le) E)).trans_eq (mul_one _)
  rw [maxwellGraphVertexProduct, norm_prod]
  calc
    _ ≤ ∏ j, u (portValue q (g.outPort j)) * v (portValue q (g.inPort j)) := by
      apply Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun j _ => ?_)
      exact (maxwell_dirac_vertex_coefficient_bound hm L _ _ (μ j)).trans_eq (by
        dsimp [u, v]
        ring)
    _ = ((∏ i, u (q i)) * ∏ i, v (q i)) *
        ((∏ e, u (g.outgoingExternal e)) * ∏ e, v (g.incomingExternal e)) := by
      rw [Finset.prod_mul_distrib, ho, hi]
      ring
    _ ≤ (∏ i, lineWeight m L (q i)) * (m⁻¹) ^ E := by
      rw [hinternal]
      exact mul_le_mul_of_nonneg_left hext
        (Finset.prod_nonneg fun i _ => lineWeight_nonnegative _ _ _)
    _ = _ := mul_comm _ _

def maxwellGraphPairingAmplitude {I E : ℕ} (g : MaxwellGraphIncidence I E)
    (m L : ℝ) (K : ℂ) (a b μ : Fin (I + E) → Fin 4)
    (P : List (Fin (I + E) × Fin (I + E)))
    {ok : (Fin I → MaxwellMomentum) → (Fin (I + E) → MaxwellMomentum) → Prop}
    (r : Routing g.inPort g.outPort ok) : ℂ :=
  (K * maxwellGraphVertexProduct g m L r.matter a b μ) *
    (P.map fun e => maxwellWickCovariance
      (r.photon e.1) (r.photon e.2) (μ e.1) (μ e.2)).prod

/-- Spin-resolved vacuum or open charged graph bound. K contains its
fixed permutation, source and free endpoint factors. No bound on the
graph amplitude is assumed. -/
theorem maxwell_graph_pairing_amplitude_bound {I E : ℕ} {m L : ℝ}
    (hm : 0 < m) (hL : 0 ≤ L) (g : MaxwellGraphIncidence I E)
    (K : ℂ) (a b μ : Fin (I + E) → Fin 4)
    (P : List (Fin (I + E) × Fin (I + E)))
    {ok : (Fin I → MaxwellMomentum) → (Fin (I + E) → MaxwellMomentum) → Prop}
    (r : Routing g.inPort g.outPort ok) :
    ‖maxwellGraphPairingAmplitude g m L K a b μ P r‖ ≤
      (‖K‖ * (2 : ℝ) ^ P.length * (m⁻¹) ^ E) *
        ∏ i, lineWeight m L (r.matter i) := by
  have hp : ‖(P.map fun e => maxwellWickCovariance
      (r.photon e.1) (r.photon e.2) (μ e.1) (μ e.2)).prod‖ ≤
      (2 : ℝ) ^ P.length := by
    induction P with
    | nil => simp
    | cons e P ih =>
      simp only [List.map_cons, List.prod_cons, norm_mul, List.length_cons, pow_succ']
      exact mul_le_mul (maxwell_wick_covariance_bound _ _ _ _) ih
        (norm_nonneg _) (by norm_num)
  rw [maxwellGraphPairingAmplitude, norm_mul, norm_mul]
  apply (mul_le_mul (mul_le_mul_of_nonneg_left
    (maxwell_graph_vertex_product_bound hm hL g r.matter a b μ) (norm_nonneg K)) hp
      (norm_nonneg _) (mul_nonneg (norm_nonneg _) (mul_nonneg (pow_nonneg (inv_nonneg.mpr hm.le) _) (Finset.prod_nonneg fun i _ => lineWeight_nonnegative _ _ _)))).trans_eq
  ring

theorem maxwell_graph_absolute_sum {I E : ℕ} {m L : ℝ}
    (hm : 0 < m) (hL : 0 < L) (g : MaxwellGraphIncidence I E)
    (K : ℂ) (a b μ : Fin (I + E) → Fin 4)
    (P : List (Fin (I + E) × Fin (I + E)))
    (ok : (Fin I → MaxwellMomentum) → (Fin (I + E) → MaxwellMomentum) → Prop) :
    (∑' r : Routing g.inPort g.outPort ok,
      ENNReal.ofReal ‖maxwellGraphPairingAmplitude g m L K a b μ P r‖) < ⊤ := by
  let C := ‖K‖ * (2 : ℝ) ^ P.length * (m⁻¹) ^ E
  have hC : 0 ≤ C := by dsimp [C]; positivity
  obtain ⟨B, hB, hsum⟩ := routing_sum (a := g.inPort) (b := g.outPort) (ok := ok) hm
  apply lt_of_le_of_lt (b := ENNReal.ofReal C *
    ∑' r : Routing g.inPort g.outPort ok, routingMass m L r)
  · rw [← ENNReal.tsum_mul_left]
    apply ENNReal.tsum_le_tsum
    intro r
    apply (ENNReal.ofReal_le_ofReal (maxwell_graph_pairing_amplitude_bound
      hm hL.le g K a b μ P r)).trans_eq
    rw [ENNReal.ofReal_mul hC, ENNReal.ofReal_prod_of_nonneg]
    · rfl
    · exact fun i _ => lineWeight_nonnegative _ _ _
  · exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      ((hsum L hL).trans_lt ENNReal.ofReal_lt_top)

theorem maxwell_graph_summable {I E : ℕ} {m L : ℝ}
    (hm : 0 < m) (hL : 0 < L) (g : MaxwellGraphIncidence I E)
    (K : ℂ) (a b μ : Fin (I + E) → Fin 4)
    (P : List (Fin (I + E) × Fin (I + E)))
    (ok : (Fin I → MaxwellMomentum) → (Fin (I + E) → MaxwellMomentum) → Prop) :
    Summable (fun r : Routing g.inPort g.outPort ok =>
      maxwellGraphPairingAmplitude g m L K a b μ P r) := by
  have h := ENNReal.summable_toReal
    (maxwell_graph_absolute_sum hm hL g K a b μ P ok).ne
  have hn : Summable (fun r : Routing g.inPort g.outPort ok =>
      ‖maxwellGraphPairingAmplitude g m L K a b μ P r‖) := by
    simpa only [ENNReal.toReal_ofReal (norm_nonneg _)] using h
  exact hn.of_norm

theorem maxwell_graph_shared_depth {I E : ℕ} {m : ℝ} (hm : 0 < m)
    (g : MaxwellGraphIncidence I E) (K : ℂ) (a b μ : Fin (I + E) → Fin 4)
    (P : List (Fin (I + E) × Fin (I + E)))
    (ok : (Fin I → MaxwellMomentum) → (Fin (I + E) → MaxwellMomentum) → Prop)
    (ν : Measure ℝ) [IsFiniteMeasure ν]
    (moment : (∫⁻ L in Ioc (0 : ℝ) 1, ENNReal.ofReal ((L⁻¹) ^ (3 * I)) ∂ν) < ⊤) :
    (∫⁻ L in Ioi (0 : ℝ), ∑' r : Routing g.inPort g.outPort ok,
      ENNReal.ofReal ‖maxwellGraphPairingAmplitude g m L K a b μ P r‖ ∂ν) < ⊤ := by
  let C := ‖K‖ * (2 : ℝ) ^ P.length * (m⁻¹) ^ E
  have hC : 0 ≤ C := by dsimp [C]; positivity
  apply lt_of_le_of_lt (b := ∫⁻ L in Ioi (0 : ℝ), ENNReal.ofReal C *
    ∑' r : Routing g.inPort g.outPort ok, routingMass m L r ∂ν)
  · apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem (μ := ν) measurableSet_Ioi] with L hL
    rw [← ENNReal.tsum_mul_left]
    apply ENNReal.tsum_le_tsum
    intro r
    apply (ENNReal.ofReal_le_ofReal (maxwell_graph_pairing_amplitude_bound
      hm hL.le g K a b μ P r)).trans_eq
    rw [ENNReal.ofReal_mul hC, ENNReal.ofReal_prod_of_nonneg]
    · rfl
    · exact fun i _ => lineWeight_nonnegative _ _ _
  · rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (routing_shared_depth (a := g.inPort) (b := g.outPort) (ok := ok) hm ν moment)

end UV.ExpandedFredholm

run_cmd do
  if ← Lean.MonadLog.hasErrors then
    throwError "Maxwell graph-bound audit blocked by earlier source errors"
  let env ← Lean.getEnv
  let roots : Array Lean.Name := #[
    `UV.ExpandedFredholm.maxwell_dirac_vertex_coefficient_bound,
    `UV.ExpandedFredholm.maxwell_wick_covariance_bound,
    `UV.ExpandedFredholm.maxwell_vertex_cycle_product_bound,
    `UV.ExpandedFredholm.maxwell_closed_wick_pairing_expansion,
    `UV.ExpandedFredholm.maxwell_closed_pairing_reindex,
    `UV.ExpandedFredholm.maxwell_dirac_finite_coefficient_pairing_expansion,
    `UV.ExpandedFredholm.maxwell_dirac_finite_coefficient_ordered_pairings,
    `UV.ExpandedFredholm.maxwell_closed_pairing_amplitude_bound,
    `UV.ExpandedFredholm.maxwell_closed_graph_absolute_sum,
    `UV.ExpandedFredholm.maxwell_closed_graph_tuple_absolute_sum,
    `UV.ExpandedFredholm.maxwell_closed_graph_tuple_norm_summable,
    `UV.ExpandedFredholm.maxwell_closed_graph_tuple_summable,
    `UV.ExpandedFredholm.maxwell_matter_tuple_cutoff_cofinal,
    `UV.ExpandedFredholm.maxwell_closed_graph_cutoff_tendsto,
    `UV.ExpandedFredholm.maxwell_closed_graph_absolute_tail_tendsto,
    `UV.ExpandedFredholm.maxwell_closed_graph_uniform_tail_bound,
    `UV.ExpandedFredholm.maxwell_closed_graph_shared_depth,
    `UV.ExpandedFredholm.maxwell_closed_graph_tuple_shared_depth,
    `UV.ExpandedFredholm.maxwell_graph_vertex_product_bound,
    `UV.ExpandedFredholm.maxwell_graph_pairing_amplitude_bound,
    `UV.ExpandedFredholm.maxwell_graph_absolute_sum,
    `UV.ExpandedFredholm.maxwell_graph_summable,
    `UV.ExpandedFredholm.maxwell_graph_shared_depth]
  for name in roots do
    unless env.contains name do throwError "Missing Maxwell graph-bound root {name}"
  let names := env.constants.toList.filterMap fun (name, _) =>
    if (`UV).isPrefixOf name || name.toString.startsWith "_private.UV." then some name else none
  let action : Lean.CollectAxioms.M Unit := do
    for name in names do Lean.CollectAxioms.collect name
  let (_, state) := (action.run env).run {}
  for dependency in state.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains dependency do
      throwError "Unapproved Maxwell graph-bound axiom {dependency}"
  Lean.logInfo m!"Maxwell graph-bound roots passed: {roots.size}"
  Lean.logInfo m!"Maxwell graph-bound namespace audit passed: {names.length}"
  Lean.logInfo m!"Maxwell graph-bound transitive axioms: {state.axioms.toList}"
