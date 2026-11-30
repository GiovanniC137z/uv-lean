import UV.ThermalDuhamelDiagonal
import UV.ThermalDuhamelSimplex

/-! The longest-interval estimate on the untruncated countable spectrum
for the finite-box pair-fermion trace remainder (manuscript proof of
the pair-fermion theorem). The input consists of spectral heat kernels
and their bounded regularized insertions W exp(-tH). -/

noncomputable section
namespace UV.ThermalPair.Duhamel
open Real Set MeasureTheory
open scoped ComplexInnerProductSpace
variable {H ι κ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [Nontrivial H] {n : ℕ} {β C Z : ℝ}

/-- Reserve this much of the longest of n+1 gaps for the Gibbs trace. -/
def reserve (n : ℕ) (β : ℝ) : ℝ := β/(2*(n+1))

def gapCost (n : ℕ) (C : ℝ) (s : ℝ) : Fin (n+1) → ℝ :=
  Fin.snoc (fun _ => C*(1+(sqrt s)⁻¹)) C

/-- At times s>0 these are the bounded extensions of the n inserted heat
operators and the final plain evolution. Distinct spectral bases at
different gaps allow an interacting propagator at the remainder endpoint. -/
structure Blocks (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (ι : Type*) (n : ℕ) (β C Z : ℝ) where
  factor : Fin (n+1) → ℝ → Op H
  heat : Fin (n+1) → ℝ → Op H
  split : ∀ i s τ, 0<s → 0<τ → s+τ≤β → factor i (s+τ)=factor i s*heat i τ
  basis : Fin (n+1) → HilbertBasis ι ℂ H
  energy : Fin (n+1) → ι → ℝ
  spectral : ∀ i a, heat i (reserve n β) (basis i a) =
    (exp (-reserve n β*energy i a):ℂ) • basis i a
  gibbs : ∀ i, Summable (fun a => exp (-reserve n β*energy i a))
  partition : ∀ i, (∑' a, exp (-reserve n β*energy i a))≤Z
  regularized : ∀ i s, 0<s → s≤β → ‖factor i s‖≤gapCost n C s i

def Blocks.timeWord (F : Blocks H ι n β C Z) (t : Fin n → ℝ) : Op H :=
  word (fun j => F.factor j (gaps β t j))

/-- Reserve one heat block in the longest interval, allowing different
spectral index types and any fixed ordering of the gaps. -/
theorem permuted_longest_interval_nuclear {J : Fin (n+1) → Type*}
    (F : Fin (n+1) → ℝ → Op H) (e : Equiv.Perm (Fin (n+1)))
    (hβ : 0<β) (hC : 0≤C) (hz : 0≤Z)
    (regularized : ∀ i s, 0<s → s≤β → ‖F i s‖≤gapCost n C s i)
    (reserved : ∀ i s, 0<s → s+reserve n β≤β →
      NuclearCost (J i) (F i (s+reserve n β)) (Z*‖F i s‖))
    (t : Fin n → ℝ) (ht : t∈simplex n β) :
    ∃ j, NuclearCost (J j) (word (fun i => F (e i) (gaps β t (e i))))
      (Z*C^(n+1)*∏ i, short (t i)) := by
  let d := gaps β t
  let τ := reserve n β
  let w : Fin (n+1) → ℝ := Fin.snoc (α := fun _ => ℝ) (fun i => C*short (t i)) C
  obtain ⟨hpos,j,hj⟩ := longest_gap ht
  have hsum : ∑ i, d i=β := by rw [Fin.sum_univ_castSucc]; simp [d,gaps]
  have upper (i) : d i≤β := hsum ▸ Finset.single_le_sum (f:=d)
    (fun k _ => (hpos k).le) (Finset.mem_univ i)
  have htau : 0<τ := by dsimp [τ,reserve]; positivity
  have half : τ≤d j/2 := by
    have eq : τ = (β/(n+1))/2 := by dsimp [τ,reserve]; rw [div_div, mul_comm (2:ℝ)]
    rw [eq]; simpa only [d] using div_le_div_of_nonneg_right hj (by norm_num : (0:ℝ)≤2)
  have wpos (i) : 0≤w i := Fin.lastCases (by simpa [w] using hC)
    (fun a => by simp [w,short]; positivity) i
  have factorBound (i) (s : ℝ) (small : d i/2≤s) (large : s≤d i) : ‖F i s‖≤w i := by
    have sp : 0<s := (half_pos (hpos i)).trans_le small
    apply (regularized i s sp (large.trans (upper i))).trans
    revert small
    refine Fin.lastCases ?_ (fun a => ?_) i
    · simp [gapCost,w]
    · simp only [d,gaps,Fin.snoc_castSucc,gapCost,w,short]
      intro ha
      apply mul_le_mul_of_nonneg_left _ hC
      apply add_le_add_left
      exact inv_anti₀ (sqrt_pos.mpr (half_pos (ht.1 a))) (sqrt_le_sqrt ha)
  have cut : NuclearCost (J j) (F j (d j)) (Z*w j) := by
    have h := reserved j (d j-τ) (by linarith [hpos j]) (by simpa [τ] using upper j)
    change NuclearCost (J j) (F j (d j-τ+τ)) _ at h
    rw [sub_add_cancel] at h
    exact h.mono (mul_le_mul_of_nonneg_left (factorBound j _ (by linarith) (by linarith)) hz)
  have h := word_nuclear hz (fun i => F (e i) (d (e i))) (fun i => w (e i)) (e.symm j)
    (fun i => wpos (e i)) (fun i _ => factorBound (e i) _ (by linarith [hpos (e i)]) le_rfl)
    (by simpa only [Equiv.apply_symm_apply] using cut)
  refine ⟨j,h.mono ?_⟩
  rw [Equiv.prod_comp,Fin.prod_univ_castSucc]
  simp only [w,Fin.snoc_castSucc,Fin.snoc_last,Finset.prod_mul_distrib,Finset.prod_const,
    Finset.card_univ,Fintype.card_fin,pow_succ]
  exact le_of_eq (by ring)

theorem longest_interval_nuclear (F : Blocks H ι n β C Z)
    (hβ : 0<β) (hC : 0≤C) (t : Fin n → ℝ) (ht : t∈simplex n β) :
    NuclearCost ι (F.timeWord t) (Z*C^(n+1)*∏ i, short (t i)) := by
  have hp : 0<reserve n β := by dsimp [reserve]; positivity
  have hz : 0≤Z := (tsum_nonneg (fun _ => (exp_pos _).le)).trans (F.partition 0)
  have cut (i : Fin (n+1)) (s : ℝ) (hs : 0<s) (hu : s+reserve n β≤β) :
      NuclearCost ι (F.factor i (s+reserve n β)) (Z*‖F.factor i s‖) := by
    rw [F.split i s (reserve n β) hs hp hu]
    have spec := (heat_nuclear (F.basis i) _ (F.energy i) _ (F.spectral i) (F.gibbs i)).mono (F.partition i)
    simpa only [mul_one,norm_one,mul_comm Z] using spec.sandwich (F.factor i s) 1
  obtain ⟨_,h⟩ := permuted_longest_interval_nuclear (J := fun _ => ι) F.factor
    (Equiv.refl _) hβ hC hz F.regularized cut t ht
  exact h

/-- Uniform on the fixed-box simplex. It depends only on the common trace
bound and the uniform insertion bound, including for bounded real couplings. -/
def remainderConstant (n : ℕ) (β C Z : ℝ) : ℝ :=
  Z*C^(n+1)*(∫ t in simplex n β, ∏ i, short (t i))

/-- Integrate the actual full trace of the ordered word. Weak measurability
of individual diagonal entries suffices; no uniform truncation in the
number of thermally accessible states is used. -/
theorem integrated_trace_remainder [Countable κ] (a : HilbertBasis κ ℂ H)
    (F : Blocks H ι n β C Z) (hβ : 0<β) (hC : 0≤C) (g : ℝ)
    (meas : ∀ i, AEStronglyMeasurable (fun t => ⟪a i,F.timeWord t (a i)⟫)
      (volume.restrict (simplex n β))) :
    IntegrableOn (fun t => diagonalTrace a (F.timeWord t)) (simplex n β) ∧
    ‖((-g:ℝ):ℂ)^n*(∫ t in simplex n β, diagonalTrace a (F.timeWord t))‖ ≤
      |g|^n*remainderConstant n β C Z := by
  let μ : Measure (Fin n → ℝ) := volume.restrict (simplex n β)
  let f := fun t => diagonalTrace a (F.timeWord t)
  let B := fun t : Fin n → ℝ => Z*C^(n+1)*(∏ i, short (t i))
  have hB : Integrable B μ := (simplex_short_integrable n hβ).const_mul _
  have mem : ∀ᵐ t ∂μ, t∈simplex n β := ae_restrict_mem (simplex_measurable n β)
  have di (t) (ht : t∈simplex n β) := (longest_interval_nuclear F hβ hC t ht).diagonal a
  have hf : AEStronglyMeasurable f μ := by
    apply aestronglyMeasurable_of_tendsto_ae (Filter.atTop : Filter (Finset κ))
      (f := fun S t => ∑ i ∈ S, ⟪a i,F.timeWord t (a i)⟫)
    · exact fun S => S.aestronglyMeasurable_fun_sum (fun i _ => meas i)
    · filter_upwards [mem] with t ht
      exact (di t ht).1.of_norm.hasSum
  have bnd : ∀ᵐ t ∂μ, ‖f t‖≤B t := by
    filter_upwards [mem] with t ht
    exact (norm_tsum_le_tsum_norm (di t ht).1).trans (di t ht).2
  refine ⟨hB.mono' hf bnd,?_⟩
  rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_neg]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg (abs_nonneg _) _)
  have hi := norm_integral_le_of_norm_le hB bnd
  simpa only [μ,f,B,remainderConstant,integral_const_mul] using hi

omit [Nontrivial H] in
/-- Supply the reserved Gibbs sum and its numerical majorant by the
fixed-torus free Fock comparison, allowing arbitrary interacting multiplicities. -/
theorem reserved_free_fock_bound (b : HilbertBasis FreeOccupation ℂ H) (a : HilbertBasis ι ℂ H)
    {d m : ℝ} (hd : 0<d) (hm : 0<m) (hβ : 0<β) (cost : ℝ) (E : ι → ℝ)
    (dom : ∀ i, Summable (fun j => ‖⟪b j,a i⟫‖^2*(freeEnergy d m j/2)))
    (form : ∀ i, (∑' j, ‖⟪b j,a i⟫‖^2*(freeEnergy d m j/2))-cost≤E i) :
    Summable (fun i => exp (-reserve n β*E i)) ∧
      (∑' i, exp (-reserve n β*E i)) ≤ exp (reserve n β*cost)*
        (∑' j, exp (-(reserve n β/2)*freeEnergy d m j)) := by
  have hp : 0<reserve n β := by dsimp [reserve]; positivity
  have eq (j) : -reserve n β*(freeEnergy d m j/2) = -(reserve n β/2)*freeEnergy d m j := by ring
  have base := free_reference_gibbs hd hm (half_pos hp)
  have bm : Summable (fun j => exp (-reserve n β*(freeEnergy d m j/2))) := by simpa only [eq] using base
  simpa only [eq] using thermal_trace_of_form b a hp cost (fun j => freeEnergy d m j/2) E bm dom form

end UV.ThermalPair.Duhamel
