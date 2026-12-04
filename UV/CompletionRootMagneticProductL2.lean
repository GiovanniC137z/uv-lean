import UV.ContinueOpeningGramTransport
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Lean.Util.CollectAxioms

/-! Actual product-L² transport from literal pure tensors. Fibre
coefficients are measurable Lebesgue integrals, with their L² bounds
proved using Cauchy--Schwarz and Fubini. A countable Hilbert basis on the
first factor proves totality, and hence supplies both an onto lift of a
unitary on the second factor and an onto basis transform on the first.

No product-to-Bochner-L² identification is assumed. All carriers below
are the scalar L² spaces of the displayed product measures.
-/

noncomputable section
open MeasureTheory MeasureTheory.Measure Filter Set
open scoped InnerProductSpace ComplexConjugate

namespace UV.RootMagneticProductL2

variable {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
  (μ : Measure X) (ν : Measure Y) (κ : Measure Z)
  [SFinite μ] [SFinite ν] [SFinite κ]

abbrev ProductL2 := Lp ℂ 2 (μ.prod ν)

theorem integral_square_norm {A : Type*} [MeasurableSpace A] {ρ : Measure A}
    (f : Lp ℂ 2 ρ) : (∫ x, ‖f x‖ ^ 2 ∂ρ) = ‖f‖ ^ 2 := by
  have h := congrArg Complex.re (L2.inner_def (𝕜 := ℂ) f f)
  change RCLike.re ⟪f, f⟫_ℂ = RCLike.re (∫ x, ⟪f x, f x⟫_ℂ ∂ρ) at h
  rw [← integral_re (L2.integrable_inner f f)] at h
  simpa only [← @norm_sq_eq_re_inner ℂ] using h.symm

omit [SFinite μ] [SFinite ν] in
private theorem pureTensor_mem (u : Lp ℂ 2 μ) (v : Lp ℂ 2 ν) :
    MemLp (fun p : X × Y => u p.1 * v p.2) 2 (μ.prod ν) := by
  have hm : Measurable (fun p : X × Y => u p.1 * v p.2) :=
    ((Lp.stronglyMeasurable u).measurable.comp measurable_fst).mul
      ((Lp.stronglyMeasurable v).measurable.comp measurable_snd)
  apply (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mpr
  have hu := (Lp.memLp u).integrable_norm_pow (p := 2) (by norm_num)
  have hv := (Lp.memLp v).integrable_norm_pow (p := 2) (by norm_num)
  simpa only [norm_mul, mul_pow] using hu.mul_prod hv

def pureTensor (u : Lp ℂ 2 μ) (v : Lp ℂ 2 ν) : ProductL2 μ ν :=
  (pureTensor_mem μ ν u v).toLp _

omit [SFinite μ] [SFinite ν] in
theorem pureTensor_ae (u : Lp ℂ 2 μ) (v : Lp ℂ 2 ν) :
    ⇑(pureTensor μ ν u v) =ᵐ[μ.prod ν] fun p => u p.1 * v p.2 :=
  MemLp.coeFn_toLp _

/-- The full complex Gram factorization for actual product-space vectors. -/
theorem pureTensor_inner (u a : Lp ℂ 2 μ) (v b : Lp ℂ 2 ν) :
    ⟪pureTensor μ ν u v, pureTensor μ ν a b⟫_ℂ =
      ⟪u, a⟫_ℂ * ⟪v, b⟫_ℂ := by
  rw [L2.inner_def, L2.inner_def, L2.inner_def]
  calc
    _ = ∫ p : X × Y, ⟪u p.1, a p.1⟫_ℂ * ⟪v p.2, b p.2⟫_ℂ ∂μ.prod ν := by
      apply integral_congr_ae
      filter_upwards [pureTensor_ae μ ν u v, pureTensor_ae μ ν a b] with p hp hq
      rw [hp, hq]
      simp only [RCLike.inner_apply, map_mul]
      ring
    _ = _ := integral_prod_mul (μ := μ) (ν := ν) (fun x => ⟪u x, a x⟫_ℂ) (fun y => ⟪v y, b y⟫_ℂ)

/-- Almost every spatial fibre is an actual L² vector. -/
theorem section_mem (F : ProductL2 μ ν) :
    ∀ᵐ y ∂ν, MemLp (fun x => F (x, y)) 2 μ := by
  have hI := (Lp.memLp F).integrable_norm_pow (p := 2) (by norm_num)
  filter_upwards [hI.prod_left_ae] with y hy
  exact (memLp_two_iff_integrable_sq_norm
    (((Lp.stronglyMeasurable F).measurable.comp
      (measurable_id.prodMk measurable_const)).aestronglyMeasurable)).mpr hy

def coefficientRaw (u : Lp ℂ 2 μ) (F : ProductL2 μ ν) (y : Y) : ℂ :=
  ∫ x, conj (u x) * F (x, y) ∂μ

omit [SFinite ν] in
theorem coefficientRaw_measurable (u : Lp ℂ 2 μ) (F : ProductL2 μ ν) :
    Measurable (coefficientRaw μ ν u F) := by
  have hm : Measurable (fun p : Y × X => conj (u p.2) * F (p.2, p.1)) :=
    (Complex.continuous_conj.measurable.comp ((Lp.stronglyMeasurable u).measurable.comp measurable_snd)).mul
      ((Lp.stronglyMeasurable F).measurable.comp measurable_swap)
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

omit [SFinite μ] [SFinite ν] in
theorem coefficientRaw_eq_inner (u : Lp ℂ 2 μ) (F : ProductL2 μ ν)
    {y : Y} (hy : MemLp (fun x => F (x, y)) 2 μ) :
    coefficientRaw μ ν u F y = ⟪u, hy.toLp (fun x => F (x, y))⟫_ℂ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hy.coeFn_toLp] with x hx
  rw [hx, RCLike.inner_apply, mul_comm]

private theorem coefficientRaw_square_bound (u : Lp ℂ 2 μ) (F : ProductL2 μ ν) :
    ∀ᵐ y ∂ν, ‖coefficientRaw μ ν u F y‖ ^ 2 ≤
      ‖u‖ ^ 2 * ∫ x, ‖F (x, y)‖ ^ 2 ∂μ := by
  filter_upwards [section_mem μ ν F] with y hy
  let f := hy.toLp (fun x => F (x, y))
  rw [coefficientRaw_eq_inner μ ν u F hy]
  have h := pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm (𝕜 := ℂ) u f) 2
  rw [mul_pow, ← integral_square_norm f] at h
  have he : (∫ x, ‖f x‖ ^ 2 ∂μ) = ∫ x, ‖F (x, y)‖ ^ 2 ∂μ :=
    integral_congr_ae (hy.coeFn_toLp.mono (fun _ e => congrArg (fun z : ℂ => ‖z‖ ^ 2) e))
  exact h.trans_eq (congrArg (‖u‖ ^ 2 * ·) he)

theorem coefficientRaw_mem (u : Lp ℂ 2 μ) (F : ProductL2 μ ν) :
    MemLp (coefficientRaw μ ν u F) 2 ν := by
  apply (memLp_two_iff_integrable_sq_norm
    (coefficientRaw_measurable μ ν u F).aestronglyMeasurable).mpr
  have hI := (Lp.memLp F).integrable_norm_pow (p := 2) (by norm_num)
  apply (hI.integral_prod_right.const_mul (‖u‖ ^ 2)).mono'
    (((coefficientRaw_measurable μ ν u F).norm.pow_const 2).aestronglyMeasurable)
  filter_upwards [coefficientRaw_square_bound μ ν u F] with y hy
  simpa only [Real.norm_of_nonneg (sq_nonneg _)] using hy

def coefficient (u : Lp ℂ 2 μ) (F : ProductL2 μ ν) : Lp ℂ 2 ν :=
  (coefficientRaw_mem μ ν u F).toLp _

theorem coefficient_ae (u : Lp ℂ 2 μ) (F : ProductL2 μ ν) :
    ⇑(coefficient μ ν u F) =ᵐ[ν] coefficientRaw μ ν u F :=
  MemLp.coeFn_toLp _

/-- Fubini identifies the adjoint fibre coefficient on the full product L². -/
theorem pureTensor_inner_coefficient (u : Lp ℂ 2 μ) (v : Lp ℂ 2 ν)
    (F : ProductL2 μ ν) :
    ⟪pureTensor μ ν u v, F⟫_ℂ = ⟪v, coefficient μ ν u F⟫_ℂ := by
  have he : (fun p : X × Y => ⟪pureTensor μ ν u v p, F p⟫_ℂ) =ᵐ[μ.prod ν]
      fun p => conj (v p.2) * (conj (u p.1) * F p) := by
    filter_upwards [pureTensor_ae μ ν u v] with p hp
    rw [hp, RCLike.inner_apply, map_mul]
    ring
  have hI := (L2.integrable_inner (𝕜 := ℂ) (pureTensor μ ν u v) F).congr he
  calc
    _ = ∫ p : X × Y, conj (v p.2) * (conj (u p.1) * F p) ∂μ.prod ν :=
      integral_congr_ae he
    _ = ∫ y, conj (v y) * coefficientRaw μ ν u F y ∂ν := by
      rw [integral_prod_symm _ hI]
      apply integral_congr_ae
      filter_upwards with y
      rw [integral_const_mul]
      rfl
    _ = _ := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [coefficient_ae μ ν u F] with y hy
      rw [hy, RCLike.inner_apply, mul_comm]

theorem pureTensor_inner_second_integral (u : Lp ℂ 2 μ) (v : Lp ℂ 2 ν)
    (F : ProductL2 μ ν) :
    ⟪pureTensor μ ν u v, F⟫_ℂ =
      ∫ x, conj (u x) * (∫ y, conj (v y) * F (x, y) ∂ν) ∂μ := by
  have he : (fun p : X × Y => ⟪pureTensor μ ν u v p, F p⟫_ℂ) =ᵐ[μ.prod ν]
      fun p => conj (u p.1) * (conj (v p.2) * F p) := by
    filter_upwards [pureTensor_ae μ ν u v] with p hp
    rw [hp, RCLike.inner_apply, map_mul]
    ring
  have hI := (L2.integrable_inner (𝕜 := ℂ) (pureTensor μ ν u v) F).congr he
  calc
    _ = ∫ p : X × Y, conj (u p.1) * (conj (v p.2) * F p) ∂μ.prod ν :=
      integral_congr_ae he
    _ = _ := by
      rw [integral_prod _ hI]
      apply integral_congr_ae
      filter_upwards with x
      rw [integral_const_mul]

/-- Countable basis fibres are total in the literal product L² space. -/
theorem basis_tensors_total (B : HilbertBasis ℕ ℂ (Lp ℂ 2 μ)) :
    Dense (Submodule.span ℂ (range (fun p : ℕ × Lp ℂ 2 ν =>
      pureTensor μ ν (B p.1) p.2)) : Set (ProductL2 μ ν)) := by
  apply Submodule.dense_iff_topologicalClosure_eq_top.mpr
  rw [Submodule.topologicalClosure_eq_top_iff]
  apply le_antisymm ?_ bot_le
  intro F hF
  rw [Submodule.mem_bot]
  have hCoefficient (n : ℕ) : coefficient μ ν (B n) F = 0 := by
    apply (inner_self_eq_zero (𝕜 := ℂ)).mp
    rw [← pureTensor_inner_coefficient μ ν]
    apply Submodule.inner_right_of_mem_orthogonal (hv := hF)
    exact Submodule.subset_span ⟨(n, coefficient μ ν (B n) F), rfl⟩
  have hZero : ∀ᵐ y ∂ν, ∀ n : ℕ, coefficientRaw μ ν (B n) F y = 0 := by
    apply ae_all_iff.mpr
    intro n
    exact (coefficient_ae μ ν (B n) F).symm.trans
      ((Lp.eq_zero_iff_ae_eq_zero.mp (hCoefficient n)))
  have hSections : ∀ᵐ y ∂ν, ∀ᵐ x ∂μ, F (x, y) = 0 := by
    filter_upwards [section_mem μ ν F, hZero] with y hy hZeroY
    let f := hy.toLp (fun x => F (x, y))
    have hf : f = 0 := by
      apply B.repr.injective
      rw [map_zero]
      ext n
      change B.repr f n = 0
      rw [B.repr_apply_apply]
      exact (coefficientRaw_eq_inner μ ν (B n) F hy).symm.trans (hZeroY n)
    exact hy.coeFn_toLp.symm.trans (Lp.eq_zero_iff_ae_eq_zero.mp hf)
  apply Lp.eq_zero_iff_ae_eq_zero.mpr
  have hMeas : MeasurableSet {p : X × Y | F p = 0} :=
    measurableSet_eq_fun (Lp.stronglyMeasurable F).measurable measurable_const
  exact (ae_prod_iff_ae_ae hMeas).mpr ((ae_ae_comm hMeas).mpr hSections)

theorem pure_tensors_total (B : HilbertBasis ℕ ℂ (Lp ℂ 2 μ)) :
    Dense (Submodule.span ℂ (range (fun p : Lp ℂ 2 μ × Lp ℂ 2 ν =>
      pureTensor μ ν p.1 p.2)) : Set (ProductL2 μ ν)) := by
  apply (basis_tensors_total μ ν B).mono
  apply Submodule.span_mono
  rintro _ ⟨⟨n, v⟩, rfl⟩
  exact ⟨(B n, v), rfl⟩

theorem eq_of_pureTensor_inner (B : HilbertBasis ℕ ℂ (Lp ℂ 2 μ))
    (F G : ProductL2 μ ν)
    (h : ∀ (u : Lp ℂ 2 μ) (v : Lp ℂ 2 ν),
      ⟪pureTensor μ ν u v, F⟫_ℂ = ⟪pureTensor μ ν u v, G⟫_ℂ) : F = G := by
  let S := Submodule.span ℂ (range (fun p : Lp ℂ 2 μ × Lp ℂ 2 ν =>
    pureTensor μ ν p.1 p.2))
  have hOrth : F - G ∈ Sᗮ := by
    apply (Submodule.mem_orthogonal S (F - G)).mpr
    intro u hu
    induction hu using Submodule.span_induction with
    | mem u hu =>
        obtain ⟨⟨a, c⟩, rfl⟩ := hu
        rw [inner_sub_right, h a c, sub_self]
    | zero => simp
    | add u v hu hv ihu ihv => simp only [inner_add_left, ihu, ihv, add_zero]
    | smul c u hu ihu => simp only [inner_smul_left, ihu, mul_zero]
  have hBot : Sᗮ = ⊥ :=
    Submodule.topologicalClosure_eq_top_iff.mp
      (Submodule.dense_iff_topologicalClosure_eq_top.mp (pure_tensors_total μ ν B))
  rw [hBot, Submodule.mem_bot] at hOrth
  exact sub_eq_zero.mp hOrth

/-- A dense family in the second factor suffices for tensor totality.
In particular, the amplitudes may be actual compact smooth functions. -/
theorem basis_tensors_total_of_denseRange {A : Type*}
    (B : HilbertBasis ℕ ℂ (Lp ℂ 2 μ)) (v : A → Lp ℂ 2 ν) (hv : DenseRange v) :
    Dense (Submodule.span ℂ (range (fun p : ℕ × A =>
      pureTensor μ ν (B p.1) (v p.2))) : Set (ProductL2 μ ν)) := by
  apply Submodule.dense_iff_topologicalClosure_eq_top.mpr
  rw [Submodule.topologicalClosure_eq_top_iff]
  apply le_antisymm ?_ bot_le
  intro F hF
  have hAll (n : ℕ) (u : Lp ℂ 2 ν) :
      ⟪u, coefficient μ ν (B n) F⟫_ℂ = 0 := by
    refine hv.induction_on (p := fun z => ⟪z, coefficient μ ν (B n) F⟫_ℂ = 0) u ?_ ?_
    · exact isClosed_eq (continuous_id.inner continuous_const) continuous_const
    intro a
    rw [← pureTensor_inner_coefficient μ ν]
    apply Submodule.inner_right_of_mem_orthogonal (hv := hF)
    exact Submodule.subset_span ⟨(n, a), rfl⟩
  let S := Submodule.span ℂ (range (fun p : ℕ × Lp ℂ 2 ν =>
    pureTensor μ ν (B p.1) p.2))
  have hOrth : F ∈ Sᗮ := by
    apply (Submodule.mem_orthogonal S F).mpr
    intro u hu
    induction hu using Submodule.span_induction with
    | mem u hu =>
        obtain ⟨⟨n, a⟩, rfl⟩ := hu
        rw [pureTensor_inner_coefficient]
        exact hAll n a
    | zero => simp
    | add u w hu hw ihu ihw => simp only [inner_add_left, ihu, ihw, add_zero]
    | smul c u hu ihu => simp only [inner_smul_left, ihu, mul_zero]
  have hBot : Sᗮ = ⊥ :=
    Submodule.topologicalClosure_eq_top_iff.mp
      (Submodule.dense_iff_topologicalClosure_eq_top.mp (basis_tensors_total μ ν B))
  rw [hBot] at hOrth
  exact hOrth

/-- A constructed unitary on one factor lifts to the actual product L²,
with its action on every literal pure tensor fixed explicitly. -/
theorem right_unitary_exists (B : HilbertBasis ℕ ℂ (Lp ℂ 2 μ))
    (U : Lp ℂ 2 ν ≃ₗᵢ[ℂ] Lp ℂ 2 κ) :
    ∃ W : ProductL2 μ ν ≃ₗᵢ[ℂ] ProductL2 μ κ,
      ∀ (u : Lp ℂ 2 μ) (v : Lp ℂ 2 ν),
        W (pureTensor μ ν u v) = pureTensor μ κ u (U v) := by
  let s := fun p : Lp ℂ 2 μ × Lp ℂ 2 ν => pureTensor μ ν p.1 p.2
  let t := fun p : Lp ℂ 2 μ × Lp ℂ 2 ν => pureTensor μ κ p.1 (U p.2)
  have hs : Dense (Submodule.span ℂ (range s) : Set (ProductL2 μ ν)) :=
    pure_tensors_total μ ν B
  have ht : Dense (Submodule.span ℂ (range t) : Set (ProductL2 μ κ)) := by
    apply (pure_tensors_total μ κ B).mono
    apply Submodule.span_mono
    rintro _ ⟨⟨u, v⟩, rfl⟩
    refine ⟨(u, U.symm v), ?_⟩
    change pureTensor μ κ u (U (U.symm v)) = _
    rw [U.apply_symm_apply]
  obtain ⟨W, hW⟩ := UV.opening_gram_transport s t hs ht (fun p q => by
    dsimp [s, t]
    rw [pureTensor_inner, pureTensor_inner, U.inner_map_map])
  exact ⟨W, fun u v => hW (u, v)⟩

def rightUnitary (B : HilbertBasis ℕ ℂ (Lp ℂ 2 μ))
    (U : Lp ℂ 2 ν ≃ₗᵢ[ℂ] Lp ℂ 2 κ) : ProductL2 μ ν ≃ₗᵢ[ℂ] ProductL2 μ κ :=
  Classical.choose (right_unitary_exists μ ν κ B U)

theorem rightUnitary_pureTensor (B : HilbertBasis ℕ ℂ (Lp ℂ 2 μ))
    (U : Lp ℂ 2 ν ≃ₗᵢ[ℂ] Lp ℂ 2 κ) (u : Lp ℂ 2 μ) (v : Lp ℂ 2 ν) :
    rightUnitary μ ν κ B U (pureTensor μ ν u v) = pureTensor μ κ u (U v) :=
  Classical.choose_spec (right_unitary_exists μ ν κ B U) u v

/-- Two actual countable fibre bases induce an onto basis transform over
an arbitrary sigma-finite continuum measure. -/
theorem basis_unitary_exists (B : HilbertBasis ℕ ℂ (Lp ℂ 2 μ))
    (D : HilbertBasis ℕ ℂ (Lp ℂ 2 κ)) :
    ∃ W : ProductL2 μ ν ≃ₗᵢ[ℂ] ProductL2 κ ν,
      ∀ (n : ℕ) (v : Lp ℂ 2 ν),
        W (pureTensor μ ν (B n) v) = pureTensor κ ν (D n) v := by
  let s := fun p : ℕ × Lp ℂ 2 ν => pureTensor μ ν (B p.1) p.2
  let t := fun p : ℕ × Lp ℂ 2 ν => pureTensor κ ν (D p.1) p.2
  obtain ⟨W, hW⟩ := UV.opening_gram_transport s t
    (basis_tensors_total μ ν B) (basis_tensors_total κ ν D) (fun p q => by
      dsimp [s, t]
      rw [pureTensor_inner, pureTensor_inner,
        orthonormal_iff_ite.mp B.orthonormal, orthonormal_iff_ite.mp D.orthonormal])
  exact ⟨W, fun n v => hW (n, v)⟩

def basisUnitary (B : HilbertBasis ℕ ℂ (Lp ℂ 2 μ))
    (D : HilbertBasis ℕ ℂ (Lp ℂ 2 κ)) : ProductL2 μ ν ≃ₗᵢ[ℂ] ProductL2 κ ν :=
  Classical.choose (basis_unitary_exists μ ν κ B D)

theorem basisUnitary_pureTensor (B : HilbertBasis ℕ ℂ (Lp ℂ 2 μ))
    (D : HilbertBasis ℕ ℂ (Lp ℂ 2 κ)) (n : ℕ) (v : Lp ℂ 2 ν) :
    basisUnitary μ ν κ B D (pureTensor μ ν (B n) v) = pureTensor κ ν (D n) v :=
  Classical.choose_spec (basis_unitary_exists μ ν κ B D) n v

/-- The constructed product basis transform preserves every actual fibre
coefficient as an equality in continuum L². -/
theorem basisUnitary_coefficient (B : HilbertBasis ℕ ℂ (Lp ℂ 2 μ))
    (D : HilbertBasis ℕ ℂ (Lp ℂ 2 κ)) (F : ProductL2 μ ν) (n : ℕ) :
    coefficient κ ν (D n) (basisUnitary μ ν κ B D F) = coefficient μ ν (B n) F := by
  apply ext_inner_left ℂ
  intro v
  rw [← pureTensor_inner_coefficient, ← pureTensor_inner_coefficient,
    ← basisUnitary_pureTensor μ ν κ B D n v]
  exact (basisUnitary μ ν κ B D).inner_map_map _ _

end UV.RootMagneticProductL2

run_cmd do
  if ← Lean.MonadLog.hasErrors then
    throwError "Earlier source errors prevent the product L2 transport proof audit"
  let env ← Lean.getEnv
  let roots : Array Lean.Name := #[
    `UV.RootMagneticProductL2.pureTensor_ae,
    `UV.RootMagneticProductL2.pureTensor_inner,
    `UV.RootMagneticProductL2.section_mem,
    `UV.RootMagneticProductL2.coefficientRaw_measurable,
    `UV.RootMagneticProductL2.coefficientRaw_eq_inner,
    `UV.RootMagneticProductL2.coefficientRaw_mem,
    `UV.RootMagneticProductL2.pureTensor_inner_coefficient,
    `UV.RootMagneticProductL2.pureTensor_inner_second_integral,
    `UV.RootMagneticProductL2.basis_tensors_total,
    `UV.RootMagneticProductL2.pure_tensors_total,
    `UV.RootMagneticProductL2.eq_of_pureTensor_inner,
    `UV.RootMagneticProductL2.basis_tensors_total_of_denseRange,
    `UV.RootMagneticProductL2.right_unitary_exists,
    `UV.RootMagneticProductL2.rightUnitary_pureTensor,
    `UV.RootMagneticProductL2.basis_unitary_exists,
    `UV.RootMagneticProductL2.basisUnitary_pureTensor,
    `UV.RootMagneticProductL2.basisUnitary_coefficient
  ]
  for name in roots do
    unless env.contains name do throwError "Missing product L2 transport theorem {name}"
  let names := env.constants.toList.filterMap fun (name, _) =>
    if (`UV.RootMagneticProductL2).isPrefixOf name ||
        name.toString.startsWith "_private.UV.CompletionRootMagneticProductL2"
      then some name else none
  let action : Lean.CollectAxioms.M Unit := do
    for name in names do Lean.CollectAxioms.collect name
  let (_, state) := (action.run env).run {}
  let allowed : Array Lean.Name := #[`propext, `Classical.choice, `Quot.sound]
  for name in state.axioms do
    unless allowed.contains name do throwError "Unapproved product L2 transport axiom {name}"
  Lean.logInfo m!"Product L2 transport public roots: {roots.size}"
  Lean.logInfo m!"Product L2 transport compiled declarations: {names.length}"
  Lean.logInfo m!"Product L2 transport transitive axioms: {state.axioms.toList}"
