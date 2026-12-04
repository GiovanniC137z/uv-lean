import UV.ExpandedNormalWordMixedKernel
import UV.ExpandedNormalWordIntegralNeutral
import UV.ExpandedNormalWordChargePaths
import UV.ExpandedNormalWordExponentialSums
import UV.ExpandedNormalWordGreenEstimates
import UV.ExpandedNormalWordIntegralRadialMeasure
import UV.ExpandedNormalWordIntegralRadial
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import UV.ContinueRoughCurvatureAngular
import UV.ExpandedNormalWordNeutralRadial
import UV.ExpandedNormalWordNeutralGreen
import Lean.Util.CollectAxioms

/-! Normal-word Green criteria, finite-duration comparison transfer, and angular
amplitude estimates. The five corrected, previously uncompiled component
bodies are preserved in separate closed sections. This consolidation changes
module layout only; finite-duration hypotheses remain explicit. -/

noncomputable section

namespace UV.ExpandedNormalWord

section CompletionContraction

/-! Consolidated normal-word proofs. Each initial draft retains its own
closed section so local variables and open namespaces do not leak. -/

section BlockAndOffsetAlgebra

/-! Exact block grouping and elementary offset comparisons for charged
contraction. No analytic contraction estimate is assumed here.
-/

open Real MeasureTheory Set
open scoped BigOperators


variable {V B : Type*} [Fintype V] [Fintype B] [DecidableEq B]

def contractedExponent (a : V → ℝ) (block : V → B) (b : B) : ℝ :=
  1 + ∑ v, if block v = b then a v else 0

theorem rpow_product_grouped (a : V → ℝ) (block : V → B)
    (y : B → ℝ) (hy : ∀ b, 0 < y b) :
    (∏ v, (y (block v)) ^ a v) =
      ∏ b, (y b) ^ (contractedExponent a block b - 1) := by
  classical
  have hd (b : B) : contractedExponent a block b - 1 =
      ∑ v, if block v = b then a v else 0 := by
    unfold contractedExponent
    ring
  simp_rw [hd]
  symm
  calc
    _ = ∏ b, ∏ v, if block v = b then (y b) ^ a v else 1 := by
      apply Finset.prod_congr rfl
      intro b _
      rw [rpow_sum_of_pos (hy b)]
      apply Finset.prod_congr rfl
      intro v _
      by_cases h : block v = b <;> simp [h]
    _ = ∏ v, ∏ b, if block v = b then (y b) ^ a v else 1 := Finset.prod_comm
    _ = _ := by simp

def latticeLift (block : V → B) (m : B → ℕ) : V → ℕ := fun v => m (block v)

omit [Fintype V] [Fintype B] [DecidableEq B] in
theorem latticeLift_injective (block : V → B) (rep : B → V)
    (hrep : ∀ b, block (rep b) = b) : Function.Injective (latticeLift block) := by
  intro m n h
  funext b
  have hh := congrFun h (rep b)
  simpa only [latticeLift, hrep] using hh

def latticeRepresentatives (rep : B → V) (k : V → ℕ) : B → ℕ := fun b => k (rep b)

def latticeOffsets (block : V → B) (rep : B → V) (k : V → ℕ) : V → ℤ :=
  fun v => (k v : ℤ) - (k (rep (block v)) : ℤ)

def latticeEncoding (block : V → B) (rep : B → V) (k : V → ℕ) :
    (B → ℕ) × (V → ℤ) := (latticeRepresentatives rep k, latticeOffsets block rep k)

omit [Fintype V] [Fintype B] [DecidableEq B] in
theorem latticeEncoding_injective (block : V → B) (rep : B → V) :
    Function.Injective (latticeEncoding block rep) := by
  intro k l h
  have hm := congrArg Prod.fst h
  have ht := congrArg Prod.snd h
  funext v
  have hr := congrFun hm (block v)
  have hd := congrFun ht v
  dsimp only [latticeEncoding, latticeRepresentatives, latticeOffsets] at hr hd
  omega

omit [Fintype V] [Fintype B] [DecidableEq B] in
theorem latticeOffsets_cast (block : V → B) (rep : B → V) (k : V → ℕ) (v : V) :
    (latticeOffsets block rep k v : ℝ) = (k v : ℝ) - (k (rep (block v)) : ℝ) := by
  simp [latticeOffsets]

theorem mixedLatticeWeight_lift {C Z : Type*} [Fintype C] [Fintype Z]
    (c : ℝ) (a : V → ℝ) (block : V → B) (src dst : C → V)
    (src₀ dst₀ : Z → V) (hsame : ∀ e, block (src e) = block (dst e)) (m : B → ℕ) :
    mixedLatticeWeight c a src dst src₀ dst₀ (latticeLift block m) =
      shiftedBlockKernel (contractedExponent a block)
        (fun e => block (src₀ e)) (fun e => block (dst₀ e)) (fun b => (m b : ℝ)) := by
  have hvar : chargeVariation src dst (fun v => (m (block v) : ℝ)) = 0 := by
    unfold chargeVariation
    apply Finset.sum_eq_zero
    intro e _
    simp only [hsame e, sub_self, abs_zero]
  unfold mixedLatticeWeight mixedModel latticeLift shiftedBlockKernel
  rw [hvar]
  simp only [mul_zero, exp_zero, mul_one]
  rw [rpow_product_grouped a block (fun b => 1 + (m b : ℝ)) (fun _ => by positivity)]

theorem summable_contracted_of_summable_mixed {C Z : Type*} [Fintype C] [Fintype Z]
    (c : ℝ) (a : V → ℝ) (block : V → B) (rep : B → V)
    (hrep : ∀ b, block (rep b) = b) (src dst : C → V) (src₀ dst₀ : Z → V)
    (hsame : ∀ e, block (src e) = block (dst e))
    (hs : Summable (mixedLatticeWeight c a src dst src₀ dst₀)) :
    Summable (fun m : B → ℕ => shiftedBlockKernel (contractedExponent a block)
      (fun e => block (src₀ e)) (fun e => block (dst₀ e)) (fun b => (m b : ℝ))) := by
  have h := hs.comp_injective (latticeLift_injective block rep hrep)
  simpa only [Function.comp_def,
    mixedLatticeWeight_lift c a block src dst src₀ dst₀ hsame] using h

omit [Fintype V] [Fintype B] [DecidableEq B] in
theorem shifted_coordinate_offset_bound (x y : ℝ) (hy : 0 ≤ y) :
    1 + x ≤ (1 + |x - y|) * (1 + y) := by
  have h₁ := le_abs_self (x - y)
  have h₂ := mul_nonneg (abs_nonneg (x - y)) hy
  nlinarith

omit [Fintype V] [Fintype B] [DecidableEq B] in
theorem shifted_rpow_offset_bound (a x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (1 + x) ^ a ≤ (1 + |x - y|) ^ |a| * (1 + y) ^ a := by
  have hxpos : 0 < 1 + x := by linarith
  have hypos : 0 < 1 + y := by linarith
  have hC : 0 < 1 + |x - y| := by positivity
  have hxy := shifted_coordinate_offset_bound x y hy
  have hyx : 1 + y ≤ (1 + |x - y|) * (1 + x) := by
    simpa only [abs_sub_comm] using shifted_coordinate_offset_bound y x hx
  rcases le_total y x with h | h
  · exact (rpow_uniform_comparison (1 + |x - y|) a (1 + y) (1 + x)
      hypos (by linarith) hxy).2
  · have hlo := (rpow_uniform_comparison (1 + |x - y|) a (1 + x) (1 + y)
      hxpos (by linarith) hyx).1
    calc
      _ = (1 + |x - y|) ^ |a| * ((1 + |x - y|) ^ (-|a|) * (1 + x) ^ a) := by
        rw [← mul_assoc, ← rpow_add hC]
        simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hlo (rpow_pos_of_pos hC _).le

def offsetProduct (x y : V → ℝ) : ℝ := ∏ v, (1 + |x v - y v|)

omit [Fintype B] [DecidableEq B] in
theorem one_le_offsetProduct (x y : V → ℝ) : 1 ≤ offsetProduct x y := by
  unfold offsetProduct
  calc
    1 = ∏ _ : V, (1 : ℝ) := by simp
    _ ≤ _ := Finset.prod_le_prod (fun _ _ => by norm_num)
      (fun v _ => by linarith [abs_nonneg (x v - y v)])

omit [Fintype B] [DecidableEq B] in
theorem coordinate_le_offsetProduct (x y : V → ℝ) (v : V) :
    1 + |x v - y v| ≤ offsetProduct x y := by
  classical
  unfold offsetProduct
  calc
    _ = ∏ w : V, if w = v then 1 + |x w - y w| else 1 := by simp
    _ ≤ _ := by
      apply Finset.prod_le_prod
      · intro w _
        split_ifs <;> positivity
      · intro w _
        split_ifs with h
        · exact le_rfl
        · linarith [abs_nonneg (x w - y w)]

omit [Fintype B] [DecidableEq B] in
theorem vertexProduct_offset_bound (a : V → ℝ) (x y : V → ℝ)
    (hx : ∀ v, 0 ≤ x v) (hy : ∀ v, 0 ≤ y v) :
    (∏ v, (1 + x v) ^ a v) ≤
      (∏ v, (1 + |x v - y v|) ^ |a v|) * (∏ v, (1 + y v) ^ a v) := by
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_le_prod (fun v _ => rpow_nonneg (by linarith [hx v]) _)
    (fun v _ => shifted_rpow_offset_bound (a v) (x v) (y v) (hx v) (hy v))

omit [Fintype B] [DecidableEq B] in
theorem neutralProduct_offset_bound {Z : Type*} [Fintype Z]
    (src₀ dst₀ : Z → V) (x y : V → ℝ) (hx : ∀ v, 0 ≤ x v) (hy : ∀ v, 0 ≤ y v) :
    (∏ e, min (1 + x (src₀ e)) (1 + x (dst₀ e))) ≤
      offsetProduct x y ^ Fintype.card Z *
        ∏ e, min (1 + y (src₀ e)) (1 + y (dst₀ e)) := by
  have hcoord (v) : 1 + x v ≤ offsetProduct x y * (1 + y v) :=
    (shifted_coordinate_offset_bound (x v) (y v) (hy v)).trans
      (mul_le_mul_of_nonneg_right (coordinate_le_offsetProduct x y v) (by linarith [hy v]))
  have hmin (e : Z) : min (1 + x (src₀ e)) (1 + x (dst₀ e)) ≤
      offsetProduct x y * min (1 + y (src₀ e)) (1 + y (dst₀ e)) := by
    rcases le_total (1 + y (src₀ e)) (1 + y (dst₀ e)) with h | h
    · rw [min_eq_left h]
      exact (min_le_left _ _).trans (hcoord _)
    · rw [min_eq_right h]
      exact (min_le_right _ _).trans (hcoord _)
  have h := Finset.prod_le_prod (s := (Finset.univ : Finset Z))
    (fun e _ => le_min (by linarith [hx (src₀ e)]) (by linarith [hx (dst₀ e)]))
    (fun e _ => hmin e)
  simpa only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ] using h


end BlockAndOffsetAlgebra

section OffsetSummabilityContraction

/-! Charged-component contraction for the actual exponentially confined
mixed model. The summable offset majorant is proved from finite charged
paths. The strict subset criterion is inherited from the independently
proved block-integral criterion.
-/

open Real MeasureTheory Set
open scoped BigOperators


theorem offsetDecay_product_factorization {V : Type*} [Fintype V]
    (a : V → ℝ) (b : ℝ) (n : ℕ) (t : V → ℤ) :
    (∏ v, offsetDecay (|a v| + (n : ℝ)) b (t v)) =
      (∏ v, (1 + |(t v : ℝ)|) ^ |a v|) *
        (∏ v, (1 + |(t v : ℝ)|)) ^ n * exp (-b * ∑ v, |(t v : ℝ)|) := by
  have hv (v : V) : offsetDecay (|a v| + (n : ℝ)) b (t v) =
      ((1 + |(t v : ℝ)|) ^ |a v| * (1 + |(t v : ℝ)|) ^ n) *
        exp (-b * |(t v : ℝ)|) := by
    unfold offsetDecay
    rw [rpow_add (by positivity), rpow_natCast]
  simp_rw [hv]
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_pow]
  congr 1
  rw [← exp_sum]
  congr 1
  rw [Finset.mul_sum]

variable {V B C Z : Type*} [Fintype V] [Fintype B] [DecidableEq B]
  [Fintype C] [Fintype Z]

/-- A pointwise offset majorant. Its only path estimate is supplied by
`chargedComponents_offset_bound` in the contraction theorem below. -/
theorem mixedLatticeWeight_le_contracted_offsets
    (c A : ℝ) (hc : 0 ≤ c) (hA : 0 < A) (a : V → ℝ)
    (block : V → B) (rep : B → V) (src dst : C → V) (src₀ dst₀ : Z → V)
    (hpath : ∀ x : V → ℝ,
      (∑ v, |x v - x (rep (block v))|) ≤ A * chargeVariation src dst x)
    (k : V → ℕ) :
    mixedLatticeWeight c a src dst src₀ dst₀ k ≤
      shiftedBlockKernel (contractedExponent a block)
        (fun e => block (src₀ e)) (fun e => block (dst₀ e))
        (fun b => (latticeRepresentatives rep k b : ℝ)) *
      ∏ v, offsetDecay (|a v| + (Fintype.card Z : ℝ)) (c / A)
        (latticeOffsets block rep k v) := by
  let x : V → ℝ := fun v => (k v : ℝ)
  let y : V → ℝ := fun v => (k (rep (block v)) : ℝ)
  have hx (v) : 0 ≤ x v := Nat.cast_nonneg _
  have hy (v) : 0 ≤ y v := Nat.cast_nonneg _
  have hO : (∑ v, |x v - y v|) ≤ A * chargeVariation src dst x := hpath x
  have hb : 0 ≤ c / A := div_nonneg hc hA.le
  have hET : (c / A) * (∑ v, |x v - y v|) ≤ c * chargeVariation src dst x := by
    calc
      _ ≤ (c / A) * (A * chargeVariation src dst x) :=
        mul_le_mul_of_nonneg_left hO hb
      _ = _ := by rw [← mul_assoc, div_mul_cancel₀ _ hA.ne']
  have hE : exp (-c * chargeVariation src dst x) ≤
      exp (-(c / A) * ∑ v, |x v - y v|) := by
    apply exp_le_exp.mpr
    linarith
  have hV := vertexProduct_offset_bound a x y hx hy
  have hZ := neutralProduct_offset_bound src₀ dst₀ x y hx hy
  have hVmajor : 0 ≤
      (∏ v, (1 + |x v - y v|) ^ |a v|) * (∏ v, (1 + y v) ^ a v) :=
    mul_nonneg (Finset.prod_nonneg fun _ _ => rpow_nonneg (by positivity) _)
      (Finset.prod_nonneg fun v _ => rpow_nonneg (by linarith [hy v]) _)
  have hblock : shiftedBlockKernel (contractedExponent a block)
      (fun e => block (src₀ e)) (fun e => block (dst₀ e))
      (fun b => (latticeRepresentatives rep k b : ℝ)) =
      (∏ v, (1 + y v) ^ a v) * ∏ e, min (1 + y (src₀ e)) (1 + y (dst₀ e)) := by
    unfold shiftedBlockKernel latticeRepresentatives
    rw [← rpow_product_grouped a block (fun b => 1 + (k (rep b) : ℝ))
      (fun _ => by positivity)]
  have hoff : (∏ v, offsetDecay (|a v| + (Fintype.card Z : ℝ)) (c / A)
      (latticeOffsets block rep k v)) =
      (∏ v, (1 + |x v - y v|) ^ |a v|) * offsetProduct x y ^ Fintype.card Z *
        exp (-(c / A) * ∑ v, |x v - y v|) := by
    rw [offsetDecay_product_factorization]
    simp only [latticeOffsets_cast, offsetProduct, x, y]
  calc
    _ = (∏ v, (1 + x v) ^ a v) * exp (-c * chargeVariation src dst x) *
        ∏ e, min (1 + x (src₀ e)) (1 + x (dst₀ e)) := rfl
    _ ≤ ((∏ v, (1 + |x v - y v|) ^ |a v|) * (∏ v, (1 + y v) ^ a v)) *
        exp (-(c / A) * ∑ v, |x v - y v|) *
        (offsetProduct x y ^ Fintype.card Z *
          ∏ e, min (1 + y (src₀ e)) (1 + y (dst₀ e))) :=
      mul_le_mul (mul_le_mul hV hE (exp_pos _).le hVmajor) hZ
        (Finset.prod_nonneg fun e _ =>
          le_min (by linarith [hx (src₀ e)]) (by linarith [hx (dst₀ e)]))
        (mul_nonneg hVmajor (exp_pos _).le)
    _ = _ := by rw [hblock, hoff]; ring

/-- Exact contraction of all connected charged components, with no
assumption about summability or integral comparison hidden in the graph data. -/
theorem summable_mixed_iff_contracted
    (c : ℝ) (hc : 0 < c) (a : V → ℝ) (block : V → B) (rep : B → V)
    (hrep : ∀ b, block (rep b) = b) (src dst : C → V) (src₀ dst₀ : Z → V)
    (hsame : ∀ e, block (src e) = block (dst e))
    (hconnected : ∀ v, Relation.ReflTransGen (chargedAdjacent src dst)
      (rep (block v)) v) :
    Summable (mixedLatticeWeight c a src dst src₀ dst₀) ↔
      Summable (fun m : B → ℕ => shiftedBlockKernel (contractedExponent a block)
        (fun e => block (src₀ e)) (fun e => block (dst₀ e)) (fun b => (m b : ℝ))) := by
  constructor
  · exact summable_contracted_of_summable_mixed c a block rep hrep src dst src₀ dst₀ hsame
  · intro hs
    obtain ⟨A, hA, hpath⟩ := chargedComponents_offset_bound src dst block rep hconnected
    have ht := summable_offsetDecay_product
      (fun v => |a v| + (Fintype.card Z : ℝ)) (c / A) (div_pos hc hA)
    have hmajor := hs.mul_of_nonneg ht
      (fun m => shiftedBlockKernel_nonneg (contractedExponent a block)
        (fun e => block (src₀ e)) (fun e => block (dst₀ e))
        (fun b _ => (show (0 : ℝ) ≤ (m b : ℝ) from Nat.cast_nonneg (m b))))
      (fun t => Finset.prod_nonneg fun v _ =>
        (offsetDecay_pos (|a v| + (Fintype.card Z : ℝ)) (c / A) (t v)).le)
    have hmajor' := hmajor.comp_injective (latticeEncoding_injective block rep)
    apply Summable.of_nonneg_of_le
      (fun k => (mixedLatticeWeight_pos c a src dst src₀ dst₀ k).le) _ hmajor'
    intro k
    exact mixedLatticeWeight_le_contracted_offsets c A hc.le hA a block rep
      src dst src₀ dst₀ hpath k

theorem summable_mixed_iff_subset_cost_negative
    (c : ℝ) (hc : 0 < c) (a : V → ℝ) (block : V → B) (rep : B → V)
    (hrep : ∀ b, block (rep b) = b) (src dst : C → V) (src₀ dst₀ : Z → V)
    (hsame : ∀ e, block (src e) = block (dst e))
    (hconnected : ∀ v, Relation.ReflTransGen (chargedAdjacent src dst)
      (rep (block v)) v) :
    Summable (mixedLatticeWeight c a src dst src₀ dst₀) ↔
      ∀ S : Finset B, S.Nonempty →
        subsetCost (contractedExponent a block)
          (fun e => block (src₀ e)) (fun e => block (dst₀ e)) S < 0 :=
  (summable_mixed_iff_contracted c hc a block rep hrep src dst src₀ dst₀ hsame hconnected).trans
    (summable_unitBlockWeight_iff_subset_cost_negative (contractedExponent a block)
      (fun e => block (src₀ e)) (fun e => block (dst₀ e)))

theorem integrableOn_mixedModel_iff_subset_cost_negative
    (c : ℝ) (hc : 0 < c) (a : V → ℝ) (block : V → B) (rep : B → V)
    (hrep : ∀ b, block (rep b) = b) (src dst : C → V) (src₀ dst₀ : Z → V)
    (hsame : ∀ e, block (src e) = block (dst e))
    (hconnected : ∀ v, Relation.ReflTransGen (chargedAdjacent src dst)
      (rep (block v)) v) :
    IntegrableOn (mixedModel c a src dst src₀ dst₀) nonnegativeBlockDomain ↔
      ∀ S : Finset B, S.Nonempty →
        subsetCost (contractedExponent a block)
          (fun e => block (src₀ e)) (fun e => block (dst₀ e)) S < 0 :=
  (integrableOn_mixedModel_iff_summable c hc.le a src dst src₀ dst₀).trans
    (summable_mixed_iff_subset_cost_negative c hc a block rep hrep
      src dst src₀ dst₀ hsame hconnected)


end OffsetSummabilityContraction

section CanonicalChargedComponents

/-! Canonical charged connected components. The graph hypotheses in the
generic contraction theorem are all proved for the actual quotient by
charged-path reachability.
-/

open MeasureTheory
open scoped BigOperators


variable {V C : Type*}

def chargedSetoid (src dst : C → V) : Setoid V where
  r := Relation.ReflTransGen (chargedAdjacent src dst)
  iseqv :=
    ⟨fun _ => Relation.ReflTransGen.refl,
      (fun {_ _} h => Relation.ReflTransGen.symmetric (chargedAdjacent_symmetric src dst) h),
      fun {_ _ _} h₁ h₂ => h₁.trans h₂⟩

abbrev ChargedComponent (src dst : C → V) := Quotient (chargedSetoid src dst)

noncomputable instance chargedComponent_fintype [Fintype V] (src dst : C → V) :
    Fintype (ChargedComponent src dst) := by
  classical
  exact Quotient.fintype _

noncomputable instance chargedComponent_decidableEq (src dst : C → V) :
    DecidableEq (ChargedComponent src dst) := Classical.decEq _

def chargedComponentMap (src dst : C → V) (v : V) : ChargedComponent src dst :=
  Quotient.mk _ v

def chargedComponentRepresentative (src dst : C → V) (b : ChargedComponent src dst) : V :=
  b.out

theorem chargedComponent_representative (src dst : C → V) (b : ChargedComponent src dst) :
    chargedComponentMap src dst (chargedComponentRepresentative src dst b) = b :=
  Quotient.out_eq b

theorem chargedComponent_same_edge (src dst : C → V) (e : C) :
    chargedComponentMap src dst (src e) = chargedComponentMap src dst (dst e) :=
  Quotient.sound (Relation.ReflTransGen.single ⟨e, Or.inl ⟨rfl, rfl⟩⟩)

theorem chargedComponent_connected (src dst : C → V) (v : V) :
    Relation.ReflTransGen (chargedAdjacent src dst)
      (chargedComponentRepresentative src dst (chargedComponentMap src dst v)) v :=
  Quotient.exact (chargedComponent_representative src dst (chargedComponentMap src dst v))

/-- The exact subset criterion with the blocks defined canonically from
the charged graph, without graph-structure assumptions supplied by a caller. -/
theorem integrableOn_mixedModel_iff_charged_components
    [Fintype V] [Fintype C] {Z : Type*} [Fintype Z]
    (c : ℝ) (hc : 0 < c) (a : V → ℝ) (src dst : C → V) (src₀ dst₀ : Z → V) :
    IntegrableOn (mixedModel c a src dst src₀ dst₀) nonnegativeBlockDomain ↔
      ∀ S : Finset (ChargedComponent src dst), S.Nonempty →
        subsetCost (contractedExponent a (chargedComponentMap src dst))
          (fun e => chargedComponentMap src dst (src₀ e))
          (fun e => chargedComponentMap src dst (dst₀ e)) S < 0 :=
  integrableOn_mixedModel_iff_subset_cost_negative c hc a
    (chargedComponentMap src dst) (chargedComponentRepresentative src dst)
    (chargedComponent_representative src dst) src dst src₀ dst₀
    (chargedComponent_same_edge src dst) (chargedComponent_connected src dst)


end CanonicalChargedComponents


end CompletionContraction

section CompletionMixedRadial

/-! Consolidated normal-word proofs. Each initial draft retains its own
closed section so local variables and open namespaces do not leak. -/

section LiteralGreenComparison

/-! Explicit comparisons between the literal charged/neutral Green
kernel and the exponentially confined mixed model. The positive lower
comparison is proved on a translated positive orthant.
-/

open Real MeasureTheory Set
open scoped BigOperators


open UV.RoughCurvature

def chargedGreenAmplitude (j : ℤ) : ℝ :=
  (1 - exp (-2 * |(j : ℝ)|)) / (2 * |(j : ℝ)|)

theorem chargedGreenAmplitude_pos (j : ℤ) (hj : j ≠ 0) :
    0 < chargedGreenAmplitude j := by
  have ha : 0 < |(j : ℝ)| := abs_pos.mpr (by exact_mod_cast hj)
  exact div_pos (sub_pos.mpr (exp_lt_one_iff.mpr (by nlinarith))) (by positivity)

theorem chargedGreen_unit_exponential_upper (j : ℤ) (hj : j ≠ 0) (z w : ℝ) :
    collarModeGreen j z w ≤ (2 * |(j : ℝ)|)⁻¹ * exp (-1 * |z - w|) := by
  have ha : 1 ≤ |(j : ℝ)| := by exact_mod_cast Int.one_le_abs hj
  have he : exp (-|(j : ℝ)| * |z - w|) ≤ exp (-1 * |z - w|) := by
    apply exp_le_exp.mpr
    nlinarith [abs_nonneg (z - w)]
  calc
    _ ≤ exp (-|(j : ℝ)| * |z - w|) / (2 * |(j : ℝ)|) :=
      collarModeGreen_charged_exponential_upper j hj z w
    _ ≤ exp (-1 * |z - w|) / (2 * |(j : ℝ)|) :=
      div_le_div_of_nonneg_right he (by positivity)
    _ = _ := by ring

theorem chargedGreen_exponential_lower (j : ℤ) (hj : j ≠ 0) (M : ℝ)
    (hM : |(j : ℝ)| ≤ M) {z w : ℝ} (hz : 1 ≤ z) (hw : 1 ≤ w) :
    chargedGreenAmplitude j * exp (-M * |z - w|) ≤ collarModeGreen j z w := by
  have ha : 0 < |(j : ℝ)| := abs_pos.mpr (by exact_mod_cast hj)
  have hm : 1 ≤ min z w := le_min hz hw
  have he : exp (-M * |z - w|) ≤ exp (-|(j : ℝ)| * |z - w|) := by
    apply exp_le_exp.mpr
    nlinarith [abs_nonneg (z - w)]
  have ht : 1 - exp (-2 * |(j : ℝ)|) ≤
      1 - exp (-2 * |(j : ℝ)| * min z w) := by
    have hh : exp (-2 * |(j : ℝ)| * min z w) ≤ exp (-2 * |(j : ℝ)|) := by
      apply exp_le_exp.mpr
      nlinarith
    linarith
  rw [collarModeGreen_charged_factorization j hj]
  calc
    _ = (exp (-M * |z - w|) / (2 * |(j : ℝ)|)) *
        (1 - exp (-2 * |(j : ℝ)|)) := by unfold chargedGreenAmplitude; ring
    _ ≤ _ := mul_le_mul (div_le_div_of_nonneg_right he (by positivity)) ht
      (sub_pos.mpr (exp_lt_one_iff.mpr (by nlinarith))).le
      (div_nonneg (exp_pos _).le (by positivity))

variable {V C Z : Type*} [Fintype V] [Fintype C] [Fintype Z]

def chargedFrequencyBound (mode : C → ℤ) : ℝ := 1 + ∑ e, |(mode e : ℝ)|

theorem chargedFrequencyBound_pos (mode : C → ℤ) : 0 < chargedFrequencyBound mode := by
  unfold chargedFrequencyBound
  have h : 0 ≤ ∑ e, |(mode e : ℝ)| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  linarith

theorem chargedFrequency_le_bound (mode : C → ℤ) (e : C) :
    |(mode e : ℝ)| ≤ chargedFrequencyBound mode := by
  have h := Finset.single_le_sum (f := fun edge : C => |(mode edge : ℝ)|)
    (fun edge _ => abs_nonneg (mode edge : ℝ)) (Finset.mem_univ e)
  unfold chargedFrequencyBound
  linarith

def mixedGreenKernel (a : V → ℝ) (mode : C → ℤ) (src dst : C → V)
    (src₀ dst₀ : Z → V) (x : V → ℝ) : ℝ :=
  (∏ v, (1 + 3 * x v) ^ a v) *
    (∏ e, collarModeGreen (mode e) (x (src e)) (x (dst e))) *
      ∏ e, min (x (src₀ e)) (x (dst₀ e))

def mixedGreenUpperConstant (a : V → ℝ) (mode : C → ℤ) : ℝ :=
  (∏ v, (3 : ℝ) ^ |a v|) * ∏ e, (2 * |(mode e : ℝ)|)⁻¹

def mixedGreenLowerConstant (a : V → ℝ) (mode : C → ℤ) : ℝ :=
  (∏ v, (4 : ℝ) ^ (-|a v|)) * ∏ e, chargedGreenAmplitude (mode e)

theorem mixedGreenUpperConstant_pos (a : V → ℝ) (mode : C → ℤ)
    (hmode : ∀ e, mode e ≠ 0) : 0 < mixedGreenUpperConstant a mode := by
  apply mul_pos (Finset.prod_pos fun _ _ => rpow_pos_of_pos (by norm_num) _)
  apply Finset.prod_pos
  intro e _
  have ha : 0 < |(mode e : ℝ)| := abs_pos.mpr (by exact_mod_cast hmode e)
  positivity

theorem mixedGreenLowerConstant_pos (a : V → ℝ) (mode : C → ℤ)
    (hmode : ∀ e, mode e ≠ 0) : 0 < mixedGreenLowerConstant a mode :=
  mul_pos (Finset.prod_pos fun _ _ => rpow_pos_of_pos (by norm_num) _)
    (Finset.prod_pos fun e _ => chargedGreenAmplitude_pos (mode e) (hmode e))

theorem measurable_mixedGreenKernel (a : V → ℝ) (mode : C → ℤ) (src dst : C → V)
    (src₀ dst₀ : Z → V) : Measurable (mixedGreenKernel a mode src dst src₀ dst₀) := by
  have hV : Measurable (fun x : V → ℝ => ∏ v, (1 + 3 * x v) ^ a v) := by fun_prop
  have hC : Measurable (fun x : V → ℝ =>
      ∏ e, collarModeGreen (mode e) (x (src e)) (x (dst e))) :=
    Finset.measurable_prod Finset.univ fun e _ =>
      measurable_collarModeGreen_coordinates (mode e) (src e) (dst e)
  have hZ : Measurable (fun x : V → ℝ => ∏ e, min (x (src₀ e)) (x (dst₀ e))) := by
    fun_prop
  exact (hV.mul hC).mul hZ

theorem mixedGreenKernel_nonneg (a : V → ℝ) (mode : C → ℤ) (src dst : C → V)
    (src₀ dst₀ : Z → V) {x : V → ℝ} (hx : x ∈ nonnegativeBlockDomain) :
    0 ≤ mixedGreenKernel a mode src dst src₀ dst₀ x := by
  have hx0 (v) : 0 ≤ x v := hx v (mem_univ v)
  exact mul_nonneg (mul_nonneg
    (Finset.prod_nonneg fun v _ => rpow_nonneg (by linarith [hx0 v]) _)
    (Finset.prod_nonneg fun e _ => collarModeGreen_nonnegative (mode e) (hx0 _) (hx0 _)))
    (Finset.prod_nonneg fun e _ => le_min (hx0 _) (hx0 _))

omit [Fintype V] in
theorem chargedExponential_product (c : ℝ) (src dst : C → V) (x : V → ℝ) :
    (∏ e, exp (-c * |x (src e) - x (dst e)|)) = exp (-c * chargeVariation src dst x) := by
  rw [← exp_sum, ← Finset.mul_sum]
  rfl

theorem mixedGreenKernel_upper (a : V → ℝ) (mode : C → ℤ) (src dst : C → V)
    (src₀ dst₀ : Z → V) (hmode : ∀ e, mode e ≠ 0)
    {x : V → ℝ} (hx : x ∈ nonnegativeBlockDomain) :
    mixedGreenKernel a mode src dst src₀ dst₀ x ≤
      mixedGreenUpperConstant a mode * mixedModel 1 a src dst src₀ dst₀ x := by
  have hx0 (v) : 0 ≤ x v := hx v (mem_univ v)
  have hV : (∏ v, (1 + 3 * x v) ^ a v) ≤
      (∏ v, (3 : ℝ) ^ |a v|) * ∏ v, (1 + x v) ^ a v := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod (fun v _ => rpow_nonneg (by linarith [hx0 v]) _)
      (fun v _ => (rpow_uniform_comparison 3 (a v) (1 + x v) (1 + 3 * x v)
        (by linarith [hx0 v]) (by linarith [hx0 v]) (by linarith)).2)
  have hG : (∏ e, collarModeGreen (mode e) (x (src e)) (x (dst e))) ≤
      (∏ e, (2 * |(mode e : ℝ)|)⁻¹) * exp (-1 * chargeVariation src dst x) := by
    have h := Finset.prod_le_prod (s := (Finset.univ : Finset C))
      (fun e _ => collarModeGreen_nonnegative (mode e) (hx0 (src e)) (hx0 (dst e)))
      (fun e _ => chargedGreen_unit_exponential_upper (mode e) (hmode e) (x (src e)) (x (dst e)))
    simpa only [Finset.prod_mul_distrib, chargedExponential_product] using h
  have hZ : (∏ e, min (x (src₀ e)) (x (dst₀ e))) ≤
      ∏ e, min (1 + x (src₀ e)) (1 + x (dst₀ e)) :=
    Finset.prod_le_prod (fun e _ => le_min (hx0 _) (hx0 _))
      (fun _ _ => min_le_min (by linarith) (by linarith))
  have hVP : 0 ≤ (∏ v, (3 : ℝ) ^ |a v|) * ∏ v, (1 + x v) ^ a v :=
    mul_nonneg (Finset.prod_nonneg fun _ _ => rpow_nonneg (by norm_num) _)
      (Finset.prod_nonneg fun v _ => rpow_nonneg (by linarith [hx0 v]) _)
  calc
    _ ≤ ((∏ v, (3 : ℝ) ^ |a v|) * ∏ v, (1 + x v) ^ a v) *
        ((∏ e, (2 * |(mode e : ℝ)|)⁻¹) * exp (-1 * chargeVariation src dst x)) *
          ∏ e, min (1 + x (src₀ e)) (1 + x (dst₀ e)) :=
      mul_le_mul (mul_le_mul hV hG
        (Finset.prod_nonneg fun e _ => collarModeGreen_nonnegative (mode e) (hx0 _) (hx0 _)) hVP) hZ
        (Finset.prod_nonneg fun e _ => le_min (hx0 _) (hx0 _))
        (mul_nonneg hVP (mul_nonneg (Finset.prod_nonneg fun _ _ => by positivity) (exp_pos _).le))
    _ = _ := by unfold mixedGreenUpperConstant mixedModel; ring

theorem mixedGreenKernel_shift_lower (a : V → ℝ) (mode : C → ℤ) (src dst : C → V)
    (src₀ dst₀ : Z → V) (hmode : ∀ e, mode e ≠ 0)
    {x : V → ℝ} (hx : x ∈ nonnegativeBlockDomain) :
    mixedGreenLowerConstant a mode *
        mixedModel (chargedFrequencyBound mode) a src dst src₀ dst₀ x ≤
      mixedGreenKernel a mode src dst src₀ dst₀ (x + fun _ => 1) := by
  have hx0 (v) : 0 ≤ x v := hx v (mem_univ v)
  have hV : (∏ v, (4 : ℝ) ^ (-|a v|)) * (∏ v, (1 + x v) ^ a v) ≤
      ∏ v, (1 + 3 * (x v + 1)) ^ a v := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod (fun v _ => mul_nonneg (rpow_nonneg (by norm_num) _)
      (rpow_nonneg (by linarith [hx0 v]) _))
      (fun v _ => (rpow_uniform_comparison 4 (a v) (1 + x v) (1 + 3 * (x v + 1))
        (by linarith [hx0 v]) (by linarith [hx0 v]) (by linarith [hx0 v])).1)
  have hG : (∏ e, chargedGreenAmplitude (mode e)) *
      exp (-chargedFrequencyBound mode * chargeVariation src dst x) ≤
      ∏ e, collarModeGreen (mode e) (x (src e) + 1) (x (dst e) + 1) := by
    have he (e : C) : chargedGreenAmplitude (mode e) *
        exp (-chargedFrequencyBound mode * |x (src e) - x (dst e)|) ≤
        collarModeGreen (mode e) (x (src e) + 1) (x (dst e) + 1) := by
      have h := chargedGreen_exponential_lower (mode e) (hmode e)
        (chargedFrequencyBound mode) (chargedFrequency_le_bound mode e)
        (show 1 ≤ x (src e) + 1 by linarith [hx0 (src e)])
        (show 1 ≤ x (dst e) + 1 by linarith [hx0 (dst e)])
      simpa only [add_sub_add_right_eq_sub] using h
    have h := Finset.prod_le_prod (s := (Finset.univ : Finset C))
      (fun e _ => mul_nonneg (chargedGreenAmplitude_pos (mode e) (hmode e)).le (exp_pos _).le)
      (fun e _ => he e)
    simpa only [Finset.prod_mul_distrib, chargedExponential_product] using h
  have hVP : 0 ≤ ∏ v, (1 + 3 * (x v + 1)) ^ a v :=
    Finset.prod_nonneg fun v _ => rpow_nonneg (by linarith [hx0 v]) _
  have hGP : 0 ≤ (∏ e, chargedGreenAmplitude (mode e)) *
      exp (-chargedFrequencyBound mode * chargeVariation src dst x) :=
    mul_nonneg (Finset.prod_nonneg fun e _ => (chargedGreenAmplitude_pos (mode e) (hmode e)).le)
      (exp_pos _).le
  calc
    _ = ((∏ v, (4 : ℝ) ^ (-|a v|)) * (∏ v, (1 + x v) ^ a v)) *
        ((∏ e, chargedGreenAmplitude (mode e)) *
          exp (-chargedFrequencyBound mode * chargeVariation src dst x)) *
          ∏ e, min (1 + x (src₀ e)) (1 + x (dst₀ e)) := by
      unfold mixedGreenLowerConstant mixedModel
      ring
    _ ≤ (∏ v, (1 + 3 * (x v + 1)) ^ a v) *
        (∏ e, collarModeGreen (mode e) (x (src e) + 1) (x (dst e) + 1)) *
          ∏ e, min (1 + x (src₀ e)) (1 + x (dst₀ e)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul hV hG hGP hVP)
        (Finset.prod_nonneg fun e _ =>
          le_min (by linarith [hx0 (src₀ e)]) (by linarith [hx0 (dst₀ e)]))
    _ = _ := by unfold mixedGreenKernel; simp only [Pi.add_apply, add_comm]


end LiteralGreenComparison

section LiteralGreenIntegrability

/-! Complete fixed-sector integrability criterion for the literal
charged/neutral depth Green kernel. Finite-duration heat kernels and
angular-sector summation are separate source bridges.
-/

open Real MeasureTheory Set
open scoped ENNReal BigOperators


variable {V C Z : Type*} [Fintype V] [Fintype C] [Fintype Z]

theorem integrableOn_mixedGreenKernel_iff_charged_components
    (a : V → ℝ) (mode : C → ℤ) (src dst : C → V) (src₀ dst₀ : Z → V)
    (hmode : ∀ e, mode e ≠ 0) :
    IntegrableOn (mixedGreenKernel a mode src dst src₀ dst₀) nonnegativeBlockDomain ↔
      ∀ S : Finset (ChargedComponent src dst), S.Nonempty →
        subsetCost (contractedExponent a (chargedComponentMap src dst))
          (fun e => chargedComponentMap src dst (src₀ e))
          (fun e => chargedComponentMap src dst (dst₀ e)) S < 0 := by
  have hm : MeasurableSet (nonnegativeBlockDomain : Set (V → ℝ)) :=
    MeasurableSet.univ_pi fun _ => measurableSet_Ici
  constructor
  · intro h
    have hdeep : IntegrableOn (mixedGreenKernel a mode src dst src₀ dst₀) blockDomain :=
      h.mono_set fun x hx v _ => le_trans (by norm_num : (0 : ℝ) ≤ 1)
        (mem_blockDomain.mp hx v)
    have he := measurePreserving_add_right (volume : Measure (V → ℝ)) (fun _ => 1)
    have hi := he.integrableOn_comp_preimage
      (Homeomorph.addRight (fun _ : V => (1 : ℝ))).measurableEmbedding
      (f := mixedGreenKernel a mode src dst src₀ dst₀) (s := blockDomain)
    rw [blockDomain_preimage_add_one] at hi
    have htranslated := hi.mpr hdeep
    have hsmall : IntegrableOn (fun x => mixedGreenLowerConstant a mode *
        mixedModel (chargedFrequencyBound mode) a src dst src₀ dst₀ x)
        nonnegativeBlockDomain := by
      apply htranslated.mono'
        ((measurable_mixedModel (chargedFrequencyBound mode) a src dst src₀ dst₀).const_mul _).aestronglyMeasurable
      filter_upwards [ae_restrict_mem hm] with x hx
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg
        (mixedGreenLowerConstant_pos a mode hmode).le
        (mixedModel_pos (chargedFrequencyBound mode) a src dst src₀ dst₀ hx).le)]
      exact mixedGreenKernel_shift_lower a mode src dst src₀ dst₀ hmode hx
    have hmodel := (integrable_const_mul_iff
      (isUnit_iff_ne_zero.mpr (mixedGreenLowerConstant_pos a mode hmode).ne') _).mp hsmall
    exact (integrableOn_mixedModel_iff_charged_components (chargedFrequencyBound mode)
      (chargedFrequencyBound_pos mode) a src dst src₀ dst₀).mp hmodel
  · intro h
    have hmodel := (integrableOn_mixedModel_iff_charged_components 1 (by norm_num)
      a src dst src₀ dst₀).mpr h
    apply (hmodel.const_mul (mixedGreenUpperConstant a mode)).mono'
      (measurable_mixedGreenKernel a mode src dst src₀ dst₀).aestronglyMeasurable
    filter_upwards [ae_restrict_mem hm] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (mixedGreenKernel_nonneg a mode src dst src₀ dst₀ hx)]
    exact mixedGreenKernel_upper a mode src dst src₀ dst₀ hmode hx

/-- The exact nonnegative integral criterion on the original open depth
orthant; equality and all divergence cases remain visible as `∞`. -/
theorem mixedGreenKernel_lintegral_ne_top_iff
    (a : V → ℝ) (mode : C → ℤ) (src dst : C → V) (src₀ dst₀ : Z → V)
    (hmode : ∀ e, mode e ≠ 0) :
    (∫⁻ x in positiveBlockDomain,
      ENNReal.ofReal (mixedGreenKernel a mode src dst src₀ dst₀ x)) ≠ ⊤ ↔
      ∀ S : Finset (ChargedComponent src dst), S.Nonempty →
        subsetCost (contractedExponent a (chargedComponentMap src dst))
          (fun e => chargedComponentMap src dst (src₀ e))
          (fun e => chargedComponentMap src dst (dst₀ e)) S < 0 := by
  rw [restrict_positiveBlockDomain]
  rw [lintegral_ofReal_ne_top_iff_integrable
    (measurable_mixedGreenKernel a mode src dst src₀ dst₀).aestronglyMeasurable]
  · exact integrableOn_mixedGreenKernel_iff_charged_components a mode src dst src₀ dst₀ hmode
  · filter_upwards [ae_restrict_mem
      (MeasurableSet.univ_pi fun _ : V => measurableSet_Ici)] with x hx
    exact mixedGreenKernel_nonneg a mode src dst src₀ dst₀ hx


end LiteralGreenIntegrability

section OriginalRadialCriterion

/-! The actual radial Green-word criterion in every fixed cyclic mode
sector. Blocks are the canonical connected components of nonzero-mode
edges. Zero-mode loops and repeated edges are retained exactly.
-/

open MeasureTheory Set
open scoped ENNReal BigOperators


abbrev CyclicChargedEdge {n : ℕ} (mode : Fin (n + 1) → ℤ) :=
  {i : Fin (n + 1) // mode i ≠ 0}

abbrev CyclicNeutralEdge {n : ℕ} (mode : Fin (n + 1) → ℤ) :=
  {i : Fin (n + 1) // mode i = 0}

def cyclicChargedSource {n : ℕ} (mode : Fin (n + 1) → ℤ) :
    CyclicChargedEdge mode → Fin (n + 1) := Subtype.val

def cyclicChargedTarget {n : ℕ} (mode : Fin (n + 1) → ℤ) :
    CyclicChargedEdge mode → Fin (n + 1) := fun e => e.val + 1

abbrev CyclicChargedBlock {n : ℕ} (mode : Fin (n + 1) → ℤ) :=
  ChargedComponent (cyclicChargedSource mode) (cyclicChargedTarget mode)

def cyclicBlock {n : ℕ} (mode : Fin (n + 1) → ℤ) :
    Fin (n + 1) → CyclicChargedBlock mode :=
  chargedComponentMap (cyclicChargedSource mode) (cyclicChargedTarget mode)

def cyclicBlockExponent {n : ℕ} (p : Fin (n + 1) → ℝ) (mode : Fin (n + 1) → ℤ) :
    CyclicChargedBlock mode → ℝ :=
  contractedExponent (fun i => (p i - 8) / 3) (cyclicBlock mode)

theorem cyclicBlockExponent_eq {n : ℕ} (p : Fin (n + 1) → ℝ)
    (mode : Fin (n + 1) → ℤ) (b : CyclicChargedBlock mode) :
    cyclicBlockExponent p mode b =
      1 + (∑ i, if cyclicBlock mode i = b then p i - 8 else 0) / 3 := by
  unfold cyclicBlockExponent contractedExponent
  rw [Finset.sum_div]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  split_ifs <;> simp

theorem depthGreenWord_eq_mixedGreenKernel {n : ℕ} (p : Fin (n + 1) → ℝ)
    (mode : Fin (n + 1) → ℤ) :
    depthGreenWord p mode =
      mixedGreenKernel (fun i => (p i - 8) / 3)
        (fun e : CyclicChargedEdge mode => mode e.val)
        (cyclicChargedSource mode) (cyclicChargedTarget mode)
        (fun e : CyclicNeutralEdge mode => e.val) (fun e => e.val + 1) := by
  funext z
  have hsplit := Fintype.prod_subtype_mul_prod_subtype (fun i => mode i = 0)
    (fun i => UV.RoughCurvature.collarModeGreen (mode i) (z i) (z (i + 1)))
  have hzero : (∏ e : CyclicNeutralEdge mode,
      UV.RoughCurvature.collarModeGreen (mode e.val) (z e.val) (z (e.val + 1))) =
      ∏ e : CyclicNeutralEdge mode, min (z e.val) (z (e.val + 1)) := by
    apply Finset.prod_congr rfl
    intro e _
    rw [e.property]
    rfl
  unfold depthGreenWord mixedGreenKernel depthVertexWeight
    cyclicChargedSource cyclicChargedTarget
  rw [← hsplit, hzero]
  ring

/-- Exact finite/infinite criterion for the original scalar radial Green
composition in an arbitrary fixed cyclic mode sector. It includes every
critical equality case, neutral loop and repeated neutral edge. -/
theorem radialGreenWord_finite_iff_charged_components {n : ℕ}
    (p : Fin (n + 1) → ℝ) (mode : Fin (n + 1) → ℤ) :
    (∫⁻ r in Set.pi Set.univ (fun _ : Fin (n + 1) => Ioo (0 : ℝ) 1),
      ENNReal.ofReal (radialGreenWord p mode r)) ≠ ⊤ ↔
      ∀ S : Finset (CyclicChargedBlock mode), S.Nonempty →
        (∑ b ∈ S, cyclicBlockExponent p mode b) +
          ((Finset.univ.filter fun e : CyclicNeutralEdge mode =>
            cyclicBlock mode e.val ∈ S ∧ cyclicBlock mode (e.val + 1) ∈ S).card : ℝ) < 0 := by
  rw [radialGreenWord_lintegral_eq_depthGreenWord, depthGreenWord_eq_mixedGreenKernel]
  simpa only [positiveBlockDomain, subsetCost_eq_sum_add_internal_edge_count,
    cyclicBlockExponent, cyclicBlock] using
    (mixedGreenKernel_lintegral_ne_top_iff (fun i => (p i - 8) / 3)
      (fun e : CyclicChargedEdge mode => mode e.val)
      (cyclicChargedSource mode) (cyclicChargedTarget mode)
      (fun e : CyclicNeutralEdge mode => e.val) (fun e => e.val + 1)
      (fun e => e.property))


end OriginalRadialCriterion


end CompletionMixedRadial

section CompletionTruncation

/-! Finite-duration comparison transfer on positive-volume deep boxes.

The kernel bounds in this module are explicit hypotheses. Identifying a
particular heat integral with these kernels, proving its positivity, and
deriving the bounds from the actual Green tails are separate obligations.
The charged-component contraction and the divergence at every failed or
critical subset condition are proved here without assuming integrability
of a contracted model.
-/

open Real MeasureTheory Set
open scoped BigOperators ENNReal

variable {V B C Z : Type*}

/-- The whole component is lifted to a deep integer coordinate. Each
resulting unit box still has one unit of width in every original vertex. -/
def deepLatticeLift (block : V → B) (K : ℕ) (m : B → ℕ) : V → ℕ :=
  fun v => m (block v) + K

theorem deepLatticeLift_injective (block : V → B) (rep : B → V)
    (hrep : ∀ b, block (rep b) = b) (K : ℕ) :
    Function.Injective (deepLatticeLift block K) := by
  intro m n h
  funext b
  have hb := congrFun h (rep b)
  simp only [deepLatticeLift, hrep] at hb
  exact Nat.add_right_cancel hb

theorem deep_unitBox_coordinates (block : V → B) (K : ℕ) (m : B → ℕ)
    {x : V → ℝ} (hx : x ∈ unitBox (deepLatticeLift block K m)) (v : V) :
    (m (block v) : ℝ) + (K : ℝ) ≤ x v ∧
      x v < (m (block v) : ℝ) + (K : ℝ) + 1 := by
  simpa only [deepLatticeLift, Nat.cast_add] using mem_unitBox.mp hx v

theorem deep_unitBox_depth (block : V → B) (K : ℕ) (m : B → ℕ)
    {x : V → ℝ} (hx : x ∈ unitBox (deepLatticeLift block K m)) (v : V) :
    (K : ℝ) ≤ x v := by
  have h := (deep_unitBox_coordinates block K m hx v).1
  have hm : 0 ≤ (m (block v) : ℝ) := Nat.cast_nonneg _
  linarith

theorem deep_unitBox_charged_difference (block : V → B) (K : ℕ) (m : B → ℕ)
    {x : V → ℝ} (hx : x ∈ unitBox (deepLatticeLift block K m))
    {u v : V} (hblock : block u = block v) : |x u - x v| ≤ 1 := by
  have hu := deep_unitBox_coordinates block K m hx u
  have hv := deep_unitBox_coordinates block K m hx v
  rw [hblock] at hu
  exact le_of_lt (abs_lt.mpr ⟨by linarith, by linarith⟩)

/-- A subfamily of full-dimensional unit boxes can force a series to
converge. In particular, equality of the integer component coordinates
does not restrict integration to a measure-zero diagonal. -/
theorem summable_of_integrableOn_unitBox_lower [Fintype V] {I : Type*}
    (index : I → (V → ℕ)) (hinj : Function.Injective index)
    (f : (V → ℝ) → ℝ) (w : I → ℝ) (L : ℝ) (hL : 0 < L)
    (hw : ∀ i, 0 ≤ w i)
    (hbound : ∀ i x, x ∈ unitBox (index i) → L * w i ≤ f x)
    (hf : IntegrableOn f nonnegativeBlockDomain) : Summable w := by
  classical
  have hi : IntegrableOn f (⋃ k : V → ℕ, unitBox k) := by
    simpa only [unitBoxes_cover] using hf
  have hs : Summable (unitBoxIntegral f) :=
    (hasSum_integral_iUnion measurableSet_unitBox unitBoxes_disjoint hi).summable
  apply Summable.of_nonneg_of_le hw _ ((hs.comp_injective hinj).div_const L)
  intro i
  apply (le_div_iff₀ hL).mpr
  have hconst : IntegrableOn (fun _ : V → ℝ => L * w i) (unitBox (index i)) :=
    integrableOn_const (unitBox_volume_ne_top (index i))
  have hlocal : IntegrableOn f (unitBox (index i)) :=
    hf.mono_set (unitBox_subset_domain (index i))
  have h := setIntegral_mono_on hconst hlocal (measurableSet_unitBox (index i))
    (fun x hx => hbound i x hx)
  simp only [setIntegral_const, smul_eq_mul, measureReal_def, unitBox_volume,
    ENNReal.toReal_one, one_mul] at h
  simpa only [unitBoxIntegral, Function.comp_def, mul_comm] using h

def finiteDurationDepthKernel [Fintype V] [Fintype C] [Fintype Z]
    (a : V → ℝ) (charged : C → ℝ → ℝ → ℝ) (neutral : Z → ℝ → ℝ → ℝ)
    (src dst : C → V) (src₀ dst₀ : Z → V) (x : V → ℝ) : ℝ :=
  (∏ v, (1 + 3 * x v) ^ a v) *
    (∏ e, charged e (x (src e)) (x (dst e))) *
      ∏ e, neutral e (x (src₀ e)) (x (dst₀ e))

def deepBoxWordConstant [Fintype V] [Fintype C] [Fintype Z]
    (a : V → ℝ) (bC : C → ℝ) (bZ : Z → ℝ) (K : ℕ) : ℝ :=
  (∏ v, (3 * (K : ℝ) + 4) ^ (-|a v|)) * (∏ e, bC e) * ∏ e, bZ e

theorem deepBoxWordConstant_pos [Fintype V] [Fintype C] [Fintype Z]
    (a : V → ℝ) (bC : C → ℝ) (bZ : Z → ℝ) (K : ℕ)
    (hC : ∀ e, 0 < bC e) (hZ : ∀ e, 0 < bZ e) :
    0 < deepBoxWordConstant a bC bZ K := by
  unfold deepBoxWordConstant
  exact mul_pos (mul_pos
    (Finset.prod_pos fun _ _ => rpow_pos_of_pos (by positivity) _)
    (Finset.prod_pos fun e _ => hC e)) (Finset.prod_pos fun e _ => hZ e)

theorem deep_unitBox_vertex_bound (a : ℝ) (block : V → B) (K : ℕ) (m : B → ℕ)
    {x : V → ℝ} (hx : x ∈ unitBox (deepLatticeLift block K m)) (v : V) :
    (3 * (K : ℝ) + 4) ^ (-|a|) * (1 + (m (block v) : ℝ)) ^ a ≤
      (1 + 3 * x v) ^ a := by
  have h := deep_unitBox_coordinates block K m hx v
  have hm : 0 ≤ (m (block v) : ℝ) := Nat.cast_nonneg _
  have hK : 0 ≤ (K : ℝ) := Nat.cast_nonneg _
  exact (rpow_uniform_comparison (3 * (K : ℝ) + 4) a
    (1 + (m (block v) : ℝ)) (1 + 3 * x v)
    (by linarith) (by linarith)
    (by nlinarith [mul_nonneg hK hm])).1

/-- Lower comparison for every deep component box. Charged edges use
only a bounded-difference lower bound; neutral edges retain their full
minimum factor, including loops and repeated edges. -/
theorem finiteDurationDepthKernel_deepBox_lower
    [Fintype V] [Fintype B] [DecidableEq B] [Fintype C] [Fintype Z]
    (a : V → ℝ) (block : V → B) (src dst : C → V) (src₀ dst₀ : Z → V)
    (hsame : ∀ e, block (src e) = block (dst e))
    (charged : C → ℝ → ℝ → ℝ) (neutral : Z → ℝ → ℝ → ℝ)
    (K : ℕ) (hK : 1 ≤ K) (bC : C → ℝ) (bZ : Z → ℝ)
    (hbC : ∀ e, 0 < bC e) (hbZ : ∀ e, 0 < bZ e)
    (hcharged : ∀ e z w, (K : ℝ) ≤ z → (K : ℝ) ≤ w → |z - w| ≤ 1 →
      bC e ≤ charged e z w)
    (hneutral : ∀ e z w, (K : ℝ) ≤ z → (K : ℝ) ≤ w →
      bZ e * min z w ≤ neutral e z w)
    (m : B → ℕ) {x : V → ℝ} (hx : x ∈ unitBox (deepLatticeLift block K m)) :
    deepBoxWordConstant a bC bZ K *
      shiftedBlockKernel (contractedExponent a block)
        (fun e => block (src₀ e)) (fun e => block (dst₀ e)) (fun b => (m b : ℝ)) ≤
      finiteDurationDepthKernel a charged neutral src dst src₀ dst₀ x := by
  have hKreal : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hxK (v) : (K : ℝ) ≤ x v := deep_unitBox_depth block K m hx v
  have hx0 (v) : 0 ≤ x v := (by linarith : (0 : ℝ) ≤ (K : ℝ)).trans (hxK v)
  have hxM (v) : 1 + (m (block v) : ℝ) ≤ x v := by
    have h := (deep_unitBox_coordinates block K m hx v).1
    linarith
  have hV : (∏ v, (3 * (K : ℝ) + 4) ^ (-|a v|)) *
      (∏ v, (1 + (m (block v) : ℝ)) ^ a v) ≤ ∏ v, (1 + 3 * x v) ^ a v := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod
      (fun v _ => mul_nonneg (rpow_nonneg (by positivity) _)
        (rpow_nonneg (by positivity) _))
      (fun v _ => deep_unitBox_vertex_bound (a v) block K m hx v)
  have hCharged (e : C) : bC e ≤ charged e (x (src e)) (x (dst e)) :=
    hcharged e _ _ (hxK _) (hxK _)
      (deep_unitBox_charged_difference block K m hx (hsame e))
  have hC : (∏ e, bC e) ≤ ∏ e, charged e (x (src e)) (x (dst e)) :=
    Finset.prod_le_prod (fun e _ => (hbC e).le) (fun e _ => hCharged e)
  have hZ : (∏ e, bZ e) *
      (∏ e, min (1 + (m (block (src₀ e)) : ℝ)) (1 + (m (block (dst₀ e)) : ℝ))) ≤
      ∏ e, neutral e (x (src₀ e)) (x (dst₀ e)) := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_le_prod
    · intro e _
      exact mul_nonneg (hbZ e).le (le_min (by positivity) (by positivity))
    · intro e _
      exact (mul_le_mul_of_nonneg_left (min_le_min (hxM _) (hxM _)) (hbZ e).le).trans
        (hneutral e _ _ (hxK _) (hxK _))
  have hVA : 0 ≤ ∏ v, (1 + 3 * x v) ^ a v :=
    Finset.prod_nonneg fun v _ => rpow_nonneg (by linarith [hx0 v]) _
  have hCA : 0 ≤ ∏ e, charged e (x (src e)) (x (dst e)) :=
    Finset.prod_nonneg fun e _ => (hbC e).le.trans (hCharged e)
  have hsmallZ : 0 ≤ (∏ e, bZ e) *
      (∏ e, min (1 + (m (block (src₀ e)) : ℝ)) (1 + (m (block (dst₀ e)) : ℝ))) :=
    mul_nonneg (Finset.prod_nonneg fun e _ => (hbZ e).le)
      (Finset.prod_nonneg fun _ _ => le_min (by positivity) (by positivity))
  unfold shiftedBlockKernel
  rw [← rpow_product_grouped a block (fun b => 1 + (m b : ℝ)) (fun _ => by positivity)]
  calc
    _ = (((∏ v, (3 * (K : ℝ) + 4) ^ (-|a v|)) *
          (∏ v, (1 + (m (block v) : ℝ)) ^ a v)) * (∏ e, bC e)) *
          ((∏ e, bZ e) *
            ∏ e, min (1 + (m (block (src₀ e)) : ℝ)) (1 + (m (block (dst₀ e)) : ℝ))) := by
      unfold deepBoxWordConstant
      ring
    _ ≤ _ := mul_le_mul
      (mul_le_mul hV hC (Finset.prod_nonneg fun e _ => (hbC e).le) hVA)
      hZ hsmallZ (mul_nonneg hVA hCA)

/-- The strict subset conditions are necessary for any integrable kernel
with the stated deep charged and neutral lower bounds. No upper bound,
heat representation, or contraction conclusion is assumed. -/
theorem finiteDurationDepthKernel_subset_cost_negative
    [Fintype V] [Fintype B] [DecidableEq B] [Fintype C] [Fintype Z]
    (a : V → ℝ) (block : V → B) (rep : B → V)
    (hrep : ∀ b, block (rep b) = b) (src dst : C → V) (src₀ dst₀ : Z → V)
    (hsame : ∀ e, block (src e) = block (dst e))
    (charged : C → ℝ → ℝ → ℝ) (neutral : Z → ℝ → ℝ → ℝ)
    (K : ℕ) (hK : 1 ≤ K) (bC : C → ℝ) (bZ : Z → ℝ)
    (hbC : ∀ e, 0 < bC e) (hbZ : ∀ e, 0 < bZ e)
    (hcharged : ∀ e z w, (K : ℝ) ≤ z → (K : ℝ) ≤ w → |z - w| ≤ 1 →
      bC e ≤ charged e z w)
    (hneutral : ∀ e z w, (K : ℝ) ≤ z → (K : ℝ) ≤ w →
      bZ e * min z w ≤ neutral e z w)
    (hf : IntegrableOn (finiteDurationDepthKernel a charged neutral src dst src₀ dst₀)
      nonnegativeBlockDomain) :
    ∀ S : Finset B, S.Nonempty →
      subsetCost (contractedExponent a block)
        (fun e => block (src₀ e)) (fun e => block (dst₀ e)) S < 0 := by
  apply (summable_unitBlockWeight_iff_subset_cost_negative (contractedExponent a block)
    (fun e => block (src₀ e)) (fun e => block (dst₀ e))).mp
  apply summable_of_integrableOn_unitBox_lower (deepLatticeLift block K)
    (deepLatticeLift_injective block rep hrep K)
    (finiteDurationDepthKernel a charged neutral src dst src₀ dst₀)
    (fun m : B → ℕ => shiftedBlockKernel (contractedExponent a block)
      (fun e => block (src₀ e)) (fun e => block (dst₀ e)) (fun b => (m b : ℝ)))
    (deepBoxWordConstant a bC bZ K) (deepBoxWordConstant_pos a bC bZ K hbC hbZ)
  · intro m
    exact shiftedBlockKernel_nonneg (contractedExponent a block)
      (fun e => block (src₀ e)) (fun e => block (dst₀ e))
      (fun b _ => (show (0 : ℝ) ≤ (m b : ℝ) from Nat.cast_nonneg (m b)))
  · intro m x hx
    exact finiteDurationDepthKernel_deepBox_lower a block src dst src₀ dst₀ hsame
      charged neutral K hK bC bZ hbC hbZ hcharged hneutral m hx
  · exact hf

/-- A finite-duration comparison theorem. The actual heat-kernel bridge
must supply measurability, positivity, Green domination and the two deep
lower bounds. Subject to those explicit analytic inputs, the exact
canonical charged-component criterion follows. -/
theorem finiteDurationDepthKernel_integrable_iff
    [Fintype V] [Fintype C] [Fintype Z]
    (a : V → ℝ) (mode : C → ℤ) (src dst : C → V) (src₀ dst₀ : Z → V)
    (hmode : ∀ e, mode e ≠ 0)
    (charged : C → ℝ → ℝ → ℝ) (neutral : Z → ℝ → ℝ → ℝ)
    (hMeas : Measurable (finiteDurationDepthKernel a charged neutral src dst src₀ dst₀))
    (hNonneg : ∀ x ∈ nonnegativeBlockDomain,
      0 ≤ finiteDurationDepthKernel a charged neutral src dst src₀ dst₀ x)
    (hUpper : ∀ x ∈ nonnegativeBlockDomain,
      finiteDurationDepthKernel a charged neutral src dst src₀ dst₀ x ≤
        mixedGreenKernel a mode src dst src₀ dst₀ x)
    (K : ℕ) (hK : 1 ≤ K) (bC : C → ℝ) (bZ : Z → ℝ)
    (hbC : ∀ e, 0 < bC e) (hbZ : ∀ e, 0 < bZ e)
    (hcharged : ∀ e z w, (K : ℝ) ≤ z → (K : ℝ) ≤ w → |z - w| ≤ 1 →
      bC e ≤ charged e z w)
    (hneutral : ∀ e z w, (K : ℝ) ≤ z → (K : ℝ) ≤ w →
      bZ e * min z w ≤ neutral e z w) :
    IntegrableOn (finiteDurationDepthKernel a charged neutral src dst src₀ dst₀)
      nonnegativeBlockDomain ↔
      ∀ S : Finset (ChargedComponent src dst), S.Nonempty →
        subsetCost (contractedExponent a (chargedComponentMap src dst))
          (fun e => chargedComponentMap src dst (src₀ e))
          (fun e => chargedComponentMap src dst (dst₀ e)) S < 0 := by
  constructor
  · exact finiteDurationDepthKernel_subset_cost_negative a
      (chargedComponentMap src dst) (chargedComponentRepresentative src dst)
      (chargedComponent_representative src dst) src dst src₀ dst₀
      (chargedComponent_same_edge src dst) charged neutral K hK bC bZ hbC hbZ hcharged hneutral
  · intro h
    have hgreen := (integrableOn_mixedGreenKernel_iff_charged_components
      a mode src dst src₀ dst₀ hmode).mpr h
    apply hgreen.mono' hMeas.aestronglyMeasurable
    filter_upwards [ae_restrict_mem
      (MeasurableSet.univ_pi fun _ : V => measurableSet_Ici)] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (hNonneg x hx)]
    exact hUpper x hx


end CompletionTruncation

section CompletionChargedRows

/-! Uniform smallness of the actual charged Green row after division by
the leading endpoint factor r². A split at a fixed depth proves the
bound; no heat kernel, spectral expansion, or row-norm estimate is
assumed. This is enough for the charged long-time heat tail comparison.
-/

open Real Set Filter UV.RoughCurvature
open scoped Topology

/-- A uniform error factor obtained by splitting the other endpoint at
depth R. The first term controls its deep part and the exponential term
controls its remaining part when the first endpoint has depth at least
2R. -/
def chargedUniformRowFactor (j : ℤ) (R : ℝ) : ℝ :=
  ((1 + 3 * R) ^ (-2 / 3 : ℝ) + exp (-|(j : ℝ)| * R)) / (2 * |(j : ℝ)|)

theorem charged_depth_weighted_uniform_bound (j : ℤ) (hj : j ≠ 0)
    {R z w : ℝ} (hR : 0 ≤ R) (hz : 2 * R ≤ z) (hw : 0 ≤ w) :
    (1 + 3 * w) ^ (-2 / 3 : ℝ) * collarModeGreen j z w ≤
      chargedUniformRowFactor j R := by
  have ha : 0 < |(j : ℝ)| := abs_pos.mpr (by exact_mod_cast hj)
  have hq : 0 ≤ (1 + 3 * w) ^ (-2 / 3 : ℝ) := rpow_nonneg (by linarith) _
  have hqR : 0 ≤ (1 + 3 * R) ^ (-2 / 3 : ℝ) := rpow_nonneg (by linarith) _
  have hq1 : (1 + 3 * w) ^ (-2 / 3 : ℝ) ≤ 1 :=
    rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
  have he1 : exp (-|(j : ℝ)| * |z - w|) ≤ 1 := by
    apply exp_le_one_iff.mpr
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha.le) (abs_nonneg _)
  have hnum : (1 + 3 * w) ^ (-2 / 3 : ℝ) * exp (-|(j : ℝ)| * |z - w|) ≤
      (1 + 3 * R) ^ (-2 / 3 : ℝ) + exp (-|(j : ℝ)| * R) := by
    by_cases hRw : R ≤ w
    · have hqle : (1 + 3 * w) ^ (-2 / 3 : ℝ) ≤
          (1 + 3 * R) ^ (-2 / 3 : ℝ) :=
        rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by norm_num)
      exact (mul_le_of_le_one_right hq he1).trans
        (hqle.trans (le_add_of_nonneg_right (exp_pos _).le))
    · have hdist : R ≤ |z - w| := by
        have h := le_abs_self (z - w)
        linarith
      have he : exp (-|(j : ℝ)| * |z - w|) ≤ exp (-|(j : ℝ)| * R) := by
        apply exp_le_exp.mpr
        nlinarith
      calc
        _ ≤ 1 * exp (-|(j : ℝ)| * |z - w|) :=
          mul_le_mul_of_nonneg_right hq1 (exp_pos _).le
        _ ≤ exp (-|(j : ℝ)| * R) := by simpa only [one_mul] using he
        _ ≤ _ := le_add_of_nonneg_left hqR
  calc
    _ ≤ (1 + 3 * w) ^ (-2 / 3 : ℝ) *
        (exp (-|(j : ℝ)| * |z - w|) / (2 * |(j : ℝ)|)) :=
      mul_le_mul_of_nonneg_left (collarModeGreen_charged_exponential_upper j hj z w) hq
    _ = ((1 + 3 * w) ^ (-2 / 3 : ℝ) * exp (-|(j : ℝ)| * |z - w|)) /
        (2 * |(j : ℝ)|) := by ring
    _ ≤ _ := div_le_div_of_nonneg_right hnum (by positivity)

theorem chargedUniformRowFactor_tendsto_zero (j : ℤ) (hj : j ≠ 0) :
    Tendsto (chargedUniformRowFactor j) atTop (𝓝 0) := by
  have ha : 0 < |(j : ℝ)| := abs_pos.mpr (by exact_mod_cast hj)
  have hlin : Tendsto (fun R : ℝ => 1 + 3 * R) atTop atTop :=
    tendsto_atTop_add_const_left atTop 1
      ((tendsto_const_mul_atTop_of_pos (by norm_num : (0 : ℝ) < 3)).mpr tendsto_id)
  have hp : Tendsto (fun R : ℝ => (1 + 3 * R) ^ (-2 / 3 : ℝ)) atTop (𝓝 0) := by
    convert (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2 / 3)).comp hlin using 1;
      norm_num [Function.comp_def]
  have he : Tendsto (fun R : ℝ => exp (-|(j : ℝ)| * R)) atTop (𝓝 0) := by
    simpa only [neg_mul] using tendsto_exp_neg_atTop_nhds_zero.comp
      ((tendsto_const_mul_atTop_of_pos ha).mpr tendsto_id)
  simpa only [chargedUniformRowFactor, zero_add, zero_div] using
    (hp.add he).div_const (2 * |(j : ℝ)|)

theorem collarRadius_square {z : ℝ} (hz : 0 ≤ z) :
    collarRadius z ^ 2 = (1 + 3 * z) ^ (-2 / 3 : ℝ) := by
  unfold collarRadius
  rw [← rpow_mul_natCast (by linarith : 0 ≤ 1 + 3 * z)]
  congr 1
  norm_num

/-- An explicit bound for the literal radial Green kernel, uniform in
the second radial endpoint throughout its whole original interval. -/
theorem modeRadialGreen_uniform_depth_bound (j : ℤ) (hj : j ≠ 0)
    {R r s : ℝ} (hR : 0 ≤ R) (hr : r ∈ Ioo (0 : ℝ) 1)
    (hs : s ∈ Ioo (0 : ℝ) 1) (hdepth : 2 * R ≤ collarDepth r) :
    |modeRadialGreen j r s| ≤ chargedUniformRowFactor j R * r ^ 2 := by
  have hw : 0 ≤ collarDepth s := (collarDepth_in_positive_halfline hs).le
  have h := charged_depth_weighted_uniform_bound j hj hR hdepth hw
  have hsquare : s ^ 2 = (1 + 3 * collarDepth s) ^ (-2 / 3 : ℝ) := by
    calc
      s ^ 2 = collarRadius (collarDepth s) ^ 2 := by rw [collarRadius_depth hs.1]
      _ = _ := collarRadius_square hw
  rw [abs_of_nonneg (modeRadialGreen_nonneg j hr hs), modeRadialGreen_exact j hr.1 hs.1]
  calc
    _ = r ^ 2 * (s ^ 2 * collarModeGreen j (collarDepth r) (collarDepth s)) := by ring
    _ ≤ r ^ 2 * chargedUniformRowFactor j R :=
      mul_le_mul_of_nonneg_left (by simpa only [← hsquare] using h) (sq_nonneg r)
    _ = _ := mul_comm _ _

theorem modeRadialGreen_uniform_small_deep (j : ℤ) (hj : j ≠ 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ r ∈ Ioo (0 : ℝ) 1, 2 * R ≤ collarDepth r →
      ∀ s ∈ Ioo (0 : ℝ) 1, |modeRadialGreen j r s| ≤ ε * r ^ 2 := by
  have he : ∀ᶠ R in atTop, chargedUniformRowFactor j R < ε :=
    (tendsto_order.mp (chargedUniformRowFactor_tendsto_zero j hj)).2 ε hε
  obtain ⟨R, hR⟩ := eventually_atTop.mp he
  refine ⟨max R 1, le_max_right _ _, ?_⟩
  intro r hr hdepth s hs
  have hnonneg : (0 : ℝ) ≤ max R 1 := le_trans (by norm_num) (le_max_right _ _)
  calc
    _ ≤ chargedUniformRowFactor j (max R 1) * r ^ 2 :=
      modeRadialGreen_uniform_depth_bound j hj hnonneg hr hs hdepth
    _ ≤ ε * r ^ 2 := mul_le_mul_of_nonneg_right (hR _ (le_max_left _ _)).le (sq_nonneg r)

theorem collarDepth_antitone_of_pos {r s : ℝ} (hr : 0 < r) (hrs : r ≤ s) :
    collarDepth s ≤ collarDepth r := by
  have h := inv_anti₀ (pow_pos hr 3) (pow_le_pow_left₀ hr.le hrs 3)
  unfold collarDepth
  linarith

/-- Uniform little-o in the concrete endpoint variable. The inequality
is exactly the epsilon form of sup_s |G_j(r,s)| / r² tending to zero as
r tends to zero through the original radial interval. -/
theorem modeRadialGreen_uniform_small_near_tip (j : ℤ) (hj : j ≠ 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ ∈ Ioo (0 : ℝ) 1, ∀ r ∈ Ioo (0 : ℝ) ρ,
      ∀ s ∈ Ioo (0 : ℝ) 1, |modeRadialGreen j r s| ≤ ε * r ^ 2 := by
  obtain ⟨R, hR, hbound⟩ := modeRadialGreen_uniform_small_deep j hj hε
  let ρ := collarRadius (2 * R)
  have hρ : ρ ∈ Ioo (0 : ℝ) 1 := collarRadius_in_unit_interval (by linarith)
  refine ⟨ρ, hρ, ?_⟩
  intro r hr s hs
  have hrunit : r ∈ Ioo (0 : ℝ) 1 := ⟨hr.1, hr.2.trans hρ.2⟩
  have hdepth : 2 * R ≤ collarDepth r := by
    have h := collarDepth_antitone_of_pos hr.1 hr.2.le
    change collarDepth (collarRadius (2 * R)) ≤ collarDepth r at h
    rwa [collarDepth_radius (by linarith : 0 ≤ 2 * R)] at h
  exact hbound r hrunit hdepth s hs


end CompletionChargedRows

section CompletionAngularSummability

/-! Summation of the actual angular Green amplitudes. For a word with
at least two edges, two shifted square-summable factors control the
whole product. This is the discrete part of the all-charged upper bound;
the uniform radial model and its actual heat identification remain
separate steps.
-/

open UV.RoughCurvature
open scoped BigOperators

theorem angularWeight_le_one (j : ℤ) : angularWeight j ≤ 1 := by
  by_cases hj : j = 0
  · subst j
    norm_num [angularWeight]
  · have ha : 1 ≤ |(j : ℝ)| := by exact_mod_cast Int.one_le_abs hj
    rw [angularWeight, if_neg hj]
    exact (inv_le_one₀ (by linarith : 0 < 2 * |(j : ℝ)|)).mpr (by linarith)

theorem summable_angularWeight_square_shift (σ : ℤ) :
    Summable (fun m : ℤ => angularWeight (m + σ) ^ 2) := by
  simpa only [Function.comp_def] using
    angularWeight_square_sum.summable.comp_injective
      (show Function.Injective (fun m : ℤ => m + σ) from fun _ _ h => add_right_cancel h)

theorem summable_angularWeight_two_shifts (σ τ : ℤ) :
    Summable (fun m : ℤ => angularWeight (m + σ) * angularWeight (m + τ)) := by
  have hs := (summable_angularWeight_square_shift σ).add
    (summable_angularWeight_square_shift τ)
  apply Summable.of_nonneg_of_le
    (fun m => mul_nonneg (angularWeight_nonneg _) (angularWeight_nonneg _)) _
    (hs.div_const 2)
  intro m
  nlinarith [sq_nonneg (angularWeight (m + σ) - angularWeight (m + τ))]

/-- Every cyclic word with at least two intervals has a summable product
of shifted angular amplitudes. Exceptional zero-mode factors are set to
one in `angularWeight`, so they cause no artificial division by zero. -/
theorem summable_angularWeight_shift_product {n : ℕ} (σ : Fin (n + 2) → ℤ) :
    Summable (fun m : ℤ => ∏ i, angularWeight (m + σ i)) := by
  apply Summable.of_nonneg_of_le
    (fun _ => Finset.prod_nonneg fun _ _ => angularWeight_nonneg _) _
    (summable_angularWeight_two_shifts (σ 0) (σ (0 : Fin (n + 1)).succ))
  intro m
  have hrest : (∏ i : Fin n, angularWeight (m + σ i.succ.succ)) ≤ 1 :=
    Finset.prod_le_one (fun _ _ => angularWeight_nonneg _)
      (fun _ _ => angularWeight_le_one _)
  rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
  have hmid := mul_le_mul_of_nonneg_left hrest
    (angularWeight_nonneg (m + σ (0 : Fin (n + 1)).succ))
  simpa only [mul_one] using
    mul_le_mul_of_nonneg_left hmid (angularWeight_nonneg (m + σ 0))


end CompletionAngularSummability

end UV.ExpandedNormalWord

-- BEGIN EMBEDDED NORMAL-WORD AXIOM GATE
run_cmd do
  let env ← Lean.getEnv
  let expected : Array Lean.Name := #[
    `UV.ExpandedNormalWord.subsetCost_empty,
    `UV.ExpandedNormalWord.exponent_zero,
    `UV.ExpandedNormalWord.dyadicWeight_pos,
    `UV.ExpandedNormalWord.nat_cast_drop_add,
    `UV.ExpandedNormalWord.min_cast_drop_add,
    `UV.ExpandedNormalWord.exponent_drop,
    `UV.ExpandedNormalWord.levelSet_drop,
    `UV.ExpandedNormalWord.mass_drop,
    `UV.ExpandedNormalWord.exponent_eq_sum_level_cost,
    `UV.ExpandedNormalWord.exists_uniform_negative_margin,
    `UV.ExpandedNormalWord.subsetCost_eq_sum_add_internal_edge_count,
    `UV.ExpandedNormalWord.exponent_le_negative_mass,
    `UV.ExpandedNormalWord.geometric_product_eq,
    `UV.ExpandedNormalWord.dyadicWeight_le_geometric_product,
    `UV.ExpandedNormalWord.summable_geometric_product,
    `UV.ExpandedNormalWord.summable_dyadicWeight_of_subset_cost_negative,
    `UV.ExpandedNormalWord.subsetRay_injective,
    `UV.ExpandedNormalWord.exponent_subsetRay,
    `UV.ExpandedNormalWord.dyadicWeight_subsetRay,
    `UV.ExpandedNormalWord.subset_cost_negative_of_summable_dyadicWeight,
    `UV.ExpandedNormalWord.summable_dyadicWeight_iff,
    `UV.ExpandedNormalWord.summable_dyadicWeight_iff_internal_edge_count,
    `UV.ExpandedNormalWord.not_summable_dyadicWeight_of_nonnegative_subset,
    `UV.ExpandedNormalWord.two_opposite_shifts_dyadic_iff,
    `UV.ExpandedNormalWord.four_alternating_shifts_dyadic_iff,
    `UV.ExpandedNormalWord.collarModeGreen_charged_factorization,
    `UV.ExpandedNormalWord.collarModeGreen_charged_exponential_upper,
    `UV.ExpandedNormalWord.chargedGreenDeepConstant_pos,
    `UV.ExpandedNormalWord.collarModeGreen_charged_deep_lower,
    `UV.ExpandedNormalWord.integrableOn_blockKernel_dyadicBox,
    `UV.ExpandedNormalWord.boxIntegral_nonneg,
    `UV.ExpandedNormalWord.integral_norm_blockKernel_dyadicBox,
    `UV.ExpandedNormalWord.boxIntegral_dyadic_bounds,
    `UV.ExpandedNormalWord.integrableOn_blockKernel_iff_summable_dyadicWeight,
    `UV.ExpandedNormalWord.integrableOn_blockKernel_iff_subset_cost_negative,
    `UV.ExpandedNormalWord.integrableOn_blockKernel_iff_internal_edge_count,
    `UV.ExpandedNormalWord.not_integrableOn_blockKernel_of_nonnegative_subset,
    `UV.ExpandedNormalWord.two_opposite_shifts_block_integral_iff,
    `UV.ExpandedNormalWord.four_alternating_shifts_block_integral_iff,
    `UV.ExpandedNormalWord.lowerBoxConstant_pos,
    `UV.ExpandedNormalWord.upperBoxConstant_pos,
    `UV.ExpandedNormalWord.baseKernel_pos,
    `UV.ExpandedNormalWord.min_scaled_upper,
    `UV.ExpandedNormalWord.blockKernel_dyadicBox_bounds,
    `UV.ExpandedNormalWord.boxVolume_mul_baseKernel,
    `UV.ExpandedNormalWord.mem_blockDomain,
    `UV.ExpandedNormalWord.mem_dyadicBox,
    `UV.ExpandedNormalWord.measurableSet_dyadicBox,
    `UV.ExpandedNormalWord.dyadicBox_subset_domain,
    `UV.ExpandedNormalWord.dyadicBox_coordinate_pos,
    `UV.ExpandedNormalWord.dyadicBoxes_cover,
    `UV.ExpandedNormalWord.dyadicBoxes_disjoint,
    `UV.ExpandedNormalWord.dyadic_width,
    `UV.ExpandedNormalWord.dyadicBox_volume_ne_top,
    `UV.ExpandedNormalWord.dyadicBox_volume_toReal,
    `UV.ExpandedNormalWord.boxVolume_pos,
    `UV.ExpandedNormalWord.rpow_dyadic_comparison,
    `UV.ExpandedNormalWord.dyadic_min,
    `UV.ExpandedNormalWord.blockKernel_pos_on_domain,
    `UV.ExpandedNormalWord.continuousOn_blockKernel_dyadicBox,
    `UV.ExpandedNormalWord.neutralUpperConstant_pos,
    `UV.ExpandedNormalWord.neutralLowerConstant_pos,
    `UV.ExpandedNormalWord.rpow_uniform_comparison,
    `UV.ExpandedNormalWord.measurable_neutralDepthKernel,
    `UV.ExpandedNormalWord.measurable_shiftedBlockKernel,
    `UV.ExpandedNormalWord.neutralDepthKernel_nonneg,
    `UV.ExpandedNormalWord.shiftedBlockKernel_nonneg,
    `UV.ExpandedNormalWord.neutralDepthKernel_upper,
    `UV.ExpandedNormalWord.neutralDepthKernel_shift_lower,
    `UV.ExpandedNormalWord.integrableOn_neutralDepthKernel_iff_shifted,
    `UV.ExpandedNormalWord.integrableOn_neutralDepthKernel_iff_subset_cost_negative,
    `UV.ExpandedNormalWord.restrict_positiveBlockDomain,
    `UV.ExpandedNormalWord.neutralDepthKernel_lintegral_ne_top_iff,
    `UV.ExpandedNormalWord.radial_change_arbitrary_power,
    `UV.ExpandedNormalWord.modeRadialGreen_exact,
    `UV.ExpandedNormalWord.modeRadialGreen_nonneg,
    `UV.ExpandedNormalWord.radialGreenWord_factorization,
    `UV.ExpandedNormalWord.depthGreenWord_nonneg,
    `UV.ExpandedNormalWord.measurable_collarDepth,
    `UV.ExpandedNormalWord.measurable_depthVertexWeight,
    `UV.ExpandedNormalWord.measurable_collarModeGreen,
    `UV.ExpandedNormalWord.measurable_collarModeGreen_coordinates,
    `UV.ExpandedNormalWord.radialPowerMeasure_map,
    `UV.ExpandedNormalWord.pi_withDensity_real,
    `UV.ExpandedNormalWord.product_radial_change,
    `UV.ExpandedNormalWord.measurable_depthGreenWord,
    `UV.ExpandedNormalWord.radialPowerMeasure_pi,
    `UV.ExpandedNormalWord.depthPowerMeasure_pi,
    `UV.ExpandedNormalWord.product_radial_change_unweighted,
    `UV.ExpandedNormalWord.radialGreenWord_lintegral_eq_depthGreenWord,
    `UV.ExpandedNormalWord.blockDomain_preimage_add_one,
    `UV.ExpandedNormalWord.integrableOn_shiftedBlockKernel_iff,
    `UV.ExpandedNormalWord.integrableOn_shiftedBlockKernel_iff_subset_cost_negative,
    `UV.ExpandedNormalWord.shifted_block_integral_iff_internal_edge_count,
    `UV.ExpandedNormalWord.neutralLeft_hasDerivAt,
    `UV.ExpandedNormalWord.neutralLeft_laplacian,
    `UV.ExpandedNormalWord.neutralRight_hasDerivAt,
    `UV.ExpandedNormalWord.neutralRight_laplacian,
    `UV.ExpandedNormalWord.neutral_wronskian,
    `UV.ExpandedNormalWord.neutralCollarGreen_fundamental_formula,
    `UV.ExpandedNormalWord.neutralCollarGreen_dirichlet_values,
    `UV.ExpandedNormalWord.neutralGreenApplied_boundary_values,
    `UV.ExpandedNormalWord.neutralGreen_solves,
    `UV.ExpandedNormalWord.neutralGreenApplied_eq_integral,
    `UV.ExpandedNormalWord.depthGreenWord_all_neutral,
    `UV.ExpandedNormalWord.radialGreenWord_all_neutral_finite_iff,
    `UV.ExpandedNormalWord.mem_unitBox,
    `UV.ExpandedNormalWord.measurableSet_unitBox,
    `UV.ExpandedNormalWord.unitBox_subset_domain,
    `UV.ExpandedNormalWord.unitBoxes_cover,
    `UV.ExpandedNormalWord.unitBoxes_disjoint,
    `UV.ExpandedNormalWord.unitBox_volume,
    `UV.ExpandedNormalWord.unitBox_volume_ne_top,
    `UV.ExpandedNormalWord.integrableOn_iff_summable_of_unitBox_bounds,
    `UV.ExpandedNormalWord.mixedLowerConstant_pos,
    `UV.ExpandedNormalWord.mixedUpperConstant_pos,
    `UV.ExpandedNormalWord.chargeVariation_nonneg,
    `UV.ExpandedNormalWord.measurable_mixedModel,
    `UV.ExpandedNormalWord.mixedModel_pos,
    `UV.ExpandedNormalWord.mixedLatticeWeight_pos,
    `UV.ExpandedNormalWord.unitBox_edge_variation,
    `UV.ExpandedNormalWord.unitBox_chargeVariation,
    `UV.ExpandedNormalWord.mixedModel_unitBox_bounds,
    `UV.ExpandedNormalWord.integrableOn_mixedModel_iff_summable,
    `UV.ExpandedNormalWord.summable_unitBlockWeight_iff_subset_cost_negative,
    `UV.ExpandedNormalWord.summable_shifted_rpow_mul_exp,
    `UV.ExpandedNormalWord.offsetDecay_pos,
    `UV.ExpandedNormalWord.summable_offsetDecay,
    `UV.ExpandedNormalWord.summable_finite_integer_product,
    `UV.ExpandedNormalWord.summable_offsetDecay_product,
    `UV.ExpandedNormalWord.chargedAdjacent_symmetric,
    `UV.ExpandedNormalWord.chargeVariation_edge_le,
    `UV.ExpandedNormalWord.chargedAdjacent_difference_le,
    `UV.ExpandedNormalWord.chargedPath_difference_bound,
    `UV.ExpandedNormalWord.chargedComponents_offset_bound,
    `UV.ExpandedNormalWord.rpow_product_grouped,
    `UV.ExpandedNormalWord.latticeLift_injective,
    `UV.ExpandedNormalWord.latticeEncoding_injective,
    `UV.ExpandedNormalWord.latticeOffsets_cast,
    `UV.ExpandedNormalWord.mixedLatticeWeight_lift,
    `UV.ExpandedNormalWord.summable_contracted_of_summable_mixed,
    `UV.ExpandedNormalWord.shifted_coordinate_offset_bound,
    `UV.ExpandedNormalWord.shifted_rpow_offset_bound,
    `UV.ExpandedNormalWord.one_le_offsetProduct,
    `UV.ExpandedNormalWord.coordinate_le_offsetProduct,
    `UV.ExpandedNormalWord.vertexProduct_offset_bound,
    `UV.ExpandedNormalWord.neutralProduct_offset_bound,
    `UV.ExpandedNormalWord.offsetDecay_product_factorization,
    `UV.ExpandedNormalWord.mixedLatticeWeight_le_contracted_offsets,
    `UV.ExpandedNormalWord.summable_mixed_iff_contracted,
    `UV.ExpandedNormalWord.summable_mixed_iff_subset_cost_negative,
    `UV.ExpandedNormalWord.integrableOn_mixedModel_iff_subset_cost_negative,
    `UV.ExpandedNormalWord.chargedComponent_representative,
    `UV.ExpandedNormalWord.chargedComponent_same_edge,
    `UV.ExpandedNormalWord.chargedComponent_connected,
    `UV.ExpandedNormalWord.integrableOn_mixedModel_iff_charged_components,
    `UV.ExpandedNormalWord.chargedGreenAmplitude_pos,
    `UV.ExpandedNormalWord.chargedGreen_unit_exponential_upper,
    `UV.ExpandedNormalWord.chargedGreen_exponential_lower,
    `UV.ExpandedNormalWord.chargedFrequencyBound_pos,
    `UV.ExpandedNormalWord.chargedFrequency_le_bound,
    `UV.ExpandedNormalWord.mixedGreenUpperConstant_pos,
    `UV.ExpandedNormalWord.mixedGreenLowerConstant_pos,
    `UV.ExpandedNormalWord.measurable_mixedGreenKernel,
    `UV.ExpandedNormalWord.mixedGreenKernel_nonneg,
    `UV.ExpandedNormalWord.chargedExponential_product,
    `UV.ExpandedNormalWord.mixedGreenKernel_upper,
    `UV.ExpandedNormalWord.mixedGreenKernel_shift_lower,
    `UV.ExpandedNormalWord.integrableOn_mixedGreenKernel_iff_charged_components,
    `UV.ExpandedNormalWord.mixedGreenKernel_lintegral_ne_top_iff,
    `UV.ExpandedNormalWord.cyclicBlockExponent_eq,
    `UV.ExpandedNormalWord.depthGreenWord_eq_mixedGreenKernel,
    `UV.ExpandedNormalWord.radialGreenWord_finite_iff_charged_components,
    `UV.ExpandedNormalWord.deepLatticeLift_injective,
    `UV.ExpandedNormalWord.deep_unitBox_coordinates,
    `UV.ExpandedNormalWord.deep_unitBox_depth,
    `UV.ExpandedNormalWord.deep_unitBox_charged_difference,
    `UV.ExpandedNormalWord.summable_of_integrableOn_unitBox_lower,
    `UV.ExpandedNormalWord.deepBoxWordConstant_pos,
    `UV.ExpandedNormalWord.deep_unitBox_vertex_bound,
    `UV.ExpandedNormalWord.finiteDurationDepthKernel_deepBox_lower,
    `UV.ExpandedNormalWord.finiteDurationDepthKernel_subset_cost_negative,
    `UV.ExpandedNormalWord.finiteDurationDepthKernel_integrable_iff,
    `UV.ExpandedNormalWord.charged_depth_weighted_uniform_bound,
    `UV.ExpandedNormalWord.chargedUniformRowFactor_tendsto_zero,
    `UV.ExpandedNormalWord.collarRadius_square,
    `UV.ExpandedNormalWord.modeRadialGreen_uniform_depth_bound,
    `UV.ExpandedNormalWord.modeRadialGreen_uniform_small_deep,
    `UV.ExpandedNormalWord.collarDepth_antitone_of_pos,
    `UV.ExpandedNormalWord.modeRadialGreen_uniform_small_near_tip,
    `UV.ExpandedNormalWord.angularWeight_le_one,
    `UV.ExpandedNormalWord.summable_angularWeight_square_shift,
    `UV.ExpandedNormalWord.summable_angularWeight_two_shifts,
    `UV.ExpandedNormalWord.summable_angularWeight_shift_product]
  for name in expected do
    unless env.contains name do
      throwError "Missing current normal-word support theorem {name}"
  Lean.logInfo m!"Normal-word current support presence: {expected.size} theorems"
  let allowed : Array Lean.Name := #[`propext, `Classical.choice, `Quot.sound]
  let names := env.constants.toList.filterMap fun (name, _) =>
    if (`UV.ExpandedNormalWord).isPrefixOf name ||
        name.toString.startsWith "_private.UV.ExpandedNormalWord" then
      some name else none
  let foundation : Array Lean.Name := #[
    `UV.RoughCurvature.collarRadius,
    `UV.RoughCurvature.collarRadius_in_unit_interval,
    `UV.RoughCurvature.collarDepth_in_positive_halfline,
    `UV.RoughCurvature.collarRadius_depth,
    `UV.RoughCurvature.collarDepth_radius,
    `UV.RoughCurvature.collar_radius_hasDerivAt,
    `UV.RoughCurvature.collar_weighted_radial_change,
    `UV.RoughCurvature.neutralCollarGreen,
    `UV.RoughCurvature.neutral_collar_green_exact]
  let action : Lean.CollectAxioms.M Unit := do
    for name in names do Lean.CollectAxioms.collect name
    for name in foundation do Lean.CollectAxioms.collect name
  let (_, state) := (action.run env).run {}
  for dependency in state.axioms do
    unless allowed.contains dependency do
      throwError "Unapproved axiom {dependency} in normal-word current Green/transfer criterion"
  Lean.logInfo m!"Normal-word current Green/transfer namespace audited: {names.length} declarations"
  Lean.logInfo m!"Coordinate foundation audited: {foundation.size} declarations"
  Lean.logInfo m!"Normal-word current Green/transfer transitive axioms: {state.axioms.toList}"
-- END EMBEDDED NORMAL-WORD AXIOM GATE
