import UV.ContinueWilsonPolygonVariations
import UV.ContinueWilsonWickTwoPoint

/-! Mixed variations of products of the field-dependent parts of closed
Wilson polygons. The zero-background subtraction on each factor selects
exactly the onto assignments of the labelled photons to charged loops. -/
noncomputable section
namespace UV.WilsonRelative
open Finset
open scoped BigOperators Classical

variable {V : Type*} [Fintype V] {a : ℕ}

private theorem avoid_sum (f : Fin a → V) :
    (∑ S : Finset V, (-1 : ℂ)^S.card * (if ∀ i, f i ∉ S then 1 else 0)) =
      if Function.Surjective f then 1 else 0 := by
  classical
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
  simp only [Finset.prod_const_one, mul_one, Finset.powerset_univ, hv] at h
  rw [← h]
  by_cases hs : Function.Surjective f
  · rw [if_pos hs]
    apply Finset.prod_eq_one
    intro v _
    simp only [g,if_pos (hs v),sub_zero]
  · rw [if_neg hs]
    obtain ⟨v,hv⟩ := not_forall.mp hs
    exact Finset.prod_eq_zero (Finset.mem_univ v) (by simp [g,hv])

private theorem mixed_exponential {B : Type*} (S : Finset B) (c : B → ℂ)
    (M : B → Fin a → ℂ) (l : List (Fin a)) (t : Fin a → ℂ) :
    wilsonModeVariation l (fun z => ∑ v ∈ S, c v * Complex.exp (∑ i, z i * M v i)) t =
      ∑ v ∈ S, (l.map (M v)).prod * c v * Complex.exp (∑ i, t i * M v i) := by
  induction l generalizing t with
  | nil => simp [wilsonModeVariation]
  | cons j l ih =>
    simp only [wilsonModeVariation,ih,List.map_cons,List.prod_cons]
    apply HasDerivAt.deriv
    apply HasDerivAt.fun_sum
    intro v _
    have he (x : ℂ) : (∑ i, (t + Pi.single j x : Fin a → ℂ) i * M v i) =
        (∑ i, t i * M v i) + x * M v j := by
      simp [Pi.add_apply,add_mul,Finset.sum_add_distrib,Pi.single_apply,ite_mul]
    simp_rw [he]
    convert (((((hasDerivAt_id (0:ℂ)).mul_const (M v j)).const_add
      (∑ i, t i * M v i)).cexp).const_mul ((l.map (M v)).prod * c v)) using 1; simp; ring

/-- Independent mode amplitudes may be repeatedly differentiated before
any polygon or Maxwell integration. The amplitude of each polygon has
its zero-field value subtracted as in the relative trace logarithm. -/
theorem all_owners (M : V → Fin a → ℂ) :
    wilsonModeVariation (List.ofFn (fun i : Fin a => i))
      (fun t => ∏ v, (Complex.exp (∑ i, t i * M v i) - 1)) 0 =
      ∑ f : Fin a → V, if Function.Surjective f then ∏ i, M (f i) i else 0 := by
  classical
  let modes := fun (S : Finset V) (i : Fin a) => ∑ v, if v ∉ S then M v i else 0
  have he (t : Fin a → ℂ) : (∏ v, (Complex.exp (∑ i, t i * M v i) - 1)) =
      ∑ S : Finset V, (-1:ℂ)^S.card * Complex.exp (∑ i, t i * modes S i) := by
    rw [Finset.prod_sub (fun v : V => Complex.exp (∑ i, t i * M v i)) (fun _ => 1)]
    simp only [Finset.powerset_univ,Finset.prod_const_one,mul_one,← Complex.exp_sum]
    apply Finset.sum_congr rfl
    intro S _
    congr 2
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    simp [modes,Finset.sum_ite,Finset.filter_not,Finset.filter_mem_eq_inter,mul_sub,Finset.mul_sum]
  simp_rw [he]
  rw [mixed_exponential]
  simp only [List.map_ofFn,List.prod_ofFn,Function.comp_apply,Pi.zero_apply,zero_mul,
    Finset.sum_const_zero,Complex.exp_zero,mul_one]
  simp only [modes,Fintype.prod_sum,Fintype.prod_ite_zero,Finset.sum_mul,ite_mul,zero_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro f _
  calc
    _ = (∑ S : Finset V, (-1:ℂ)^S.card * (if ∀ i, f i ∉ S then 1 else 0)) *
        ∏ i, M (f i) i := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro S _
      split_ifs <;> ring
    _ = _ := by rw [avoid_sum]; split_ifs <;> simp

/-- Ordered labelled trace insertions in the exponential of the trace
logarithm carry one factorial per number of polygons. This identity
also applies before removing a finite Fourier or hop cutoff. -/
theorem exponential_insertions {K : Type*} [Fintype K] (w : K → ℂ) :
    Complex.exp (∑ k, w k) = ∑' n : ℕ,
      (∑ f : Fin n → K, ∏ i, w (f i)) / n.factorial := by
  rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div]
  simp only [Fintype.sum_pow]

/-- Apply the onto-owner formula to the original unexpanded Wilson
phases on separate polygonal paths, with both external and internal
photon modes still labelled. -/
theorem polygon_owners (N : V → ℕ) (d : (v : V) → Fin (N v) → OSFourSpace)
    (u : Fin a → SectorPlane.UnitVector OSFourSpace) (p : Fin a → OSFourSpace) :
    wilsonModeVariation (List.ofFn (fun i : Fin a => i))
      (fun t => ∏ v, (wilsonFourierLinks 0 (d v) u p t - 1)) 0 =
      ∑ f : Fin a → V, if Function.Surjective f then
        Complex.I^a * ∏ i, wilsonFiniteMark (d (f i)) (u i) (p i) else 0 := by
  have he (v : V) (t : Fin a → ℂ) : wilsonFourierLinks 0 (d v) u p t =
      Complex.exp (∑ i, t i * (Complex.I * wilsonFiniteMark (d v) (u i) (p i))) := by
    rw [wilson_fourier_links_factor]
    have h (j : Fin (N v)) : wilsonLinkPhase (0:WilsonContinuousConnection)
        (wilsonFiniteStart (d v) j) (d v j) = 1 := by simp [wilsonLinkPhase,wilsonLineIntegral]
    simp only [h,Finset.prod_const_one,one_mul,Finset.mul_sum,mul_left_comm Complex.I]
  simp_rw [he]
  rw [all_owners]
  simp [Finset.prod_mul_distrib]



end UV.WilsonRelative
