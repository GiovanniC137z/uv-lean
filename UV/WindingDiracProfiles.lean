import UV.WindingDiracInsertion

/-! Trace closure and external Fourier tests after removing the conservation
delta. The Schwartz profiles are written in the transfer convention, i.e.
with Fourier argument reflected. -/
noncomputable section

open MeasureTheory Real UV.SectorPlane
open scoped Matrix.Norms.L2Operator SchwartzMap ENNReal

namespace UV.ChargedWord

variable {n r : ℕ}
abbrev Profiles (n : ℕ) := Fin n → 𝓢(OSFourSpace, ℂ)

def legs : Block n → List (Fin n)
  | .inl i => [i]
  | .inr (i,j) => [i,j]

def multilinear (v : Fin r → Block n) : Prop :=
  ((List.ofFn v).flatMap legs).Perm (List.ofFn (id : Fin n → Fin n))

def fields (f : Profiles n) (q : Wave n) := ∏ i, f i (q i)

theorem trace_closure {v : Fin r → Block n} (hv : multilinear v) (q : Wave n) :
    route q v (Fin.last r) = ∑ i, q i := by
  have h := (List.Perm.map q hv).sum_eq
  have he (b : Block n) : ((legs b).map q).sum = transfer q b := by
    rcases b with i | ⟨i,j⟩ <;> simp [legs, transfer]
  have hh (l : List (Block n)) :
      ((l.flatMap legs).map q).sum = (l.map (transfer q)).sum := by
    induction l with
    | nil => simp
    | cons b l ih => simp [List.flatMap_cons, he, ih]
  rw [hh, List.map_ofFn, List.map_ofFn, List.sum_ofFn, List.sum_ofFn] at h
  simpa [route] using h

theorem source_factor {v : Fin r → Block n} (hv : multilinear v)
    (z : Fin n → ℂ) :
    ∏ i, weight z (v i) = ∏ i, z i := by
  have h := (List.Perm.map z hv).prod_eq
  have he (b : Block n) : ((legs b).map z).prod = weight z b := by
    rcases b with i | ⟨i,j⟩ <;> simp [legs, weight]
  have hh (l : List (Block n)) :
      ((l.flatMap legs).map z).prod = (l.map (weight z)).prod := by
    induction l with
    | nil => simp
    | cons b l ih => simp [List.flatMap_cons, he, ih]
  rw [hh, List.map_ofFn, List.map_ofFn, List.prod_ofFn, List.prod_ofFn] at h
  exact h

theorem order_bound {v : Fin r → Block n} (hv : multilinear v) : r ≤ n := by
  have h := hv.length_eq
  rw [List.length_flatMap, List.map_ofFn, List.sum_ofFn, List.length_ofFn] at h
  have h1 (i : Fin r) : 1 ≤ (legs (v i)).length := by
    cases v i <;> simp [legs]
  rw [← h]
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => h1 i)

def envelope (r : ℕ) (f : 𝓢(OSFourSpace, ℂ)) (q : OSFourSpace) :=
  (1+‖q‖)^r * ‖f q‖

theorem envelope_integrable (r : ℕ) (f : 𝓢(OSFourSpace, ℂ)) : Integrable (envelope r f) := by
  apply ((f.integrable.norm.add (f.integrable_pow_mul volume r)).const_mul
    ((2:ℝ)^(r-1))).mono' (by unfold envelope; fun_prop)
  filter_upwards with x
  simp only [envelope, Real.norm_of_nonneg (by positivity : 0 ≤ (1+‖x‖)^r * ‖f x‖)]
  have h := mul_le_mul_of_nonneg_right (add_pow_le zero_le_one (norm_nonneg x) r) (norm_nonneg (f x))
  simpa only [one_pow, mul_assoc, add_mul, one_mul] using h

def tested (r : ℕ) (f : Profiles (n+1)) (x : Wave n) :=
  ‖fields f (momentumExteriorTransfers x)‖ * budget (momentumExteriorTransfers x) ^ r

theorem tested_integrable (r : ℕ) (f : Profiles (n+1)) : Integrable (tested r f) := by
  have hb (x : OSFourSpace) : ‖envelope r (f 0) x‖ ≤
      (2:ℝ)^r * (Finset.Iic (r,0)).sup (fun m : ℕ × ℕ => SchwartzMap.seminorm ℝ m.1 m.2) (f 0) := by
    rw [Real.norm_of_nonneg (by unfold envelope; positivity : 0 ≤ envelope r (f 0) x)]
    simpa only [envelope, norm_iteratedFDeriv_zero] using
      SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (r,0)) le_rfl le_rfl (f 0) x
  have h := momentum_external_tests_integrable volume (0:OSFourSpace)
    (fun i => envelope r (f i)) _ hb (fun _ => by unfold envelope; fun_prop)
    (fun _ => envelope_integrable r _)
  unfold tested
  simpa only [fields, norm_prod, budget, ← Finset.prod_pow, envelope,
    Finset.prod_mul_distrib, mul_comm, momentumExteriorTransfers] using h

end UV.ChargedWord
