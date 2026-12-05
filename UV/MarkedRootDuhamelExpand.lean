import UV.MarkedRootDuhamelBounds

/-! Expansion of the actual noncommutative photon words into ordered paths.
Each contact retains both ordered occurrences, even with repeated modes.
The scalar term is an explicit product over the incoming/outgoing slots. -/

noncomputable section
open MeasureTheory Set Real UV.SectorPlane
namespace UV.MarkedRoot.OrderedAction

variable {b : NormalReciprocalBasis} {ι : Type*} [Fintype ι]
abbrev RawPath (ι : Type*) (n : ℕ) := Fin n → Label ι × Slot

def rawLabels {n : ℕ} (c : RawPath ι n) := List.ofFn fun j => (c j).1

def rawSlots {n : ℕ} (s : Slot) (c : RawPath ι n) : Fin (n+1) → Slot :=
  Fin.cons s (fun j => (c j).2)

def rawWord {n : ℕ} (c : RawPath ι n) : FreeMonoid ι :=
  (List.ofFn fun j => occurrences (c j).1).prod

def rawDegree {n : ℕ} (c : RawPath ι n) : ℕ := ∑ j, degree (c j).1

def rawState {n : ℕ} (A : Probes b ι) (x : Line b) (c : RawPath ι n) (j : Fin (n+1)) : Line b :=
  (x.1 - (((rawLabels c).take j.val).map (transfer A)).sum, rawSlots x.2 c j)

omit [Fintype ι] in
theorem rawState_zero {n : ℕ} (A : Probes b ι) (x : Line b) (c : RawPath ι n) :
    rawState A x c 0 = x := by simp [rawState,rawSlots]

omit [Fintype ι] in
theorem rawState_succ {n : ℕ} (A : Probes b ι) (x : Line b) (c : RawPath ι (n+1))
    (j : Fin (n+1)) :
    rawState A x c j.succ = rawState A (next A x (c 0).1 (c 0).2) (fun i => c i.succ) j := by
  simp only [rawState,rawLabels,List.ofFn_succ,List.take_succ_cons,Fin.val_succ,
    List.map_cons,List.sum_cons,rawSlots,Fin.cons_succ,next]
  congr 1
  · abel
  · refine Fin.cases ?_ (fun k => ?_) j <;> simp [Fin.cons]

/-- Literal product of the free heat intervals and signed Hessian entries,
with the final datum at the actual transported momentum and slot. -/
def rawWeight {n : ℕ} (A : Probes b ι) (a : OSFourSpace) (r sign : ℝ) (vector : Bool)
    (τ : Fin (n+1) → ℝ) (f : Line b → ℝ) (x : Line b) (c : RawPath ι n) : ℝ :=
  (∏ j : Fin n, heat a (τ j.castSucc) (rawState A x c j.castSucc) *
    vertex A a r sign vector (rawState A x c j.castSucc) (c j).2 (c j).1) *
      (heat a (τ (Fin.last n)) (rawState A x c (Fin.last n)) * f (rawState A x c (Fin.last n)))

omit [Fintype ι] in
theorem rawWeight_succ {n : ℕ} (A : Probes b ι) (a : OSFourSpace) (r sign : ℝ) (vector : Bool)
    (τ : Fin (n+2) → ℝ) (f : Line b → ℝ) (x : Line b) (c : RawPath ι (n+1)) :
    rawWeight A a r sign vector τ f x c =
      (heat a (τ 0) x * vertex A a r sign vector x (c 0).2 (c 0).1) *
      rawWeight A a r sign vector (fun j => τ j.succ) f (next A x (c 0).1 (c 0).2) (fun i => c i.succ) := by
  simp only [rawWeight,Fin.prod_univ_succ,Fin.castSucc_zero,rawState_zero,
    ←Fin.succ_castSucc,←Fin.succ_last,rawState_succ]
  ring

/-- The complete route recursion is precisely the finite sum of raw paths,
with their original occurrence word, total order and literal coefficient. -/
theorem photonRoutes_raw_paths {n : ℕ} (A : Probes b ι) (a : OSFourSpace) (r sign : ℝ) (vector : Bool)
    (τ : Fin (n+1) → ℝ) (f : Line b → ℝ) (x : Line b) (d : ℕ) :
    photonRoutes A a r sign vector (τ (Fin.last n)) f (List.ofFn fun j : Fin n => τ j.castSucc) x d =
      ∑ c : RawPath ι n, MonoidAlgebra.single (rawWord c) (if rawDegree c = d then
        rawWeight A a r sign vector τ f x c else 0) := by
  classical
  induction n generalizing d x with
  | zero =>
    simp [photonRoutes,rawWord,rawDegree,rawWeight,rawState_zero,eq_comm]
  | succ n ih =>
    simp only [List.ofFn_succ,photonRoutes,Fin.castSucc_zero]
    rw [←Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => Label ι × Slot))]
    simp only [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro l _
    apply Finset.sum_congr rfl
    intro s _
    change _ = ∑ c : RawPath ι n, MonoidAlgebra.single (rawWord (Fin.cons (l,s) c))
      (if rawDegree (Fin.cons (l,s) c) = d then rawWeight A a r sign vector τ f x (Fin.cons (l,s) c) else 0)
    have H (c : RawPath ι n) :
        rawWord (Fin.cons (l,s) c) = occurrences l * rawWord c := by simp [rawWord,List.ofFn_succ]
    have D (c : RawPath ι n) :
        rawDegree (Fin.cons (l,s) c) = degree l + rawDegree c := by
      simp [rawDegree,Fin.sum_univ_succ]
    by_cases h : degree l ≤ d
    · rw [if_pos h]
      change MonoidAlgebra.single _ _ *
          photonRoutes A a r sign vector ((fun j : Fin (n+1) => τ j.succ) (Fin.last n)) f
            (List.ofFn fun j : Fin n => (fun j : Fin (n+1) => τ j.succ) j.castSucc) (next A x l s) (d-degree l) = _
      rw [ih (fun j => τ j.succ) (next A x l s) (d-degree l),Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro c _
      simp only [H,D,MonoidAlgebra.single_mul_single,rawWeight_succ,Fin.cons_zero,Fin.cons_succ]
      by_cases he : rawDegree c = d-degree l
      · rw [if_pos he,if_pos (by omega : degree l + rawDegree c = d)]
      · rw [if_neg he,if_neg (by omega : degree l + rawDegree c ≠ d),mul_zero]
    · rw [if_neg h,mul_zero]
      symm
      apply Finset.sum_eq_zero
      intro c _
      rw [D,if_neg (by omega : degree l + rawDegree c ≠ d),MonoidAlgebra.single_zero]

end UV.MarkedRoot.OrderedAction
