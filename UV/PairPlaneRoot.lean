import UV.PairPlaneGaussian
import UV.PairPlaneSimplex
import UV.LocalFinishLimits

noncomputable section
namespace UV.PairPlane
open MeasureTheory MeasureTheory.Measure Set Metric Real Filter
open scoped RealInnerProductSpace ENNReal Topology ComplexConjugate
variable {d : ℕ} {L t x : ℝ}

open ThermalPair.Duhamel
variable {j : ℕ}

abbrev Momentum := OSFourSpace
abbrev UnitPol := SectorPlane.UnitVector Momentum
abbrev Pol (j : ℕ) := Fin (j+1) → UnitPol
abbrev Marks {j : ℕ} (n : Fin (j+1) → ℕ) := ∀ i, Fin (n i) → Momentum

def degree (e : Fin j → ℕ) : Fin (j+1) → ℕ := Fin.snoc e 0
def slot (a : UnitPol) (e : ℕ) {n : ℕ} (q : Fin n → Momentum) (v : ℝ) (p : Momentum) :=
  ‖iteratedFDeriv ℝ n (fun y => ⟪a.val,y⟫^e*exp (-(v*‖y‖^2))) p q‖

theorem C_nn (n : ℕ) : 0 ≤ C n := by
  unfold C A
  positivity

theorem slot_bound (a : UnitPol) {e : ℕ} (he : e ≤ 1) {n : ℕ} (q : Fin n → Momentum)
    {v : ℝ} (hv : 0 < v) (hvt : v ≤ t) (p : Momentum) :
    slot a e q v p ≤
      (C n * ∏ i, ‖q i‖) * (√t)^n / (√v)^e * exp (-(v*‖p‖^2)/2) := by
  have h := orbital_sqrt a he (sqrt_pos.mpr hv) p n
  unfold G at h
  rw [sq_sqrt hv.le] at h
  have hC := C_nn n
  unfold slot
  refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
  refine (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ ∏ i, ‖q i‖)).trans ?_
  refine le_trans (b:=C n*(√t^n/√v^e)*exp (-(v*‖p‖^2)/2)*(∏ i, ‖q i‖)) ?_ (le_of_eq (by ring))
  gcongr

def factors (n : Fin (j+1) → ℕ) (q : Marks n) :=
  ∏ i, (C (n i) * ∏ l, ‖q i l‖)
def term (e : Fin j → ℕ) (n : Fin (j+1) → ℕ) (a : Pol j) (q : Marks n)
    (p : Fin (j+1) → Momentum) (t : ℝ) (u : Fin j → ℝ) (k : Momentum) :=
  ∏ i, slot (a i) (degree e i) (q i) (gaps t u i) (k+p i)

theorem factors_nn (n : Fin (j+1) → ℕ) (q : Marks n) : 0 ≤ factors n q :=
  Finset.prod_nonneg fun i _ => mul_nonneg (C_nn _) (by positivity)

theorem term_bound (e : Fin j → ℕ) (he : ∀ i, e i ≤ 1) (n : Fin (j+1) → ℕ)
    (a : Pol j) (q : Marks n) (p : Fin (j+1) → Momentum)
    {u : Fin j → ℝ} (hu : u ∈ simplex j t) (k : Momentum) :
    term e n a q p t u k ≤ factors n q * (√t)^(∑ i,n i) * weight e u *
      exp (-(∑ i,gaps t u i * ‖k+p i‖^2)/2) := by
  have hsum : ∑ i, gaps t u i = t := by rw [Fin.sum_univ_castSucc]; simp [gaps]
  have hp := (longest_gap hu).1
  have hd (i) : degree e i ≤ 1 := by
    induction i using Fin.lastCases with
    | last => simp [degree]
    | cast j => simpa [degree] using he j
  have hvt (i) : gaps t u i ≤ t :=
    (Finset.single_le_sum (f:=gaps t u) (fun l _ => (hp l).le) (Finset.mem_univ i)).trans_eq hsum
  unfold term
  refine (Finset.prod_le_prod (fun i _ => norm_nonneg _) (fun i _ =>
    slot_bound (a i) (hd i) (q i) (hp i) (hvt i) (k+p i))).trans_eq ?_
  rw [Finset.prod_mul_distrib,Finset.prod_div_distrib,Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum,←Real.exp_sum,←Finset.sum_div,Finset.sum_neg_distrib]
  have heq : (∏ i, √(gaps t u i)^(degree e i)) = ∏ i, √(u i)^(e i) := by
    rw [Fin.prod_univ_castSucc]
    simp [gaps,degree]
  rw [heq,div_eq_mul_inv]
  rfl


theorem momentum_bound (e : Fin j → ℕ) (he : ∀ i, e i ≤ 1) (n : Fin (j+1) → ℕ)
    (a : Pol j) (q : Marks n) (p : Fin (j+1) → Momentum)
    (ht : 0 < t) {u : Fin j → ℝ} (hu : u ∈ simplex j t) :
    (∫⁻ k, ENNReal.ofReal (term e n a q p t u k)) ≤
      ENNReal.ofReal (factors n q * (√t)^(∑ i,n i) * ((2*π)^2/t^2)) *
        ENNReal.ofReal (weight e u) := by
  have hn := factors_nn n q
  have hw := weight_nn e u
  have hsum : ∑ i, gaps t u i = t := by rw [Fin.sum_univ_castSucc]; simp [gaps]
  have h := LocalLaws.shifted_gaussian p (gaps t u) (fun i => ((longest_gap hu).1 i).le) ht hsum
  refine le_trans (lintegral_mono (fun k => ENNReal.ofReal_le_ofReal
    (term_bound e he n a q p hu k))) ?_
  simp_rw [ENNReal.ofReal_mul (by positivity : 0 ≤ factors n q * (√t)^(∑ i,n i) * weight e u)]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (mul_le_mul_of_nonneg_left h (zero_le _)).trans_eq ?_
  rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

/-- One placement of all orbital and direct marks. The spin factors,
mass exponential and shell multipliers are independent of these integrals. -/
theorem simplex_bound (e : Fin j → ℕ) (he : ∀ i, e i ≤ 1) (n : Fin (j+1) → ℕ)
    {c : ℕ} (hn : ∑ i,n i = (∑ i,e i) + 2*c) (a : Pol j) (q : Marks n)
    (p : Fin (j+1) → Momentum) (ht : 0 < t) :
    (∫⁻ u in simplex j t, ∫⁻ k, ENNReal.ofReal (term e n a q p t u k)) ≤
      ENNReal.ofReal ((2*π)^2 * area e * factors n q * t^(j+c)/t^2) := by
  refine le_trans (lintegral_mono_ae ((ae_restrict_mem (simplex_measurable j t)).mono
    fun _ hu => momentum_bound e he n a q p ht hu)) ?_
  have hf := factors_nn n q
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,weight_mass e he ht,
    ← ENNReal.ofReal_mul (by positivity),hn,pow_add,pow_mul,sq_sqrt ht.le,pow_add]
  apply le_of_eq
  congr 1
  field_simp


end UV.PairPlane
