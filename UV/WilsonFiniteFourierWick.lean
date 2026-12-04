import UV.WilsonFiniteSourceGraph
import UV.ContinueOSPositiveWick
import UV.ContinueWilsonWickTwoPoint

/-! Finite Fourier Wick contractions for arbitrary real stationary
Gaussian photon data. The Fourier matrix may mix component directions.
The covariance hypothesis identifies only the two-point function. -/

noncomputable section
namespace UV.WilsonCharge

open Classical Finset MeasureTheory Set UV.FurtherCurvatureShell UV.ExtendCurvaturePotential
open scoped ENNReal ComplexOrder

/-- Translation invariance pairs opposite modes, with their full covariance
entry. Each interval can have either sign. -/
def segmentCovariance {a : ℕ} (cut : Finset TorusMode) (D : TorusMode → Matrix (Fin 4) (Fin 4) ℂ)
    (axis : Fin a → Fin 4) (h : Fin a → ℝ) (z : Fin a → Torus) (i j : Fin a) : ℂ :=
  ∑ q : cut, (if q.val = 0 then 0 else D q (axis i) (axis j)) *
    segmentCharacter q.val (axis i) (h i) (z i) * segmentCharacter (-q.val) (axis j) (h j) (z j)

private theorem pairing_fourier {a : ℕ} (cut : Finset TorusMode) (D : TorusMode → Matrix (Fin 4) (Fin 4) ℂ)
    (axis : Fin a → Fin 4) (h : Fin a → ℝ) (z : Fin a → Torus) (K : Matrix (Fin a) (Fin a) ℝ)
    (spectrum : ∀ i j, (K i j : ℂ) = segmentCovariance cut D axis h z i j) (P : List (Fin a × Fin a)) :
    (CurvatureWick.matchingWeight K P : ℂ) =
      ∑ modes : Fin P.length → cut, ∏ e, (if (modes e).val = 0 then 0 else
        D (modes e) (axis (P.get e).1) (axis (P.get e).2)) *
        segmentCharacter (modes e).val (axis (P.get e).1) (h (P.get e).1) (z (P.get e).1) *
        segmentCharacter (-(modes e).val) (axis (P.get e).2) (h (P.get e).2) (z (P.get e).2) := by
  have prod : CurvatureWick.matchingWeight K P = ∏ e : Fin P.length, K (P.get e).1 (P.get e).2 := by
    unfold CurvatureWick.matchingWeight
    conv_lhs => rw [← List.ofFn_get P, List.map_ofFn, List.prod_ofFn]
    rfl
  rw [prod, Complex.ofReal_prod]
  simp_rw [spectrum, segmentCovariance]
  rw [prod_univ_sum, Fintype.piFinset_univ]

/-- The complete Gaussian expectation, with one free Fourier index per
internal pair. Every labelled electric mark occurs exactly once by
`wilson_wick_uses_each_mark`. Finite external Fourier factors are deterministic. -/
theorem finite_fourier_wick {a : ℕ} (cut : Finset TorusMode)
    (D : TorusMode → Matrix (Fin 4) (Fin 4) ℂ) (axis : Fin a → Fin 4)
    (h : Fin a → ℝ) (z : Fin a → Torus) (K : Matrix (Fin a) (Fin a) ℝ) (hk : K.PosSemidef)
    (spectrum : ∀ i j, (K i j : ℂ) = segmentCovariance cut D axis h z i j) :
    ((∫ v : Fin a → ℝ, ∏ i, v i ∂MarkedPhoton.photonProjectionLaw K hk : ℝ) : ℂ) =
      ∑ j : Fin (wilsonWickPartnerLists a).length,
        let P := (wilsonWickPartnerLists a).get j
        ∑ modes : Fin P.length → cut, ∏ e, (if (modes e).val = 0 then 0 else
          D (modes e) (axis (P.get e).1) (axis (P.get e).2)) *
          segmentCharacter (modes e).val (axis (P.get e).1) (h (P.get e).1) (z (P.get e).1) *
          segmentCharacter (-(modes e).val) (axis (P.get e).2) (h (P.get e).2) (z (P.get e).2) := by
  let list := List.ofFn (id : Fin a → Fin a)
  have mon : osMonomial (fun (i : Fin a) (v : Fin a → ℝ) => v i) list = fun v => ∏ i, v i := by
    funext v
    simp [osMonomial, list, List.prod_ofFn]
  have moment := (osMatrixGaussian_wick K hk).moment a list (by simp [list]; omega)
  rw [mon] at moment
  dsimp only [list] at moment
  rw [wilson_labelled_wick_expansion] at moment
  rw [moment]
  have reindex (l : List (List (Fin a × Fin a))) : (l.map (CurvatureWick.matchingWeight K)).sum =
      ∑ j : Fin l.length, CurvatureWick.matchingWeight K (l.get j) := by
    conv_lhs => rw [← List.ofFn_get l, List.map_ofFn, List.sum_ofFn]
    rfl
  simp only [id_eq]
  rw [reindex, Complex.ofReal_sum]
  exact sum_congr rfl fun j _ => pairing_fourier cut D axis h z K spectrum _

/-- Every pairing in the preceding source coefficient gives an incidence
diagram of the type used by the joint budget. Marks at the same vertex
are retained with their distinct labels. -/
def graphOfPairing {d a x o : ℕ} {c : Fin o → ℕ} (closed : Equiv.Perm (Fin d))
    (hop : SourceVisit d c → Fin 4 × Bool) (owner : Fin a → SourceVisit d c)
    (P : List (Fin a × Fin a)) (externalHop : Fin x → SourceVisit d c) (modes : Fin x → TorusMode)
    (first last : Fin o → TorusMode) : SourceGraph d P.length x o c where
  closed := closed
  hop := hop
  incoming e := owner (P.get e).1
  outgoing e := owner (P.get e).2
  externalHop := externalHop
  externalMode := modes
  firstMode := first
  lastMode := last

set_option maxHeartbeats 900000 in
/-- Integrating the stationary cutoff covariance along both physical
oriented lines produces exactly the two-point function used by Wick's
theorem, including negative or zero interval lengths. -/
theorem covariance_of_fourier_lines {a : ℕ} (cut : Finset TorusMode) (D : TorusMode → Matrix (Fin 4) (Fin 4) ℂ)
    (axis : Fin a → Fin 4) (h : Fin a → ℝ) (z : Fin a → Torus) (i j : Fin a) :
    (∫ y in (0 : ℝ)..h i, ∫ v in (0 : ℝ)..h j, ∑ q : cut,
      (if q.val = 0 then 0 else D q (axis i) (axis j)) *
      torusCharacter q.val (z i + wilsonAxisDisplacement (axis i) y) *
      torusCharacter (-q.val) (z j + wilsonAxisDisplacement (axis j) v)) = segmentCovariance cut D axis h z i j := by
  let f (q : TorusMode) (k : Fin a) (t : ℝ) := torusCharacter q (z k + wilsonAxisDisplacement (axis k) t)
  let d (q : cut) := if q.val = 0 then 0 else D q (axis i) (axis j)
  have cont (q : TorusMode) (k : Fin a) : Continuous (f q k) := by
    simp only [f, wilson_torus_character_shift]
    fun_prop
  have innerInt (y : ℝ) : (∫ v in (0 : ℝ)..h j, ∑ q : cut, d q * f q i y * f (-q.val) j v) =
      ∑ q : cut, d q * f q i y * segmentCharacter (-q.val) (axis j) (h j) (z j) := by
    have hi (q : cut) : IntervalIntegrable (fun v => d q * f q.val i y * f (-q.val) j v) volume 0 (h j) :=
      (continuous_const.mul (cont (-q.val) j)).intervalIntegrable _ _
    rw [intervalIntegral.integral_finset_sum (s := (univ : Finset cut)) (fun q _ => hi q)]
    apply sum_congr rfl
    intro q _
    rw [intervalIntegral.integral_const_mul]
    exact congrArg _ (segment_character_integral (-q.val) (axis j) (h j) (z j)).symm
  change (∫ y in (0 : ℝ)..h i, ∫ v in (0 : ℝ)..h j, ∑ q : cut, d q * f q i y * f (-q.val) j v) = _
  simp_rw [innerInt]
  have hj (q : cut) : IntervalIntegrable (fun y => d q * f q.val i y * segmentCharacter (-q.val) (axis j) (h j) (z j)) volume 0 (h i) :=
    ((continuous_const.mul (cont q.val i)).mul continuous_const).intervalIntegrable _ _
  rw [intervalIntegral.integral_finset_sum (s := (univ : Finset cut)) (fun q _ => hj q)]
  apply sum_congr rfl
  intro q _
  rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul]
  rw [segment_character_integral q.val (axis i) (h i) (z i)]

end UV.WilsonCharge
