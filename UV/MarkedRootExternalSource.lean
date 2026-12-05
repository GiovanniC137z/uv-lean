import UV.MarkedFourierExhaustion
import Mathlib.Algebra.MvPolynomial.Eval

/-! Fixed external Fourier probes and internal photon integrations in
the same polynomial of the marked root Hessian. External variables are
kept independent, including repeated insertions at equal momenta. -/
noncomputable section
namespace UV.MarkedRoot.OrderedAction
open MeasureTheory UV.SectorPlane
open scoped BigOperators Classical

variable {b : NormalReciprocalBasis} {H I : Type*} [Fintype H] [Fintype I]

private theorem split_monomial {A B : Type*} (w : List (A ⊕ B)) (z : A → ℂ) (f : B → ℂ) :
    (w.map (Sum.elim z f)).prod =
      ((w.filterMap Sum.getLeft?).map z).prod * ((w.filterMap Sum.getRight?).map f).prod := by
  induction w with
  | nil => simp
  | cons a l ih =>
    cases a <;> simp [ih,Sum.getLeft?,Sum.getRight?,mul_left_comm,mul_assoc]

/-- The actual external-mode polynomial, before evaluating any of its
marked components. Its coefficient data retain the vector and ghost
statistics, root signs and ordered contact factors from closedPhotonWords. -/
def externalProbePolynomial (A : Probes b (H ⊕ I))
    (r : ℝ) (loops : List (Loop b)) : MvPolynomial H ℂ :=
  let B := (loops.map (closedPhotonWords A r)).prod
  let K := fun (i j : I) => if A.mode (.inr i) = -A.mode (.inr j) then
    wilsonTransverseEntry (A.axis (.inr i)) (A.axis (.inr j)) (A.mode (.inr i)) /
      ‖(A.mode (.inr i):OSFourSpace)‖^2 else 0
  B.sum fun w c => MvPolynomial.C ((c : ℂ) * (pairingSum K (w.toList.filterMap Sum.getRight?) : ℝ)) *
    ((w.toList.filterMap Sum.getLeft?).map (MvPolynomial.X (R:=ℂ))).prod

/-- Evaluation on arbitrary fixed probe amplitudes recovers the Gaussian
integral of the full product of sourced Hessian jets. -/
theorem ModeCut.external_source_wick (S : ModeCut b) (A : Probes b (H ⊕ I))
    (slot : I → S.modes) (hs : ∀ i, (slot i).val=A.mode (.inr i)) (r : ℝ)
    (loops : List (Loop b)) (z : H → ℂ) :
    let G := fun x => (loops.map fun L => fourierCoefficient A r L
      (Sum.elim z (fun i => S.field (slot i) (A.axis (.inr i)) x))).prod
    Integrable G (fourierLaw S.modes) ∧ (∫ x, G x ∂fourierLaw S.modes) =
      MvPolynomial.eval z (externalProbePolynomial A r loops) := by
  classical
  intro G
  let B := (loops.map (closedPhotonWords A r)).prod
  let F := fun (i : I) x => S.field (slot i) (A.axis (.inr i)) x
  let K := fun (i j : I) => if A.mode (.inr i) = -A.mode (.inr j) then
    wilsonTransverseEntry (A.axis (.inr i)) (A.axis (.inr j)) (A.mode (.inr i)) /
      ‖(A.mode (.inr i):OSFourSpace)‖^2 else 0
  let ext := fun (w : FreeMonoid (H ⊕ I)) => ((w.toList.filterMap Sum.getLeft?).map z).prod
  let mon := fun (w : FreeMonoid (H ⊕ I)) x => ((w.toList.filterMap Sum.getRight?).map (fun i => F i x)).prod
  have h (w : FreeMonoid (H ⊕ I)) : Integrable (mon w) (fourierLaw S.modes) ∧
      (∫ x, mon w x ∂fourierLaw S.modes) = ((pairingSum K (w.toList.filterMap Sum.getRight?) : ℝ):ℂ) := by
    have hW := fourier_word_wick (fun i => S.block (slot i)) (fun i => S.positive (slot i))
      (fun k : S.modes => (k.val:OSFourSpace)) (fun i => A.axis (.inr i)) (w.toList.filterMap Sum.getRight?)
    have hk : pairCov (fun i => S.block (slot i)) (fun i => S.positive (slot i))
        (fun k : S.modes => (k.val:OSFourSpace)) (fun i => A.axis (.inr i)) = K := by
      funext i j
      simpa only [hs,K] using S.signed_covariance slot (fun i => A.axis (.inr i)) i j
    simpa only [hk] using hW
  have hg (x) : G x = ∑ w ∈ B.support, ((B w:ℂ)*ext w)*mon w x := by
    have he : G x = complexPhotonEvaluation (Sum.elim z (fun i => F i x)) B := by
      simp only [G,B,F,fourierCoefficient,map_list_prod,List.map_map,Function.comp_def]
    rw [he,complexPhotonEvaluation,MonoidAlgebra.lift_apply']
    simp only [Finsupp.sum,FreeMonoid.lift_apply,split_monomial,ext,mon,mul_assoc]
    rfl
  have hi w : Integrable (fun x => ((B w:ℂ)*ext w)*mon w x) (fourierLaw S.modes) :=
    (h w).1.const_mul _
  simp_rw [funext hg]
  refine ⟨integrable_finset_sum _ (fun i _ => hi i),?_⟩
  rw [integral_finset_sum _ (fun i _ => hi i)]
  simp only [externalProbePolynomial,Finsupp.sum,map_sum,map_mul,MvPolynomial.eval_C,
    map_list_prod,List.map_map,Function.comp_def,MvPolynomial.eval_X]
  apply Finset.sum_congr rfl
  intro w _
  rw [integral_const_mul,(h w).2]
  dsimp only [ext,B,K]
  ring

/-- Multiplicity of each fixed external Fourier probe in an ordered
interaction word. Distinct labels may denote the same physical mode. -/
def externalDegree (w : FreeMonoid (H ⊕ I)) : H →₀ ℕ :=
  ((w.toList.filterMap Sum.getLeft?).map (fun h => Finsupp.single h (1:ℕ))).sum

/-- At any specified multidegree the complete normalized Taylor
coefficient uses exactly those external occurrences. The Wick sum runs
on the remaining internal occurrences only. -/
theorem external_source_coefficient (A : Probes b (H ⊕ I)) (r : ℝ) (loops : List (Loop b))
    (d : H →₀ ℕ) :
    let B := (loops.map (closedPhotonWords A r)).prod
    let K := fun (i j : I) => if A.mode (.inr i) = -A.mode (.inr j) then
      wilsonTransverseEntry (A.axis (.inr i)) (A.axis (.inr j)) (A.mode (.inr i)) /
        ‖(A.mode (.inr i):OSFourSpace)‖^2 else 0
    MvPolynomial.coeff d (externalProbePolynomial A r loops) =
      B.sum fun w c => if externalDegree w = d then
        (c : ℂ) * (pairingSum K (w.toList.filterMap Sum.getRight?) : ℝ) else 0 := by
  classical
  intro B K
  have he (l : List H) :
      (l.map (MvPolynomial.X (R:=ℂ))).prod =
        MvPolynomial.monomial ((l.map fun h => Finsupp.single h (1:ℕ)).sum) 1 := by
    induction l with
    | nil => simp
    | cons x l ih =>
      simp only [List.map_cons,List.prod_cons,List.sum_cons,ih,
        MvPolynomial.monomial_single_add,pow_one]
  simp only [externalProbePolynomial,Finsupp.sum,MvPolynomial.coeff_sum,
    MvPolynomial.coeff_C_mul,he,MvPolynomial.coeff_monomial,externalDegree]
  apply Finset.sum_congr rfl
  intro w _
  split_ifs <;> simp_all [B,K]



end UV.MarkedRoot.OrderedAction
