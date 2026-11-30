import UV.ThermalPairCARPairOrders
import UV.ThermalPairSharpCurrentWick
import UV.ThermalPairCARTraceSmear

/-! The two-current trace of the free Gibbs state for an actual transverse
standing wave. Both currents are the projected Hermitian operators including
all their spatial, spin and orientation summands. -/
noncomputable section
namespace UV.ThermalPair.Smeared.Interaction.Cube
open Real MeasureTheory UV.SectorPlane CARTrace
open scoped ComplexConjugate

private def particle (a : SharpCurrentLabel) : PairFermionMode := (a.1.1.1.castAdd 2,a.2.1)
private def antiparticle (a : SharpCurrentLabel) : PairFermionMode := (Fin.natAdd 2 a.1.1.2,a.2.2)
private def opposite (a : SharpCurrentLabel) : SharpCurrentLabel := ((a.1.1,!a.1.2),a.2)

private theorem species_disjoint (a b : SharpCurrentLabel) : particle a ≠ antiparticle b := by
  intro e
  have eq := congrArg (fun i : PairFermionMode => (i.1 : ℕ)) e
  change (a.1.1.1 : ℕ) = 2 + (b.1.1.2 : ℕ) at eq
  omega

private theorem matched_rows (a b : SharpCurrentLabel) :
    (a.1.2 ≠ b.1.2 ∧ particle a = particle b ∧ antiparticle a = antiparticle b) ↔ b = opposite a := by
  obtain ⟨⟨⟨s,t⟩,i⟩,p,q⟩ := a
  obtain ⟨⟨⟨u,v⟩,j⟩,h,k⟩ := b
  have left : (Fin.castAdd 2 s = Fin.castAdd 2 u) ↔ s = u := Fin.castAdd_inj
  have right : (Fin.natAdd 2 t = Fin.natAdd 2 v) ↔ t = v := Fin.natAdd_inj 2
  cases i <;> cases j <;>
    simp only [particle,antiparticle,opposite,Prod.ext_iff,left,right,Bool.not_true,Bool.not_false,
      Bool.true_eq_false,Bool.false_eq_true,ne_eq,not_false_eq_true,not_true_eq_false,
      false_and,true_and,and_false] <;> grind

private theorem sharp_as_row {d : ℝ} (hd : 0 < d) (L κ r : ℝ) (j : MaxwellMode) (a : SharpCurrentLabel) :
    sharpCurrentOp hd L κ r j a =
      sharpCurrentScalar hd L κ r j a • pairRow a.1.2 (particle a) (antiparticle a) := by
  rcases a with ⟨⟨s,b⟩,p⟩
  cases b <;> rfl

private theorem split_smul {β τ d m : ℝ} (hτ : 0 ≤ τ) (ht : τ ≤ β)
    (a b : ℂ) (A B : Op) :
    splitTrace hτ ht d m (a • A) (b • B) = (a*b)*splitTrace hτ ht d m A B := by
  unfold splitTrace
  simp only [Algebra.mul_smul_comm,Algebra.smul_mul_assoc,ContinuousLinearMap.smul_apply,
    lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,tsum_mul_left]
  ring

/-- The diagonal weight includes the actual unit polarization, both
charged heat endpoints and the signed transfers of the real standing wave. -/
def standingPairWeight {d : ℝ} (hd : 0 < d) (L κ r : ℝ) (j : MaxwellMode) (a : SharpCurrentLabel) : ℝ :=
  ‖standingPairVertex hd L κ r j a.1.1.1 a.1.1.2 a.2‖ ^ 2

private theorem sharp_contraction {β τ d m : ℝ} (hβ : 0 < β) (hd : 0 < d) (hm : 0 < m)
    (hτ : 0 ≤ τ) (ht : τ ≤ β) (L κ r : ℝ) (j : MaxwellMode) (a b : SharpCurrentLabel) :
    splitTrace hτ ht d m (sharpCurrentOp hd L κ r j a) (sharpCurrentOp hd L κ r j b) =
      if b = opposite a then (standingPairWeight hd L κ r j a : ℂ) *
        (pairKernel β d m (particle a) (antiparticle a) (if a.1.2 then β-τ else τ) : ℂ) else 0 := by
  rw [sharp_as_row,sharp_as_row,split_smul,
    pair_rows hβ hd hm hτ ht _ _ _ _ _ _ (species_disjoint a b) (species_disjoint b a).symm]
  simp only [matched_rows]
  by_cases h : b = opposite a
  · rw [if_pos h,if_pos h]
    subst b
    have scal : sharpCurrentScalar hd L κ r j a * sharpCurrentScalar hd L κ r j (opposite a) =
        (standingPairWeight hd L κ r j a : ℂ) := by
      rcases a with ⟨⟨s,b⟩,p⟩
      cases b <;> simp only [sharpCurrentScalar,standingPairWeight,opposite,Bool.not_false,
        Bool.not_true,if_true,Bool.false_eq_true,if_false,Complex.sq_norm,Complex.normSq_eq_conj_mul_self,
        mul_comm]
    rw [scal]
  · rw [if_neg h,if_neg h,mul_zero]

/-- Operator-norm sums pass through the split physical Gibbs trace, with
the physical partition at the full inverse temperature in its denominator. -/
private theorem split_series {I : Type*} {β τ d m : ℝ} (hd : 0 < d) (hm : 0 < m)
    (hτ : 0 ≤ τ) (ht : τ < β) {A : I → Op} (hA : Summable (fun i => ‖A i‖)) :
    let f := fun p : I × I => splitTrace hτ ht.le d m (A p.1) (A p.2)
    Summable (fun p => ‖f p‖) ∧ (∑' p, f p) =
      splitTrace hτ ht.le d m (∑' i,A i) (∑' i,A i) := by
  intro f
  let H := freeHeat hτ d m
  let S := β - τ
  have hS : 0 < S := sub_pos.mpr ht
  let G := gibbsFunctional hS hd hm
  let Z : ℂ := (partition S d m : ℂ) / (partition β d m : ℂ)
  let T : Op →L[ℂ] ℂ := Z • G
  have unwrap (X Y : Op) : T (X*H*Y) = splitTrace hτ ht.le d m X Y := by
    change Z * gibbs S d m (X*H*Y) = _
    rw [normalized_heat_trace hS hd hm]
    simp only [splitTrace,H,mul_assoc]
  let B (i : I) := A i * H
  have smB : Summable (fun i => ‖B i‖) :=
    (hA.mul_right ‖H‖).of_nonneg_of_le (fun _ => norm_nonneg _) (fun i => norm_mul_le ..)
  have eqB : (∑' i,B i) = (∑' i,A i)*H :=
    (((ContinuousLinearMap.mul ℂ Op).flip H).map_tsum hA.of_norm).symm
  let X (p : I×I) := B p.1 * A p.2
  have smX : Summable (fun p => ‖X p‖) :=
    (smB.mul_of_nonneg hA (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)).of_nonneg_of_le
      (fun _ => norm_nonneg _) (fun p => norm_mul_le ..)
  have eqX : (∑' p,X p) = (∑' i,A i)*H*(∑' i,A i) := by
    rw [←eqB]
    exact (tsum_mul_tsum_of_summable_norm smB hA).symm
  have eq (p : I×I) : f p = T (X p) := (unwrap _ _).symm
  have sm := (smX.mul_left ‖T‖).of_nonneg_of_le (fun p => norm_nonneg (T (X p)))
    (fun p => T.le_opNorm (X p))
  simp only [eq]
  exact ⟨sm,by rw [←T.map_tsum smX.of_norm,eqX,unwrap]⟩

def standingPairTimeTerm {d : ℝ} (hd : 0 < d) (β m L κ r : ℝ) (j : MaxwellMode)
    (a : SharpCurrentLabel) (τ : ℝ) : ℝ :=
  standingPairWeight hd L κ r j a *
    pairKernel β d m (particle a) (antiparticle a) (if a.1.2 then β-τ else τ)

/-- The normalized two-point function of the full projected standing current
equals the absolutely summable diagonal pair response at every interior gap
and at zero. Only the opposite orientation of the second vertex survives. -/
theorem standing_current_two_point {β τ m L κ r : ℝ} (hβ : 0 < β) (hL : 0 < L) (hm : 0 < m)
    (hu : 0 < κ*r) (hτ : 0 ≤ τ) (ht : τ < β) (j : MaxwellMode) :
    let d := 2*π/L
    let hd : 0 < d := div_pos (by positivity) hL
    let J := projection d (L^3) κ r (position L) direction (standingMode hd L j)
    let F := standingPairTimeTerm hd β m L κ r j
    Summable (fun a => ‖(F a τ : ℂ)‖) ∧
      splitTrace hτ ht.le d m J J = ∑' a, (F a τ : ℂ) := by
  intro d hd J F
  let A := sharpCurrentOp hd L κ r j
  have current := standing_current_sharp_sum hL hu j
  have smA : Summable (fun a => ‖A a‖) := current.1
  have Jsum : (∑' a,A a) = J := current.2
  let f (p : SharpCurrentLabel × SharpCurrentLabel) := splitTrace hτ ht.le d m (A p.1) (A p.2)
  have series := split_series hd hm hτ ht smA
  have rows (a b : SharpCurrentLabel) : f (a,b) = if b = opposite a then (F a τ : ℂ) else 0 := by
    rw [show f (a,b) = _ from sharp_contraction hβ hd hm hτ ht.le L κ r j a b]
    simp only [F,standingPairTimeTerm,Complex.ofReal_mul]
  have pair (a : SharpCurrentLabel) : (∑' b, f (a,b)) = (F a τ : ℂ) := by
    rw [tsum_eq_single (opposite a) (fun b h => by rw [rows,if_neg h]),rows,if_pos rfl]
  have inj : Function.Injective (fun a : SharpCurrentLabel => (a,opposite a)) :=
    fun _ _ h => congrArg Prod.fst h
  refine ⟨by simpa only [←show ∀ a, f (a,opposite a) = (F a τ : ℂ) from
    fun a => by simp only [rows,if_true]] using series.1.comp_injective inj,?_⟩
  rw [←Jsum,←series.2,series.1.of_norm.tsum_prod]
  exact tsum_congr pair

end UV.ThermalPair.Smeared.Interaction.Cube
