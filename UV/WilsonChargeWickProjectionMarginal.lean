import UV.WilsonChargeWickProjectionHops
import UV.WilsonWienerPairedLoops

/-! The marginal principal one-visit loops use the common length Fourier
coefficient before taking its norm. The coefficient below contains the
actual signed Wick amplitude on the prepared cell. -/
noncomputable section
namespace UV.WilsonCharge
open Classical MeasureTheory Finset Real Set UnitAddTorus UV.WilsonWiener UV.FurtherCurvatureShell
open scoped ENNReal ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

def cellWickAmplitude (H : ℝ) (h : Chart) (j j' : Fin 4) (s t ε : Bool) (p : Frequency) : ℂ :=
  wickSignedAmplitude ε (if p=0 then 0 else
    conj (wilsonSegmentMark (p j) ((wilsonHopSign s:ℝ)*h j))*wilsonVisitedMatrix H p j j'*
      wilsonSegmentMark (p j') ((wilsonHopSign t:ℝ)*h j'))

theorem cell_wick_is_signed_pair (g : WilsonGeometry) (j j' : Fin 4) (s t ε : Bool) (p : Frequency) :
    cellWickAmplitude g.1 (fun i => (g.2 i:ℝ)) j j' s t ε p=
      wickSignedAmplitude ε (pairAmplitude g j j' s t p) := by
  apply congrArg (wickSignedAmplitude ε)
  cases s <;> cases t <;> simp [pairAmplitude,wilsonHopSign] <;> rfl

private theorem segment_conj (k : ℤ) (a : ℝ) : wilsonSegmentMark (-k) a=conj (wilsonSegmentMark k a) := by
  by_cases hk : k=0
  · simp [hk,wilson_segment_zero]
  rw [wilson_segment_formula hk,wilson_segment_formula (neg_ne_zero.mpr hk)]
  simp [←Complex.exp_conj]

private def firstPort {α : Type*} (ε : Bool) (a b : α) := if ε then b else a
private def secondPort {α : Type*} (ε : Bool) (a b : α) := if ε then a else b
private def matrixFactor (H : ℝ) (p : Frequency) (j j' : Fin 4) :=
  if p=0 then (0:ℂ) else wilsonVisitedMatrix H p j j'/2

private theorem factored_cell {L : ℝ→ℝ} (hl : ∀ h∈Icc (1:ℝ) 2,L (cos h)=h) {H : ℝ} (pos : 0<H)
    (h : Chart) (box : ∀ j,h j∈Icc (1:ℝ) 2) (j j' : Fin 4) (s t ε : Bool) (p : Frequency) :
    cellWickAmplitude H h j j' s t ε p=matrixFactor H p (firstPort ε j j') (secondPort ε j j')*
    (axisMark L (firstPort ε j j') (firstPort ε s t) (p (firstPort ε j j')) (lengthPoint h)*
      axisMark L (secondPort ε j j') (secondPort ε s t) (-(p (secondPort ε j j'))) (lengthPoint h)) := by
  by_cases z : p=0
  · simp [z,cellWickAmplitude,matrixFactor,wickSignedAmplitude]
  have herm := (wilson_visited_matrix_positive pos.le p).isHermitian.apply j j'
  have sym : wilsonVisitedMatrix H p j' j=wilsonVisitedMatrix H p j j' := by
    change conj (wilsonVisitedMatrix H p j' j)=_ at herm
    exact (Complex.conj_ofReal _).symm.trans herm
  cases ε <;> simp only [firstPort,secondPort,Bool.false_eq_true,if_false,if_true,cellWickAmplitude,matrixFactor,if_neg z,
    physical_mark hl _ _ _ h (box _),segment_conj,wickSignedAmplitude,map_mul,
    RingHomCompTriple.comp_apply,RingHom.id_apply,sym] <;>
    simp only [wilsonVisitedMatrix,Complex.conj_ofReal] <;> ring

/-- A common length-dependent spin word can remain inside the very same
one-visit Fourier integral. Its charged circulation is summed after
taking the norm; the uniform input is its Wiener coefficient budget. -/
theorem mixed_wick_length_budget {K : Type} {m w d : ℝ} (hm : 0<m) (hw : 0≤w) (hd : 0<d)
    (ρ : Fin 4→ℝ→ℝ) (sm : ∀ j,ContDiff ℝ (⊤:ℕ∞) (ρ j)) (hs : ∀ j,Function.support (ρ j)⊆Icc (1:ℝ) 2)
    (r : Fin 4→ℕ) {b : ℕ} (i j : Fin b→Fin 4) (s t ε : Fin b→Bool)
    (spin : (Fin b→Frequency)→K→Symbol) (B : (Fin b→Frequency)→K→ℝ)
    (rep : ∀ p k,Represents (B p k) (spin p k)) {D : ℝ≥0∞} (hD : D<⊤) (total : ∀ p,(∑' k,ENNReal.ofReal (B p k))≤D)
    (σ : (v : Fin 4)→Fin (r v)→Bool) (q : (Fin b→Frequency)→K→Frequency)
    (keep : (Fin b→Frequency)→K→((v : Fin 4)→Fin (r v)→Frequency)→Bool) :
    let F := fun H (p : Fin b→Frequency) k x => realSpin (preparedVacuum m w ρ x)*
      (spin p k x*((∏ a,cellWickAmplitude H (cellLength x) (i a) (j a) (s a) (t a) (ε a) (p a)) • (1:DiracMatrix)))
    (∫⁻ H in Ioi (0:ℝ),∑' p,∑' k,∑' l : (v : Fin 4)→Fin (r v)→Frequency,
      if keep p k l then ENNReal.ofReal ‖mFourierCoeff (F H p k) (fun v => signedFrequency v (σ v) (l v) (q p k v))‖*
        ∏ v,∏ a,ENNReal.ofReal ((wilsonPrincipal m w (l v a))⁻¹) else 0 ∂wilsonNormalReturnMeasure d)<⊤ := by
  classical
  intro F
  obtain ⟨L,C,_,hl,hC,mark⟩ := segment_budget
  obtain ⟨A,hA,loops⟩ := prepared_leading_loops hm hw r ρ sm hs
  let I := fun a => firstPort (ε a) (i a) (j a)
  let J := fun a => secondPort (ε a) (i a) (j a)
  let U := fun a => firstPort (ε a) (s a) (t a)
  let V := fun a => secondPort (ε a) (s a) (t a)
  let coef := fun H (p : Fin b→Frequency) => ∏ a,matrixFactor H (p a) (I a) (J a)
  let G := fun p k x => realSpin (preparedVacuum m w ρ x)*(spin p k x*pairedPorts L I J U V p x)
  have factor {H : ℝ} (pos : 0<H) (p k x) : F H p k x=coef H p • G p k x := by
    by_cases box : ∀ v,cellLength x v∈Icc (1:ℝ) 2
    · have e a := factored_cell hl pos (cellLength x) box (i a) (j a) (s a) (t a) (ε a) (p a)
      simp_rw [(cell_read x).2] at e
      dsimp [F,G,pairedPorts,coef]
      simp_rw [e,prod_mul_distrib,Matrix.mul_smul,Matrix.mul_one,smul_smul]
      rfl
    · push_neg at box
      obtain ⟨v,hv⟩ := box
      have z : ρ v (cellLength x v)=0 := Function.notMem_support.mp (fun hh => hv (hs v hh))
      have n : preparedVacuum m w ρ x=0 := by unfold preparedVacuum; rw [prod_eq_zero (mem_univ v) z,zero_mul]
      simp [F,G,n,realSpin]
  have mass H p : ENNReal.ofReal ‖coef H p‖≤∏ a,photonEntry (wilsonVisitedMatrix H) (I a) (J a) (p a) := by
    rw [show ‖coef H p‖=∏ a,‖matrixFactor H (p a) (I a) (J a)‖ by exact norm_prod ..,
      ENNReal.ofReal_prod_of_nonneg (fun _ _ => norm_nonneg _)]
    apply prod_le_prod'; intro a _
    by_cases z : p a=0
    · simp [matrixFactor,photonEntry,z]
    simp only [matrixFactor,photonEntry,if_neg z]
    apply ENNReal.ofReal_le_ofReal
    rw [norm_div,Complex.norm_ofNat]
    exact div_le_self (norm_nonneg _) (by norm_num)
  let W := fun (p : Fin b→Frequency) => ∏ a,markScale (p a (I a))*markScale (p a (J a))
  let Z := (C*C)^b
  have hz : 0≤Z := pow_nonneg (mul_self_nonneg _) _
  have marks p : Represents (Z*W p) (pairedPorts L I J U V p) := by
    let a := fun v x => axisMark L (I v) (U v) (p v (I v)) x * axisMark L (J v) (V v) (-(p v (J v))) x
    have h v : Represents ((C*C)*(markScale (p v (I v))*markScale (p v (J v)))) (fun x => a v x • (1:DiracMatrix)) := by
      convert (mark (I v) (U v) (p v (I v))).product (mark (J v) (V v) (-(p v (J v)))) using 1
      · rw [markScale_neg]; ring
      · funext x; simp only [a,smul_mul_smul,one_mul]
    simpa only [Z,W,mul_pow,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin] using scalar_word a _ h
  let Ftot := (A*ENNReal.ofReal Z)*D
  apply wilson_derived_graph_depth hd b _ (C:=Ftot) (ENNReal.mul_lt_top (ENNReal.mul_lt_top hA ENNReal.ofReal_lt_top) hD)
  intro H pos
  let E := fun (p : Fin b→Frequency) => ∏ a,photonEntry (wilsonVisitedMatrix H) (I a) (J a) (p a)
  let row := fun p k (l : (v : Fin 4)→Fin (r v)→Frequency) =>
    if keep p k l then ENNReal.ofReal ‖mFourierCoeff (F H p k) (fun v => signedFrequency v (σ v) (l v) (q p k v))‖*
      ∏ v,∏ a,ENNReal.ofReal ((wilsonPrincipal m w (l v a))⁻¹) else 0
  have per p k : (∑' l,row p k l)≤(A*ENNReal.ofReal Z)*(E p*ENNReal.ofReal (W p))*ENNReal.ofReal (B p k) := by
    have bound := loops _ _ ((rep p k).product (marks p)) σ (q p k)
    have eq (z : Frequency) : mFourierCoeff (F H p k) z=coef H p • mFourierCoeff (G p k) z := by
      unfold mFourierCoeff
      simp_rw [factor pos p k,smul_comm (mFourier _ _) (coef H p) (G p k _)]
      exact integral_smul _ _
    have mix : (∑' l,row p k l)≤E p*(∑' l : (v : Fin 4)→Fin (r v)→Frequency,
        ENNReal.ofReal ‖mFourierCoeff (G p k) (fun v => signedFrequency v (σ v) (l v) (q p k v))‖*
          ∏ v,∏ a,ENNReal.ofReal ((wilsonPrincipal m w (l v a))⁻¹)) := by
      rw [←ENNReal.tsum_mul_left]; apply ENNReal.tsum_le_tsum; intro l
      dsimp only [row]
      split
      · rw [eq,norm_smul,ENNReal.ofReal_mul (norm_nonneg _),mul_assoc]
        exact mul_le_mul_right' (mass H p) _
      · exact zero_le _
    apply mix.trans ((mul_le_mul_left' bound (E p)).trans_eq ?_)
    have nb := (norm_nonneg _).trans ((rep p k).bound 0)
    rw [ENNReal.ofReal_mul nb,ENNReal.ofReal_mul hz]
    ac_rfl
  calc
    _ ≤ ∑' p : Fin b→Frequency,Ftot*(E p*ENNReal.ofReal (W p)) := by
      apply ENNReal.tsum_le_tsum; intro p
      apply (ENNReal.tsum_le_tsum (per p)).trans
      rw [ENNReal.tsum_mul_left]
      exact (mul_le_mul_left' (total p) _).trans_eq (by dsimp [Ftot]; ac_rfl)
    _ ≤ _ := by
      rw [ENNReal.tsum_mul_left]
      exact mul_le_mul_left' (photon_edge_sum (fun p _ => wilson_visited_matrix_positive pos.le p) I J) _

/-- All principal one-visit charged loops and their actual Wick-pair
coefficients share one compactly supported length preparation and vacuum
weight. The norm follows the length integration; each charged momentum
and each nonzero-harmonic photon is summed absolutely thereafter. -/
theorem principal_wick_loops_absolute {m w d : ℝ} (hm : 0<m) (hw : 0≤w) (hd : 0<d)
    (ρ : Fin 4→ℝ→ℝ) (sm : ∀ j,ContDiff ℝ (⊤:ℕ∞) (ρ j)) (hs : ∀ j,Function.support (ρ j)⊆Icc (1:ℝ) 2)
    (r : Fin 4→ℕ) {b : ℕ} (i j : Fin b→Fin 4) (s t ε : Fin b→Bool)
    (σ : (v : Fin 4)→Fin (r v)→Bool) (q : (Fin b→Frequency)→Frequency)
    (keep : (Fin b→Frequency)→((v : Fin 4)→Fin (r v)→Frequency)→Bool) :
    let F := fun H (p : Fin b→Frequency) x => realSpin (preparedVacuum m w ρ x)*
      ((∏ a,cellWickAmplitude H (cellLength x) (i a) (j a) (s a) (t a) (ε a) (p a)) • (1:DiracMatrix))
    (∫⁻ H in Ioi (0:ℝ),∑' p,∑' k : (v : Fin 4)→Fin (r v)→Frequency,
      if keep p k then ENNReal.ofReal ‖mFourierCoeff (F H p) (fun v => signedFrequency v (σ v) (k v) (q p v))‖*
        ∏ v,∏ a,ENNReal.ofReal ((wilsonPrincipal m w (k v a))⁻¹) else 0 ∂wilsonNormalReturnMeasure d)<⊤ := by
  classical
  have H := mixed_wick_length_budget hm hw hd ρ sm hs r i j s t ε
    (fun _ (_ : Unit) _ => (1:DiracMatrix)) (fun _ _ => 1) (fun _ _ => represents_one)
    (D:=1) (by norm_num) (fun _ => by simp [tsum_fintype]) σ (fun p _ => q p) (fun p _ => keep p)
  have single (f : Unit→ℝ≥0∞) : (∑' k,f k)=f () := by simp [tsum_fintype]
  simpa only [single,Matrix.one_mul] using H

end UV.WilsonCharge
