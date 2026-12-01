import UV.WilsonChargeWickProjectionFamilies
import UV.WilsonChargeWickProjectionLoops
import UV.WilsonWienerChargedLines

/-! Combining marginal principal circulations with charge-summable length
symbols on the same four-torus. Their Fourier coefficients see the whole
product and a single preparation. -/
noncomputable section
namespace UV.WilsonCharge
open Classical MeasureTheory Finset Real Set UnitAddTorus UV.WilsonWiener UV.FurtherCurvatureShell
open scoped ENNReal ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

private theorem trace_norm (A : DiracMatrix) : ‖A.trace‖≤4*‖A‖ := by
  apply (norm_sum_le _ _).trans
  exact (sum_le_sum (fun i _ => wilson_matrix_entry_le_opnorm A i i)).trans_eq (by simp [nsmul_eq_mul])

theorem trace_spin_symbol {B : ℝ} {F : Symbol} (H : Represents B F) :
    Represents (4*B) (fun x => (F x).trace • (1:DiracMatrix)) := by
  obtain ⟨a,ha,hb,read⟩ := H
  let f := fun k => (a k).trace • (1:DiracMatrix)
  have cost k : ‖f k‖≤4*‖a k‖ := by simpa only [f,norm_smul,norm_one,mul_one] using trace_norm (a k)
  have major := ha.mul_left 4
  have sf := major.of_nonneg_of_le (fun k => norm_nonneg (f k)) cost
  have mass := sf.tsum_le_tsum cost major
  rw [tsum_mul_left] at mass
  replace mass := mass.trans (mul_le_mul_of_nonneg_left hb (by norm_num : 0≤(4:ℝ)))
  refine ⟨f,sf,mass,fun x => ?_⟩
  let tr := (Matrix.traceLinearMap (Fin 4) ℂ ℂ).toContinuousLinearMap
  have h : Summable (fun k => mFourier k x • a k) :=
    Summable.of_norm (by simpa only [norm_smul,norm_character,one_mul] using ha)
  have hs := (tr.hasSum h.hasSum).smul_const (1:DiracMatrix)
  simpa only [tr,ContinuousLinearMap.coe_coe,LinearMap.coe_toContinuousLinearMap',Matrix.traceLinearMap_apply,
    Matrix.trace_smul,smul_eq_mul,mul_smul,read x,f] using hs.tsum_eq

/-- A trace of the actual ordered physical spin matrices and translations
per long loop has a Fourier representative on the preparation box.
Their Wiener budgets sum uniformly over every charged circulation. -/
theorem physical_trace_product_symbols {m w : ℝ} (hm : 0<m) (hw : 0≤w) {t : ℕ}
    (r : Fin t→ℕ) (axis : (v : Fin t)→Fin (r v+2)→Fin 4) (dir : (v : Fin t)→Fin (r v+2)→Bool) :
    ∃ K : ℝ≥0∞,K<⊤ ∧ ∀ (off cin : (v : Fin t)→Fin (r v+2)→TorusMode),
      ∃ (G : (Fin t→TorusMode)→Symbol) (B : (Fin t→TorusMode)→ℝ),
        (∀ k,Represents (B k) (G k)) ∧ (∑' k,ENNReal.ofReal (B k))≤K ∧
        ∀ k (g : WilsonGeometry),G k (lengthPoint (fun j => (g.2 j:ℝ)))=
          (∏ v,((∏ a,wilsonMarkCharacter (wilsonHopSign (dir v a)*((k v+cin v a) (axis v a))) (g.2 (axis v a)))*
            (physicalVisitWord m w g (axis v) (dir v) (off v) (k v)).trace)) • (1:DiracMatrix) := by
  classical
  obtain ⟨R,C,_,_,hC,free⟩ := all_mode_wiener hm hw
  obtain ⟨U,L,D,E,ru,rl,hD,_,vertex⟩ := marked_vertex_budget w
  let S := fun k (x : LengthTorus) => ((wilsonPrincipal m w k:ℂ) • (1:DiracMatrix)+extensionHop R w k x)⁻¹
  let V := fun j b k => markedVertex U L w j b k (fun i : Fin 0 => i.elim0)
  have vv j b k : Represents D (V j b k) := by
    simpa [V] using vertex j b k (fun i : Fin 0 => i.elim0)
  let T := fun v : Fin t => 4*(C*D/(m+4*w))^(r v+2)
  let K := ∏ v, ENNReal.ofReal (T v)*(ENNReal.ofReal wilsonAxisSum)^4
  refine ⟨K,ENNReal.prod_lt_top fun v _ => by dsimp [T]; finiteness,?_⟩
  intro off cin
  let A := fun v (k : TorusMode) (x : LengthTorus) => (List.ofFn (fun a => S (k+off v a) x*
    V (axis v a) (dir v a) (k+cin v a) x)).prod
  let b := fun v (k : TorusMode) => T v*∏ a,wilsonChargedFactor (k+off v a)
  have single (v k) : Represents (b v k) (fun x => (A v k x).trace • (1:DiracMatrix)) := by
    have W := trace_spin_symbol (ordered_word _ _ (fun a : Fin (r v+2) =>
      ((free (k+off v a)).2.1.product (vv (axis v a) (dir v a) (k+cin v a)))))
    have norm (a) : C/wilsonPrincipal m w (k+off v a)*D=(C*D/(m+4*w))*wilsonChargedFactor (k+off v a) := by
      simp only [wilsonPrincipal,wilsonChargedFactor,div_eq_mul_inv,mul_inv_rev,one_mul]; ring
    simpa only [b,T,norm,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,mul_assoc] using W
  let G := fun (k : Fin t→TorusMode) x => (∏ v,(A v (k v) x).trace) • (1:DiracMatrix)
  refine ⟨G,fun k => ∏ v,b v (k v),fun k => scalar_word _ _ (fun v => single v (k v)),?_,?_⟩
  · have nb v k : 0≤b v k := (norm_nonneg _).trans ((single v k).bound 0)
    simp_rw [ENNReal.ofReal_prod_of_nonneg (fun v _ => nb v _)]
    rw [wilson_independent_sums (fun v k => ENNReal.ofReal (b v k))]
    apply prod_le_prod'; intro v _
    have sc (k : TorusMode) : ENNReal.ofReal (b v k)=ENNReal.ofReal (T v)*ENNReal.ofReal (∏ a,wilsonChargedFactor (k+off v a)) :=
      ENNReal.ofReal_mul (by dsimp [T]; positivity)
    simp_rw [sc,ENNReal.tsum_mul_left]
    apply mul_le_mul_left'
    convert wilson_charged_many_visit_bound (off v 0) (off v 1) (fun a : Fin (r v) => off v a.succ.succ) using 2
    funext k
    rw [Fin.prod_univ_succ,Fin.prod_univ_succ,show (0 : Fin (r v+1)).succ = (1 : Fin (r v+2)) by ext; simp]
    apply congrArg ENNReal.ofReal; ring
  · intro k g
    apply congrArg (fun c : ℂ => c • (1:DiracMatrix))
    apply prod_congr rfl; intro v _
    let h := fun j => (g.2 j:ℝ)
    have box j : h j∈Icc (1:ℝ) 2 := (g.2 j).2
    let f := fun a : Fin (r v+2) => wilsonMarkCharacter (wilsonHopSign (dir v a)*((k v+cin v a) (axis v a))) (h (axis v a))
    let M := fun a : Fin (r v+2) => ((wilsonPrincipal m w (k v+off v a):ℂ) • (1:DiracMatrix)+wilsonFreeHop w (k v+off v a) h)⁻¹*
      wilsonVisitSpin (axis v a) (if dir v a then 1 else -1) (h (axis v a)) w
    have entry (a : Fin (r v+2)) : S (k v+off v a) (lengthPoint h)*V (axis v a) (dir v a) (k v+cin v a) (lengthPoint h)=f a • M a := by
      rw [show S (k v+off v a) (lengthPoint h)=_ from (free _).1 h box]
      dsimp only [V]
      rw [marked_vertex_on_box ru rl _ _ _ _ _ h (box _)]
      simp only [pow_zero,one_mul,Finset.univ_eq_empty,Matrix.mul_smul]
      cases e : dir v a <;> simp [f,M,e,wilsonHopSign]
    have prod_smul {n : ℕ} (u : Fin n→ℂ) (m : Fin n→DiracMatrix) :
        (List.ofFn (fun a => u a • m a)).prod=(∏ a,u a) • (List.ofFn m).prod := by
      induction n with
      | zero => simp
      | succ n ih =>
        simp only [List.ofFn_succ,List.prod_cons,Fin.prod_univ_succ,ih,smul_mul_smul]
    change (List.ofFn (fun a => S _ (lengthPoint h)*V _ _ _ (lengthPoint h))).prod.trace=_
    simp_rw [entry]
    rw [prod_smul,Matrix.trace_smul]
    rfl



/-- On a fixed physical length cell, the ordered spin trace and incoming
translation of every long closed charged line. -/
def cellSpinTraces {u : ℕ} (m w : ℝ) (r : Fin u→ℕ)
    (axis : (v : Fin u)→Fin (r v+2)→Fin 4) (dir : (v : Fin u)→Fin (r v+2)→Bool)
    (off cin : (v : Fin u)→Fin (r v+2)→TorusMode) (k : Fin u→TorusMode) (h : Chart) : DiracMatrix :=
  (∏ v,(∏ a,wilsonMarkCharacter (wilsonHopSign (dir v a)*((k v+cin v a) (axis v a))) (h (axis v a)))*
    (List.ofFn (fun a => ((wilsonPrincipal m w (k v+off v a):ℂ) • (1:DiracMatrix)+
        wilsonFreeHop w (k v+off v a) h)⁻¹*
        wilsonVisitSpin (axis v a) (if dir v a then 1 else -1) (h (axis v a)) w)).prod.trace) • (1:DiracMatrix)

set_option maxHeartbeats 800000 in
theorem physical_long_loop_family {P : Type} {m w : ℝ} (hm : 0<m) (hw : 0≤w) {u : ℕ}
    (n : Fin u→ℕ) (axis : (v : Fin u)→Fin (n v+2)→Fin 4) (dir : (v : Fin u)→Fin (n v+2)→Bool)
    (off cin : P→(v : Fin u)→Fin (n v+2)→TorusMode) :
    LengthSpinFamilyBound (fun p => cellSpinTraces m w n axis dir (off p) (cin p)) := by
  obtain ⟨K,finite,budget⟩ := physical_trace_product_symbols hm hw n axis dir
  refine ⟨K,finite,fun p => ?_⟩
  obtain ⟨G,B,rep,total,read⟩ := budget (off p) (cin p)
  refine ⟨G,B,rep,total,fun k h box => ?_⟩
  let g : WilsonGeometry := (⟨1,show (0:ℝ)<1 by norm_num⟩,fun v => ⟨_,box v⟩)
  exact read k g

set_option maxHeartbeats 1000000 in
/-- Finite joint absolute sum for any mixture of principal marginal loops
and ordered charged loops with two or more visits. All charged and photon
momenta are summed with a single length integration and vacuum weight.
The charged local-transfer restrictions can be imposed in `keep`. -/
theorem mixed_physical_wick_loops_absolute {m w d : ℝ} (hm : 0<m) (hw : 0≤w) (hd : 0<d)
    (ρ : Fin 4→ℝ→ℝ) (sm : ∀ j,ContDiff ℝ (⊤:ℕ∞) (ρ j)) (hs : ∀ j,Function.support (ρ j)⊆Icc (1:ℝ) 2)
    {u : ℕ} (n : Fin u→ℕ) (axis : (v : Fin u)→Fin (n v+2)→Fin 4) (dir : (v : Fin u)→Fin (n v+2)→Bool)
    (r : Fin 4→ℕ) {b : ℕ} (i j : Fin b→Fin 4) (s t ε : Fin b→Bool)
    (off cin : (Fin b→Frequency)→(v : Fin u)→Fin (n v+2)→TorusMode)
    (σ : (v : Fin 4)→Fin (r v)→Bool) (q : (Fin b→Frequency)→(Fin u→TorusMode)→Frequency)
    (keep : (Fin b→Frequency)→(Fin u→TorusMode)→((v : Fin 4)→Fin (r v)→Frequency)→Bool) :
    let F := fun H (p : Fin b→Frequency) k x => realSpin (preparedVacuum m w ρ x)*
      (cellSpinTraces m w n axis dir (off p) (cin p) k (cellLength x)*
        ((∏ a,cellWickAmplitude H (cellLength x) (i a) (j a) (s a) (t a) (ε a) (p a)) • (1:DiracMatrix)))
    (∫⁻ H in Ioi (0:ℝ),∑' p,∑' k,∑' l : (v : Fin 4)→Fin (r v)→Frequency,
      if keep p k l then ENNReal.ofReal ‖mFourierCoeff (F H p k) (fun v => signedFrequency v (σ v) (l v) (q p k v))‖*
        ∏ v,∏ a,ENNReal.ofReal ((wilsonPrincipal m w (l v a))⁻¹) else 0 ∂wilsonNormalReturnMeasure d)<⊤ := by
  exact physical_family_wick_absolute hm hw hd ρ sm hs r i j s t ε _
    (physical_long_loop_family hm hw n axis dir off cin) σ q keep

end UV.WilsonCharge
