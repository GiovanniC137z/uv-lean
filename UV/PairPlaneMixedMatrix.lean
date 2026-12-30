import UV.PairPlaneMixedSpin

/-! Distribute scalar factors and branch sums without commuting any pair of Dirac matrices. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace RealInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.PairPlane.Rooted

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.ThermalPair.Duhamel UV.BoxLimit.Source
open UV.ChargedWord hiding degree heat cost term weight
open scoped Matrix.Norms.L2Operator
variable {j n d : ℕ}

theorem matrix_smul (f : Fin j → DiracMatrix) (a : Fin j → ℂ) :
    (List.ofFn fun i => a i • f i).prod = (∏ i, a i) • (List.ofFn f).prod := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [List.ofFn_succ,List.prod_cons,Fin.prod_univ_succ,List.ofFn_succ,List.prod_cons]
    rw [ih (fun i => f i.succ) (fun i => a i.succ),smul_mul_assoc,mul_smul_comm,smul_smul]

theorem matrix_sum (f : Fin j → Bool → DiracMatrix) :
    (List.ofFn fun i => ∑ b, f i b).prod =
      ∑ z : Split j, (List.ofFn fun i => f i (z i)).prod := by
  induction j with
  | zero => simp [Split]
  | succ j ih =>
    rw [List.ofFn_succ,List.prod_cons,ih (fun i => f i.succ),Finset.sum_mul,
      ← (Fin.consEquiv (fun _ : Fin (j+1) => Bool)).sum_comp,Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [List.ofFn_succ,List.prod_cons]
    simp [Fin.consEquiv_apply]

theorem spin_bound (a : Axes n) (q : Wave n) (v : Word j n) (z : Split j) :
    ‖spinTrace a q v z‖ ≤ ‖Diagonal.trace‖ * (2^j * ∏ i, ‖q (sLabel v z i)‖) := by
  have h (b : Block n) (s : Bool) :
      ‖spinAtom a q b s‖ ≤ 2 * ∏ k : Fin (curl b s).length, ‖q ((curl b s).get k)‖ := by
    rcases b with i|⟨i,l⟩ <;> cases s
    · simp [spinAtom,curl,norm_smul]
    · refine (norm_mul_le _ _).trans ?_
      simp [curl,Diagonal.slash_norm,(a i).property]
      linarith [norm_nonneg (q i)]
    · refine (norm_mul_le _ _).trans ?_
      simp [curl,Diagonal.slash_norm,(a i).property,(a l).property]
    · simp [spinAtom,curl]
  refine (Diagonal.trace.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  unfold spinProduct
  refine (List.norm_prod_le _).trans ?_
  rw [List.map_ofFn,List.prod_ofFn]
  refine (Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun i _ => h (v i) (z i))).trans_eq ?_
  rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,
    Fintype.prod_sigma]
  rfl

end UV.PairPlane.Rooted
