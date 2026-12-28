import UV.PairDiracRegular
import UV.PairDiracTelescoping

/-! Extract one transfer length for each labelled potential. A
single continuous word realizes the quotient at all lengths, with
no division by a zero momentum. -/

noncomputable section
open MeasureTheory Filter Set Complex
open scoped Topology ComplexConjugate
namespace UV.PairPlane.Diagonal

set_option maxHeartbeats 1500000

open scoped Matrix.Norms.L2Operator
variable {X ι : Type} [TopologicalSpace X] [DecidableEq ι]
    {w : X → ℝ} {u v : X → ι → Momentum} {r : X → ι → ℝ}

theorem normalize_jet (s : Bool) (hw : Continuous w)
    (hu : ∀ i,Continuous (fun x => u x i)) (hn : ∀ x i,‖u x i‖≤1)
    (hr : ∀ i,Continuous (fun x => r x i)) (hv : ∀ i,Continuous (fun x => v x i))
    (hd : ∀ x i,‖v x i‖≤1) (M : Finset ι) (cs : List Bool) (S : Finset ι) (hs : S⊆M) :
    ∃ F,Word X (grade cs) F ∧ ∀ x k,
      jet (w x,s) (u x) (fun i => r x i • v x i) M cs S k=
        (∏ i∈S,r x i) • F x k := by
  induction cs,S using jet_induct with
  | start S =>
    by_cases h : S=∅
    · exact ⟨_,.id,by simp [h,jet]⟩
    · exact ⟨_,.vanish _,by simp [h,jet]⟩
  | stepper c cs S ih jf =>
    obtain ⟨A,hA,eA⟩ := ih hs
    have hm (i) (hi : i∈S) : ∃ F,Word X (grade (c::cs)) F ∧ ∀ x k,
        diracSlash (u x i)*walk M (fun j => r x j • v x j) i
          (jet (w x,s) (u x) (fun j => r x j • v x j) M (c::cs) (S.erase i)) k =
          (∏ j∈S,r x j) • F x k := by
      obtain ⟨B,hB,eB⟩ := jf i hi ((Finset.erase_subset i S).trans hs)
      obtain ⟨C,hC,eC⟩ := take_mark (hr i) (hv i) (fun x => hd x i) hB
      have h := (Word.spin (hu i) (fun x => hn x i)).mul hC
      rw [zero_add] at h
      refine ⟨_,h,?_⟩
      intro x k
      rw [walk,if_pos (hs hi),eB,eB,←smul_sub,eC,smul_smul,
        Finset.prod_erase_mul _ _ hi,mul_smul_comm]
    choose! B hB eB using hm
    have h := (free_pole s c hw).mul (word_sum S hB)
    rw [zero_add] at h
    refine ⟨_,((pole_word s c hw).mul hA).add h,?_⟩
    intro x k
    rw [jet_cons,eA,Finset.sum_congr rfl (fun i hi => eB i hi x k),←Finset.smul_sum,
      ←smul_add,mul_smul_comm,mul_add]

end UV.PairPlane.Diagonal
