import UV.ZeroBoxDerivedJets
import UV.CTRootedSource
import Mathlib.Analysis.Complex.RealDeriv

/-! Labelled multilinear source coefficients. Extracting any mixed
jet at zero selects exactly its own contact, even if two independent
labels carry identical Fourier transfers. No factorial is missing. -/

noncomputable section
open MeasureTheory Filter Set UV.SectorPlane
open scoped Topology
namespace UV.BoxLimit.Source

set_option maxHeartbeats 1200000

open scoped ContDiff
variable {L : Type} [Fintype L] [DecidableEq L]

def pulse (i : L) : L → ℝ := Pi.single i 1

def mon (A : Finset L) (y : L → ℝ) : ℂ := ↑(∏ i ∈ A,y i)

omit [DecidableEq L] in
theorem mon_smooth (A : Finset L) : ContDiff ℝ ∞ (mon A) := by
  classical
  have hc : ContDiff ℝ ∞ (fun y : L → ℝ => ∏ i ∈ A,y i) := by
    induction A using Finset.induction with
    | empty => simp only [Finset.prod_empty];exact contDiff_const
    | insert i A hi ih =>
      simp only [Finset.prod_insert hi]
      exact (contDiff_apply ℝ ℝ i).mul ih
  exact Complex.ofRealCLM.contDiff.comp hc

omit [Fintype L] [DecidableEq L] in
theorem mon_zero {A : Finset L} (ha : A≠∅) : mon A 0=0 := by
  obtain ⟨i,hi⟩ := Finset.nonempty_iff_ne_empty.mpr ha
  have h : (∏ j ∈ A,(0:L → ℝ) j)=0 := Finset.prod_eq_zero hi rfl
  rw [mon,h,Complex.ofReal_zero]

omit [Fintype L] in
theorem fixed_monomial {A : Finset L} {i : L} (hi : i∉A) (y : L → ℝ) (t : ℝ) :
    mon A (y+t • pulse i)=mon A y := by
  unfold mon
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  have h : j≠i := fun h => hi (h ▸ hj)
  simp [pulse,h]

theorem mon_line (i : L) (A : Finset L) :
    ctJet [pulse i] (mon A) = if i∈A then mon (A.erase i) else fun _ => 0 := by
  funext y
  by_cases hi : i∈A
  · rw [if_pos hi]
    have hm (z : L → ℝ) : mon A z = (z i:ℂ)*mon (A.erase i) z := by
      rw [mon,mon,← Finset.mul_prod_erase _ _ hi,Complex.ofReal_mul]
    have h (t : ℝ) : mon A (y+t • pulse i)=((y i+t:ℝ):ℂ)*mon (A.erase i) y := by
      rw [hm,fixed_monomial (Finset.notMem_erase _ _)]
      simp [pulse]
    change deriv (fun t : ℝ => mon A (y+t • pulse i)) 0=_
    simp only [h]
    simpa using (((hasDerivAt_id' (0:ℝ)).const_add (y i)).ofReal_comp.mul_const
      (mon (A.erase i) y)).deriv
  rw [if_neg hi]
  simp only [ctJet,fixed_monomial hi,deriv_const']

theorem mon_jet (l : List L) (A : Finset L) :
    ctJet (l.map pulse) (mon A) 0 = if (l:Multiset L)=A.val then 1 else 0 := by
  induction l generalizing A with
  | nil =>
    by_cases h : A=∅
    · simp [h,ctJet,mon]
    have hv : (0:Multiset L)≠A.val := fun he => h (Finset.val_inj.mp he.symm)
    simp [ctJet,mon_zero h,hv]
  | cons i l ih =>
    have hp : (pulse i :: l.map pulse).Perm (l.map pulse ++ [pulse i]) := by
      simpa using (List.perm_append_comm (l₁:=[pulse i]) (l₂:=l.map pulse))
    rw [List.map_cons,jet_perm (mon_smooth A) hp,ctJet_append,mon_line]
    by_cases hi : i∈A
    · have hh : i ::ₘ (A.erase i).val=A.val := by
        rw [←Finset.insert_val_of_notMem (Finset.notMem_erase i A),Finset.insert_erase hi]
      rw [if_pos hi,ih,←hh,←Multiset.cons_coe]
      simp only [Multiset.cons_inj_right]
    have he : (↑(i::l):Multiset L)≠A.val :=
      fun h => hi (show i∈A.val by rw [←h];simp)
    rw [if_neg hi,if_neg he]
    cases l.map pulse with
    | nil => rfl
    | cons => exact ctJet_const _ _ _ _

end UV.BoxLimit.Source
