import UV.PairPlaneMixedJets

/-! A square-free coefficient depends linearly on each marked mode and is independent of every absent label. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace RealInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.PairPlane.Rooted

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.ThermalPair.Duhamel UV.BoxLimit.Source
open UV.ChargedWord hiding degree heat cost term weight
open scoped Matrix.Norms.L2Operator
variable {j n d : ℕ}

def Vary (b : Fin n) (P Q R : Modes n) : Prop :=
  R b = P b - Q b ∧ ∀ i, i ≠ b → Q i = P i ∧ R i = P i

def Varies (b : Fin n) (J K H : Family n) : Prop :=
  (∀ S, b ∉ S → K S = J S ∧ H S = J S) ∧ ∀ S, b ∈ S → H S = J S - K S

variable {P Q R : Modes n} {J K H : Family n} {b : Fin n}

theorem Varies.stable (h : Varies b J K H) (p : Vary b P Q R) :
    Varies b (act P J) (act Q K) (act R H) := by
  constructor
  · intro S hb
    have hh (i : Fin n) (hi : i ∈ S) :
        Q i (K (S.erase i)) = P i (J (S.erase i)) ∧
        R i (H (S.erase i)) = P i (J (S.erase i)) := by
      obtain ⟨eq,er⟩ := p.2 i (by rintro rfl; exact hb hi)
      obtain ⟨ek,eh⟩ := h.1 (S.erase i) (fun he => hb (Finset.mem_of_mem_erase he))
      rw [eq,er,ek,eh]
      exact ⟨rfl,rfl⟩
    simp only [act,(h.1 S hb).1,(h.1 S hb).2]
    exact ⟨congrArg _ (Finset.sum_congr rfl fun i hi => (hh i hi).1),
      congrArg _ (Finset.sum_congr rfl fun i hi => (hh i hi).2)⟩
  · intro S hb
    rw [act,act,act,h.2 S hb,map_sub,add_sub_add_comm,← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : i = b
    · subst i
      obtain ⟨ek,eh⟩ := h.1 (S.erase b) (Finset.notMem_erase _ _)
      rw [p.1,ek,eh,LinearMap.sub_apply]
    · obtain ⟨eq,er⟩ := p.2 i hi
      rw [eq,er,h.2 (S.erase i) (Finset.mem_erase.mpr ⟨Ne.symm hi,hb⟩),map_sub]

theorem Varies.step (h : Varies b J K H) (p : Vary b P Q R) (t : ℝ) :
    Varies b (fun S => diffuse t (act P (act P J) S - laplace (J S)))
      (fun S => diffuse t (act Q (act Q K) S - laplace (K S)))
      (fun S => diffuse t (act R (act R H) S - laplace (H S))) := by
  have h2 := (h.stable p).stable p
  constructor
  · intro S hb
    simp [(h.1 S hb).1,(h.1 S hb).2,(h2.1 S hb).1,(h2.1 S hb).2]
  · intro S hb
    dsimp only
    rw [h2.2 S hb,h.2 S hb,map_sub (laplace),sub_sub_sub_comm,map_sub (diffuse t)]

theorem varies_evolution (p : Vary b P Q R) (j : ℕ) (u : Fin (j+1) → ℝ) :
    Varies b (evolution P j u) (evolution Q j u) (evolution R j u) := by
  induction j with
  | zero =>
    refine ⟨fun _ _ => ⟨rfl,rfl⟩,?_⟩
    intro S hb
    have hs : S ≠ ∅ := Finset.nonempty_iff_ne_empty.mp ⟨b,hb⟩
    simp [evolution,seed,hs]
  | succ j ih =>
    simp only [evolution]
    exact (ih (Fin.tail u)).step p _

end UV.PairPlane.Rooted
