import UV.ZeroTorusComparison
import UV.ZeroRotationIntegral
import UV.ZeroAxialGrid

/-! Internal photon contractions in any single orthonormal sector frame. The frame may be chosen along the limiting soft direction and remains fixed during the torus limit. -/

noncomputable section
open MeasureTheory Real Set Filter UV.SectorPlane UV.HeatLinkMarks UV.HeatLinkMarks.Soft
open UV.MarkedRay UV.RelativeSoft UV.FurtherCurvatureShell UV.HeatLinkMarks.HeatSewing
open scoped Classical Topology Matrix.Norms.L2Operator RealInnerProductSpace
namespace UV.HeatRotation

set_option maxHeartbeats 1600000

variable {h t : ℕ} {V : Type} [DecidableEq V] [Fintype V] (G : HeatSewing h t V (Fin 2))
variable {m a : ℝ}

abbrev Lab (h t : ℕ) := Edges h t → Fin 4

def frameUnit (B : Motion) (i : Fin 4) : UnitVector K :=
  ⟨B (osAxis i).val,by rw [B.norm_map,(osAxis i).property]⟩

def basic : Motion := LinearIsometryEquiv.refl ℝ K

def completeTest (B : Motion) (i j : Fin 4) (l r : Lab h t) : Tests h t (Fin 2) where
  left := frameUnit B ∘ l
  right := frameUnit B ∘ r
  external := ![frameUnit B i,frameUnit B j]

def tensor (a m e : ℝ) (B : Motion) (i j : Fin 4) (k : K)
    (T : Fin t → Chord h →L[ℝ] K) (δ : Fin t → K) :=
  ∑ l : Lab h t, ∑ r : Lab h t,
    G.continuumDivided a m e (completeTest B i j l r) k T δ

def torusTensor (a m e d : ℝ) (B : Motion) (i j : Fin 4) (k : K)
    (tree : Fin t → Chord h → K) (first : ∀ v,Fin (G.r v)) :=
  ∑ l : Lab h t, ∑ r : Lab h t,
    G.torusSum a m e d (completeTest B i j l r) k tree first

theorem tensor_change (hm : 0<m) (ha : 0<a) (e : ℝ) {T : Fin t → Chord h →L[ℝ] K}
    (hT : Isotropic T) (B L : Motion) (P : Equiv.Perm (Fin 4)) (s : Fin 4 → ℝ)
    (hs : ∀ i,(s i)^2=1)
    (hf : ∀ i,(frameUnit B (P i)).val = s i • L (osAxis i).val)
    (i j : Fin 4) (k : K) :
    tensor G a m e B (P i) (P j) (L k) T 0 =
      ((s i:ℂ)*s j)*tensor G a m e basic i j k T 0 := by
  let E : Equiv.Perm (Lab h t) := Equiv.arrowCongr (Equiv.refl _) P
  unfold tensor
  rw [Finset.mul_sum]
  apply Fintype.sum_equiv E.symm
  intro l
  rw [Finset.mul_sum]
  apply Fintype.sum_equiv E.symm
  intro r
  have ht : TestChange L (completeTest basic i j (E.symm l) (E.symm r))
      (completeTest B (P i) (P j) l r) (s ∘ E.symm l) (s ∘ E.symm r) ![s i,s j] := by
    constructor
    · intro x
      change (frameUnit B (l x)).val = s (P.symm (l x)) • L (osAxis (P.symm (l x))).val
      simpa only [Equiv.apply_symm_apply] using hf (P.symm (l x))
    · intro x
      change (frameUnit B (r x)).val = s (P.symm (r x)) • L (osAxis (P.symm (r x))).val
      simpa only [Equiv.apply_symm_apply] using hf (P.symm (r x))
    · intro x
      fin_cases x
      · exact hf i
      · exact hf j
    · intro x
      rw [mul_pow]
      simp only [Function.comp_apply,hs,one_mul]
  simpa only [Fin.prod_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one] using
    move_integral G ht hm ha e k hT

end UV.HeatRotation