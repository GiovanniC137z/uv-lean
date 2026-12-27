import UV.ZeroUniformJet
import UV.ZeroHeatBorder

/-! Convergence and domination take place before the single common
Maxwell average. Rows and columns of each physical probe stay fixed. -/

noncomputable section
open MeasureTheory UV.SectorPlane UV.WilsonCharge UV.HeatLinkMarks UV.RelativeSoft
open UV.BoundedHop UV.ChargeGrowth
open scoped ComplexInnerProductSpace ContDiff
namespace UV.CellSpectrum

def extendTable (I J : Type) : TraceKernel I →L[ℝ] TraceKernel (I ⊕ J) :=
  ((ContinuousLinearMap.fst ℂ ℂ (HSKernel I)).prod
    ((padKernel I J).comp (ContinuousLinearMap.snd ℂ ℂ (HSKernel I)))).restrictScalars ℝ

variable {X : Type} (D : ChordFrame) {a : ℝ} (ha : 0 < a)
  (F : X → UV.BoundedHop.Field) {n : ℕ} (v w : Fin n → Fiber D 4) (m : ℝ)

def constantBorder : TraceKernel (WholeIndex ⊕ Fin n) :=
  (-(Fintype.card (Fin n):ℂ),probeBorder (fun i => (spinBasis D 4).repr (v i))
    (fun i => (spinBasis D 4).repr ((m:ℂ)⁻¹ • w i)))

theorem joint_affine (x : X) (t : ℝ) :
    jointTable D ha (F x) v w m t = constantBorder D v w m +
      extendTable WholeIndex (Fin n) (jetTable D.basis ha (F x) (spinBasis D 4) m 0 t) := by
  apply Prod.ext
  · change (0:ℂ)-_ = -_+0
    rw [zero_sub,add_zero]
  · exact add_comm _ _

theorem joint_rate (h : ∀ x, 1 ≤ (F x).M) (l : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (s : Finset WholeIndex) x t,
      ‖iteratedDeriv l (restoredCut (borderSet (Fin n) s) ∘ jointTable D ha (F x) v w m) t‖ ≤
        C * (F x).M ^ (l*l) := by
  let f := fun x => jetTable D.basis ha (F x) (spinBasis D 4) m 0
  let B := tableCost D.basis ha m
  have hB (j) : 0 ≤ B j := mul_nonneg (mul_nonneg (norm_nonneg _)
    (cost_nonneg _ _ _)) measureReal_nonneg
  have hf (x) : ContDiff ℝ ∞ (f x) := (table_smooth D.basis ha (F x) (spinBasis D 4) m).1
  have hd (x j t) : ‖iteratedDeriv j (f x) t‖ ≤ B j * (F x).M^j := by
    unfold f
    rw [(table_smooth D.basis ha (F x) (spinBasis D 4) m).2]
    exact table_jet_bound ..
  obtain ⟨C,hc,hk⟩ := affine_cut_rate (extendTable WholeIndex (Fin n)) (constantBorder D v w m)
    h hf B hB hd l
  refine ⟨C,hc,fun s x t => ?_⟩
  simp only [Function.comp_def,joint_affine D ha F]
  exact hk (borderSet (Fin n) s) x t

end UV.CellSpectrum