import UV.PairPlaneFrameTensor

/-! Uniform limits for the lifted transverse response, jointly over the incident direction and the two real unit probes. The tree limit is the transverse projector, never a zero-mode value. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology InnerProductSpace RealInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.PairPlane.Diagonal.Screen

set_option maxHeartbeats 1500000

open UV.SectorPlane
local notation "Q" => OSFourSpace

structure Moving where
  axes : ∀ e, Axes e
  cont : ∀ i, Continuous (fun e => (axes e).pol i)

def globalAxes : Moving := ⟨canonical,transverse_cont⟩

abbrev Trial := Direction × Direction × Direction

namespace Moving
variable (W : Moving)

def test (z : Trial) (A : Mat) := (W.axes z.1).lift A z.2.1.val z.2.2.val

theorem test_scale (z : Trial) (c : ℂ) (A : Mat) :
    c * W.test z A = W.test z (c • A) := (W.axes z.1).lift_scale c A _ _

theorem test_one (z : Trial) (r : ℝ) (hr : 0 < r) :
    W.test z 1 = (projectionT z.2.1 z.2.2 (r • z.1.val) : ℂ) :=
  (W.axes z.1).lift_projector hr _ _

theorem component_cont {Z : Type} [TopologicalSpace Z] {e x : Z → Direction}
    (he : Continuous e) (hx : Continuous x) (i : Fin 3) :
    Continuous (fun z => (W.axes (e z)).component (x z).val i) :=
  hx.subtype_val.inner ((W.cont i).comp he).subtype_val

def tested (A : Response Direction) : C(ℝ × Trial,ℂ) where
  toFun z := W.test z.2 (readMatrix A z.1 z.2.1)
  continuous_toFun := by
    have he : Continuous (fun z : ℝ × Trial => z.2.1) := continuous_snd.fst
    simp only [test,Axes.lift,readMatrix, Matrix.of_apply]
    apply continuous_finset_sum
    intro i _
    apply continuous_finset_sum
    intro j _
    exact ((Complex.continuous_ofReal.comp (W.component_cont he continuous_snd.snd.fst i)).mul
      ((A i j).continuous.comp (continuous_fst.prodMk he))).mul
      (Complex.continuous_ofReal.comp (W.component_cont he continuous_snd.snd.snd j))

theorem tested_zero (A : Response Direction) (z : Trial) :
    W.tested A (0,z) = W.test z (readMatrix A 0 z.1) := rfl

theorem uniform_tensor (F : ℕ → Response Direction) (n : ℕ) :
    TendstoUniformly (fun r : ℝ => fun z : Trial =>
      (r:ℂ)^2 * W.test z (poleMatrix (slice F z.1) n r))
      (fun z => W.test z (readMatrix (residue F n) 0 z.1)) (𝓝[>] 0) := by
  letI := sphere_compact
  refine uniform_agree (W.tested (residue F n)) _ (fun r hr z => ?_)
  rw [W.test_scale,pole_scale F n hr]
  rfl

theorem uniform_tree (F : ℕ → Response Direction) :
    TendstoUniformly (fun r : ℝ => fun z : Trial =>
      (r:ℂ)^2 * W.test z (poleMatrix (slice F z.1) 0 r))
      (fun z => (projectionT z.2.1 z.2.2 z.1.val : ℂ)) (𝓝[>] 0) := by
  have ht := W.uniform_tensor F 0
  simp_rw [residue_zero,read_one,W.test_one _ 1 one_pos,one_smul] at ht
  exact ht

end Moving

end UV.PairPlane.Diagonal.Screen
