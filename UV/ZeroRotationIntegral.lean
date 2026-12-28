import UV.ZeroRotationSigns
import UV.ZeroContinuumLimit

/-! Rotate the independent photon chords simultaneously. The tree routings of a momentum-conserving graph are scalar linear combinations of chords at zero offset. -/

noncomputable section
open MeasureTheory Real Set Filter UV.SectorPlane UV.HeatLinkMarks UV.HeatLinkMarks.Soft
open UV.MarkedRay UV.RelativeSoft UV.FurtherCurvatureShell UV.HeatLinkMarks.HeatSewing
open scoped Classical Topology Matrix.Norms.L2Operator RealInnerProductSpace
namespace UV.HeatRotation

set_option maxHeartbeats 1600000

variable {h t : ℕ} {V : Type} [DecidableEq V] [Fintype V] (G : HeatSewing h t V (Fin 2))

def Isotropic (T : Fin t → Chord h →L[ℝ] K) :=
  ∀ (L : Motion) (z : Chord h) (i : Fin t), T i (L ∘ z) = L (T i z)

theorem scalar_routing (T : Fin t → Chord h →L[ℝ] K) (a : Fin t → Fin h → ℝ)
    (hT : ∀ i z,T i z = ∑ j,a i j • z j) : Isotropic T := by
  intro L z i
  simp only [hT,Function.comp_apply,map_sum,map_smul]

def move (L : Motion) : Chord h ≃ᵐ Chord h :=
  MeasurableEquiv.piCongrRight (fun _ => L.toHomeomorph.toMeasurableEquiv)

theorem move_volume (L : Motion) : MeasurePreserving (move (h:=h) L) :=
  volume_preserving_pi (f:=fun _ : Fin h => (L : K → K)) fun _ => L.measurePreserving

theorem move_flow {T : Fin t → Chord h →L[ℝ] K} (hT : Isotropic T)
    (L : Motion) (z : Chord h) :
    flow (HeatSewing.route T 0) (move L z) = L ∘ flow (HeatSewing.route T 0) z := by
  funext i
  cases i with
  | inl i => rfl
  | inr i =>
    change T i (L ∘ z)+0 = L (T i z+0)
    rw [add_zero,add_zero,hT]

variable {L : Motion} {U W : Tests h t (Fin 2)} {l r : Edges h t → ℝ}
  {s : Fin 2 → ℝ} {m a : ℝ}

theorem move_integral (hc : TestChange L U W l r s) (hm : 0<m) (ha : 0<a)
    (e : ℝ) (p : K) {T : Fin t → Chord h →L[ℝ] K} (hT : Isotropic T) :
    G.continuumDivided a m e W (L p) T 0 =
      (∏ i,(s i:ℂ)) * G.continuumDivided a m e U p T 0 := by
  unfold continuumDivided
  rw [←(move_volume L).integral_comp (move L).measurableEmbedding
    (G.divided a m e W (L p) (HeatSewing.route T 0)),←integral_const_mul]
  apply integral_congr_ae
  apply ae_of_all
  intro z
  change G.density a m e W ![L p,-L p] (flow (HeatSewing.route T 0) (move L z))/(‖L p‖:ℂ)^2 =
    _ * (G.density a m e U ![p,-p] (flow (HeatSewing.route T 0) z)/(‖p‖:ℂ)^2)
  have he : (![L p,-L p] : Q 2) = L ∘ ![p,-p] := by
    funext i
    fin_cases i <;> simp
  rw [he,move_flow hT,change_density G hc hm ha,L.norm_map,mul_div_assoc]

end UV.HeatRotation