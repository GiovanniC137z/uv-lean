import UV.PairDiracLineWeight

/-! Use the grounded incidence basis of the contracted photon
multigraph. Chords include self-loops. Properness is checked by
the incidence deletion test, independently of external momenta. -/

noncomputable section
open MeasureTheory Filter Set Complex
open scoped Topology ComplexConjugate
namespace UV.PairPlane.Diagonal

set_option maxHeartbeats 1500000

open MeasureTheory.Measure
variable {E : Type} [Fintype E] [DecidableEq E] {n : ℕ} {A : E → Fin n → ℝ}
    (R : WilsonIncidenceBasis A)

abbrev Chords (R : WilsonIncidenceBasis A) := R.Chord → OSFourSpace
abbrev freeMeasure := Measure.pi (fun _ : R.Chord => (volume : Measure OSFourSpace))

def ProperGraph (A : E → Fin n → ℝ) :=
  ∀ e,A e ∈ Submodule.span ℝ (A '' {j | j≠e})

theorem routes_meas (b : Fin n → OSFourSpace) :
    Measurable (R.flow b) := by
  apply measurable_pi_lambda
  intro e
  by_cases h : e∈R.tree
  · simp only [WilsonIncidenceBasis.flow,dif_pos h,WilsonIncidenceBasis.onTree]
    exact (wilson_affine_transfer_continuous _ _).measurable
  · simp only [WilsonIncidenceBasis.flow,dif_neg h]
    exact measurable_pi_apply _

theorem routes_continuous {Z : Type} [TopologicalSpace Z]
    {b : Z → Fin n → OSFourSpace} (hb : Continuous b) (z : Chords R) :
    Continuous (fun r => R.flow (b r) z) := by
  apply continuous_pi
  intro e
  by_cases h : e∈R.tree
  · let j : R.tree := ⟨e,h⟩
    have hc : Continuous (fun r => R.offset (b r) j) := by
      have ht : Continuous (fun r (k : Fin 4) => R.basis.coord j (fun v => b r v k)) := by
        apply continuous_pi
        intro k
        exact (R.basis.coord j).continuous_of_finiteDimensional.comp
          (show Continuous (fun r i => b r i k) by fun_prop)
      exact (PiLp.continuous_toLp 2 _).comp ht
    simp only [WilsonIncidenceBasis.flow,dif_pos h,WilsonIncidenceBasis.onTree,
      wilsonAffineTransfer]
    exact hc.add continuous_const
  · simp only [WilsonIncidenceBasis.flow,dif_neg h]
    exact continuous_const

theorem routes_cont {b : ℝ → Fin n → OSFourSpace} (hb : Continuous b) (z : Chords R) :
    Continuous (fun r => R.flow (b r) z) :=
  routes_continuous R hb z

theorem nonzero_route (h : ProperGraph A) (b : Fin n → OSFourSpace) :
    ∀ᵐ z ∂freeMeasure R,∀ e,R.flow b z e≠0 := by
  apply ae_all_iff.mpr
  intro e
  by_cases he : e∈R.tree
  · let j : R.tree := ⟨e,he⟩
    simp only [WilsonIncidenceBasis.flow,dif_pos he,WilsonIncidenceBasis.onTree]
    exact wilson_affine_transfer_null _ (R.active_of_deletion j (h e))
  · simp only [WilsonIncidenceBasis.flow,dif_neg he]
    exact (Measure.quasiMeasurePreserving_eval (fun _ : R.Chord =>
      (volume : Measure OSFourSpace)) (⟨e,he⟩ : R.Chord)).ae
      (show ∀ᵐ x : OSFourSpace,x≠0 from ae_iff.mpr (by simp))

variable {δ : Type} [Fintype δ] (T : OSFourSpace →ₗᵢ[ℝ] WilsonBallSpace δ)

theorem chord_int {L : ℝ} (hL : 0<L) :
    Integrable (fun z : Chords R => ∏ c,edge T L (z c)) (freeMeasure R) :=
  Integrable.fintype_prod fun _ => edge_int T hL

end UV.PairPlane.Diagonal
