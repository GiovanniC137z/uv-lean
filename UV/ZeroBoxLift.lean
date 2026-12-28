import UV.ZeroBoxTransfer
import UV.ZeroBoxMajor

/-! Rounding all independent external transfers may hit an exceptional surface. Use the enlarged incidence system and estimate its auxiliary edges with the same cell displacement as the physical chords. -/

noncomputable section
open MeasureTheory Filter Set UV.SectorPlane UV.CommonSink
open scoped Topology
namespace UV.BoxLimit

set_option maxHeartbeats 1200000

local notation "V" => OSFourSpace

open UV.SectorPlane.CTPacketGraph
variable {E : Type} {n : ℕ} [Fintype E] [DecidableEq E]
  (G : CTPacketGraph E n) (R : WilsonIncidenceBasis G.Row)

def cell (d : ℝ) (x : G.Free R) : G.Free R :=
  (sample d ∘ x.1,sample d ∘ x.2)

omit [Fintype E] [DecidableEq E] in
theorem cell_meas (d : ℝ) : Measurable (cell G R d) :=
  (measurable_pi_lambda _ (fun i => (sample_meas d).comp
    ((measurable_pi_apply i).comp measurable_fst))).prodMk
      (measurable_pi_lambda _ (fun i => (sample_meas d).comp
        ((measurable_pi_apply i).comp measurable_snd)))

theorem cell_limit {d : ℕ → ℝ} (hd : ∀ n,0<d n) (ht : Tendsto d atTop (𝓝 0))
    (x : G.Free R) : Tendsto (fun i => cell G R (d i) x) atTop (𝓝 x) :=
  (sample_tendsto hd ht x.1).prodMk_nhds (sample_tendsto hd ht x.2)

theorem all_nonzero :
    ∀ᵐ x : G.Free R,∀ i,point (G.liftFlow R x i) ≠ 0 := by
  have he : ∀ᵐ x : G.Transfers,∀ i,point (x i) ≠ 0 := by
    apply ae_all_iff.mpr
    intro i
    obtain ⟨x,hx⟩ := has_spatial
    let A : G.Transfers →ₗ[ℝ] Spatial := spaceProjection.comp (LinearMap.proj i)
    have hn : A≠0 := fun ha => hx (show A (fun _ => x)=0 by rw [ha];rfl)
    exact affine_null A 0 (Or.inl hn)
  filter_upwards [generic_free G R,
    (MeasureTheory.Measure.quasiMeasurePreserving_fst (μ:=(volume : Measure G.Transfers))
      (ν:=(volume : Measure (Chart R)))).ae he] with x h₁ h₂
  exact fun i => Sum.rec h₁ h₂ i

variable (D : WilsonIncidenceBasis G.augmented.Row)

def freeMajor (v a B C : ℝ) (x : G.Free R) :=
  2*chartSum G.augmented.Row (enlarged v a C) B (G.liftFlow R x)

include D in
theorem free_integrable (v : ℝ) {a : ℝ} (ha : 0<a) (B C : ℝ) :
    Integrable (freeMajor G R v a B C) := by
  have h := G.pull_aug R D (major_int D v ha B C 0)
  simpa only [major,G.lift_balance] using h

def liftLine (i : G.Aug) : G.Free R →L[ℝ] V :=
  ((route D i).comp (LinearMap.prod (0 : G.Free R →ₗ[ℝ] (Fin n → V))
    (G.chart R D).symm.toLinearMap)).toContinuousLinearMap

theorem lift_eq (i : G.Aug) (x : G.Free R) :
    liftLine G R D i x = G.liftFlow R x i := by
  change D.flow 0 (G.toAug R D x) i = _
  rw [G.lift_balance]

theorem free_shift {d : ℝ} (hd : 0<d) (x : G.Free R) :
    ‖cell G R d x-x‖ ≤ 4*d := by
  rw [Prod.norm_def,Prod.fst_sub,Prod.snd_sub]
  exact max_le (sample_norm x.1 hd) (sample_norm x.2 hd)

end UV.BoxLimit