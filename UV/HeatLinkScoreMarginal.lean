import UV.HeatLinkScoreBalance

/-! The indexed marginal can contain dormant coordinates. Relabeling preserves both the source displacement and the actual paired reading. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace RealInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.HeatBulk.Score

set_option maxHeartbeats 1300000

open UV.SlabPhoton
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
  {W : Ω → ℝ → ℝ} {L : Ω → ℝ}
variable {I : Type} [Fintype I] {X : Ω → I → ℝ} {V : (I → ℝ) → ℝ} {δ : ℝ} (u : I → ℝ)

theorem marginal (m : MeasurePreserving X μ (iid I)) (v : Continuous V) (b : ∃ C,∀ x,V x ≤ C)
    (w : ∀ x t, W x t = exp (V (X x+t • u)))
    (g : Regular μ W) (p : Integrable (fun x => pairing u (X x)) μ)
    (d : 0 ≤ δ) (h : ∀ x y, |V (x+y)+V (x-y)-2*V x| ≤ δ*power y) :
    Balance μ W (fun x => pairing u (X x)) (power u) δ := by
  let j := Fintype.equivFin I
  let T := relabel j.symm
  have ht : Continuous T := continuous_pi fun _ => continuous_apply _
  have he (x : I → ℝ) : T (relabel j x) = x := by ext i;simp [T,relabel]
  have hv : BoundedLog (V ∘ T) := ⟨v.comp ht,b.imp fun _ h x => h (T x)⟩
  have hr (x : Cube (Fintype.card I)) : power (T x) = quad x := j.sum_comp (fun i => x i^2)
  have hh : Curvature (V ∘ T) δ := by
    intro x z
    rw [←hr]
    exact h (T x) (T z)
  have hu : quad (relabel j u) = power u := by rw [←hr,he]
  have hp : (fun x => probe (relabel j u) ((relabel j ∘ X) x)) = fun x => pairing u (X x) :=
    funext fun x => j.symm.sum_comp (fun i => u i*X x i)
  have f (x) (t : ℝ) : W x t = exp ((V ∘ T) ((relabel j ∘ X) x+t • relabel j u)) := by
    change W x t = exp (V (T (relabel j (X x+t • u))))
    rw [he,w]
  rw [←hp,←hu]
  exact balance ((relabel_preserving j).comp m) hv (relabel j u) f g (hp.symm ▸ p) d hh


end UV.HeatBulk.Score
