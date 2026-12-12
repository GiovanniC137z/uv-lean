import UV.TrialMatrix
import UV.TrialBallChiu

/-! Assemble the symmetrized vertex from the two differentiated
matrix factors, with the arbitrary Fourier variation V kept explicit. -/
noncomputable section
open MeasureTheory Filter Set Metric
open scoped Topology Matrix.Norms.Operator RealInnerProductSpace
namespace UV.SectorPlane.Trial

def vertex {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
    (c : ℂ) (r : ℝ) (f : ℂ → ℂ) (γ : Slots A) (m : ℝ) (D P : Slots A) :=
  half (first c r f (lap D) (mixed P D)) (bare γ m D) +
    half (calcF c r f (lap D)) (slash γ P)

theorem vertex_first {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
    {c : ℂ} {r : ℝ} {f : ℂ → ℂ} (hr : 0 ≤ r) (hf : ∀ z ∈ sphere c r, ContinuousAt f z)
    (γ : Slots A) (m : ℝ) (D P : Slots A) (hu : regular c r (lap D)) :
    HasDerivAt (fun s => dressed c r f γ m (vary D P s)) (vertex c r f γ m D P) 0 := by
  simpa only [vary_zero,dressed,vertex] using
    half_deriv (profile_first hr hf D P hu) (bare_deriv D P γ m 0)

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ι → DiracMomentum}
  {c : ℂ} {r : ℝ} {f : ℂ → ℂ}

theorem half_scalar (m : ℝ) (X : Modes ι) (W : ι → ι → ℂ)
    (hx : ∀ i j b d, X (i,b) (j,d) = if b=d then W i j else 0)
    (i j : ι) (b d : Fin 4) :
    half X (bare (spin ι) m (free p)) (i,b) (j,d) =
      W i j / 2 * (freeDiracSymbol m (p i) b d + freeDiracSymbol m (p j) b d) := by
  simp only [half,Matrix.smul_apply,smul_eq_mul,Matrix.add_apply,Matrix.mul_apply,
    Fintype.sum_prod_type,bare_free,hx]
  simp [ite_mul,mul_ite]
  ring

theorem half_diagonal (w : ι → ℂ) (X : Modes ι) (i j : ι) (b d : Fin 4) :
    half (Matrix.diagonal fun k : Index ι => w k.1) X (i,b) (j,d) =
      (w i + w j)/2 * X (i,b) (j,d) := by
  simp only [half,Matrix.smul_apply,smul_eq_mul,Matrix.add_apply,Matrix.diagonal_mul,
    Matrix.mul_diagonal]
  ring

theorem free_action (a M m : ℝ) (hr : 0 ≤ r)
    (hd : ∀ i, freq p i ∈ ball c r) (hf : AnalyticOnNhd ℂ (profile a M) (closedBall c r))
    (i j : ι) (b d : Fin 4) :
    dressed c r (profile a M) (spin ι) m (free p) (i,b) (j,d) =
      if i=j then dressedDiracSymbol a M m (p i) b d else 0 := by
  rw [dressed,lap_free,diag_calc hr hd hf]
  unfold freq
  rw [half_diagonal (fun k => profile a M (‖p k‖^2:ℝ)),bare_free]
  by_cases h : i = j
  · subst j
    simp only [if_true,dressedDiracSymbol,Matrix.smul_apply,smul_eq_mul,
      profile_real a M (u := ‖p i‖^2) (by positivity)]
    ring
  · simp [h]

theorem evaluated_vertex (e m : ℝ) (ν : Fin 4) (V : Matrix ι ι ℂ)
    (hr : 0 ≤ r) (hd : ∀ i, freq p i ∈ ball c r) (hf : AnalyticOnNhd ℂ f (closedBall c r))
    (i j : ι) (b d : Fin 4) :
    vertex c r f (spin ι) m (free p) (insertion e (field ν V)) (i,b) (j,d) =
      (e:ℂ)*V i j * symbolVertex f m (p i) (p j) ν b d := by
  rw [vertex,lap_free,Matrix.add_apply,diag_calc hr hd hf]
  let W := fun i j => dslope f ((‖p i‖^2:ℝ):ℂ) ((‖p j‖^2:ℝ):ℂ) *
    ((e:ℂ) * ((p i ν:ℂ)+p j ν) * V i j)
  have hx : ∀ i j b d, first c r f (Matrix.diagonal (freq p))
      (mixed (insertion e (field ν V)) (free p)) (i,b) (j,d) =
      if b=d then W i j else 0 := by
    intro k l u v
    rw [diag_first hr hd hf,lap_mark]
    simp only [mul_ite,mul_zero,W,freq]
  rw [half_scalar _ _ W hx]
  unfold freq
  rw [half_diagonal (fun k => f (‖p k‖^2:ℝ)),slash_mark]
  simp only [symbolVertex,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,W]
  ring

theorem action_vertex (e m : ℝ) (ν : Fin 4) (V : Matrix ι ι ℂ)
    (hr : 0 ≤ r) (hd : ∀ i, freq p i ∈ ball c r) (hf : AnalyticOnNhd ℂ f (closedBall c r))
    (i j : ι) (b d : Fin 4) :
    HasDerivAt (fun s => dressed c r f (spin ι) m
      (vary (free p) (insertion e (field ν V)) s) (i,b) (j,d))
      ((e:ℂ)*V i j * symbolVertex f m (p i) (p j) ν b d) 0 := by
  have hu : regular c r (lap (free p)) := by rw [lap_free]; exact diag_regular hd
  have h := vertex_first hr (fun z hz => (hf z (sphere_subset_closedBall hz)).continuousAt)
    (spin ι) m (free p) (insertion e (field ν V)) hu
  rw [←evaluated_vertex e m ν V hr hd hf]
  exact (entry (i,b) (j,d)).hasFDerivAt.comp_hasDerivAt 0 h

end UV.SectorPlane.Trial
