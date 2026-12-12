import UV.SpinorSpectralOrbit

noncomputable section
namespace UV.SpinorSpectral
open MeasureTheory Set Filter Real BoundedContinuousFunction UV.VariationFinish
open scoped Topology

def delta (k q : DiracMomentum) : SeqSpace :=
  ofNormedAddCommGroup (fun n : ℤ => if n = 0 then (w k q 0:ℂ) else 0)
    continuous_of_discreteTopology (w k q 0) (fun n => by
      dsimp only
      split
      · rw [Complex.norm_real,Real.norm_of_nonneg (w_pos _ _ _).le]
      exact (norm_zero.trans_le (w_pos _ _ _).le))

def coordinate (B A V : Morph) (v : SeqSpace) (t : ℝ) : ℂ :=
  pairHeat (heat B) (heat A) V t v 0

theorem coordinate_deriv (B A V : Morph) (v : SeqSpace) (t : ℝ) :
    HasDerivAt (coordinate B A V v) (-coordinate B A (B*V+V*A) v t) t := by
  have H := ((evalCLM ℝ (0:ℤ) (β:=ℂ)).hasFDerivAt.comp_hasDerivAt t
    ((pairHeat_deriv B A V t).clm_apply (hasDerivAt_const t v)))
  simpa [Function.comp_def,coordinate] using H

theorem coordinate_second (B A V : Morph) (v : SeqSpace) :
    deriv (deriv (coordinate B A V v)) 0 = (B*(B*V+V*A)+(B*V+V*A)*A) v 0 := by
  rw [show deriv (coordinate B A V v) = fun t => -coordinate B A (B*V+V*A) v t
    from funext fun t => (coordinate_deriv B A V v t).deriv]
  exact (coordinate_deriv B A (B*V+V*A) v 0).neg.deriv.trans (by simp [coordinate,pairHeat])

variable {k q : DiracMomentum} {F : DiracMomentum → ℝ}
def diagonal (H : BddAbove (range (fun n => ‖F (mode k q n)/w k q n‖))) : Morph :=
  shift 0 (ofNormedAddCommGroup (fun n => (↑(F (mode k q n)/w k q n) : ℂ))
    continuous_of_discreteTopology H.choose
    (fun n => by rw [Complex.norm_real]; exact H.choose_spec (mem_range_self n)))

theorem diagonal_apply (H : BddAbove (range (fun n => ‖F (mode k q n)/w k q n‖)))
    (v : SeqSpace) (n : ℤ) :
    diagonal H v n = (F (mode k q n):ℂ)/w k q n * v n := by
  change (↑(F (mode k q n)/w k q n):ℂ)*v (n+0) = _
  simp

theorem delta_apply (k q : DiracMomentum) (n : ℤ) :
    delta k q n = if n = 0 then (w k q 0:ℂ) else 0 := rfl

/-- Conjugate by the exact exponentials of the two cosine shifts.
The sign in the input exponential is positive. -/
theorem diagonal_second (H : BddAbove (range (fun n => ‖F (mode k q n)/w k q n‖))) (e : ℝ) :
    deriv (deriv (coordinate (plain e) (-lifted e k q) (diagonal H) (delta k q))) 0 =
      (e:ℂ)^2/2*((F (k+q):ℂ)+F (k-q)-2*F k) := by
  rw [coordinate_second]
  simp only [ContinuousLinearMap.mul_apply,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.neg_apply,plain_apply,diagonal_apply,lifted_apply,
    BoundedContinuousFunction.add_apply,BoundedContinuousFunction.neg_apply]
  norm_num [delta_apply]
  have h₀ := Complex.ofReal_ne_zero.mpr (w_pos k q 0).ne'
  have h₁ := Complex.ofReal_ne_zero.mpr (w_pos k q 1).ne'
  have h₂ := Complex.ofReal_ne_zero.mpr (w_pos k q (-1)).ne'
  simp only [mode,zero_smul,add_zero,one_smul,neg_smul,←sub_eq_add_neg]
  field_simp
  ring_nf
  simp [Complex.I_sq]
  ring

theorem Data.gauge {μ : Measure ℝ} [IsFiniteMeasure μ] {a : ℝ → ℝ} (D : Data μ a)
    {b : ℝ} (hb : 0<b) (c : ℝ) (k : DiracMomentum) (hq : q ≠ 0) (e : ℝ) :
    let F := symbol (weight μ a b) c
    deriv (deriv (coordinate (plain e) (-lifted e k q)
      (diagonal (D.orbit_bound hb c k hq)) (delta k q))) 0 =
      (e:ℂ)^2/2*((F (k+q):ℂ)+F (k-q)-2*F k) :=
  diagonal_second _ e

end UV.SpinorSpectral
