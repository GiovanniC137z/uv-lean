import UV.ZeroKuboSlice

/-! A midpoint comparison survives each integration of one coordinate.
The Gaussian domination justifies all passages to these marginals. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace UV.SlabPhoton

set_option maxHeartbeats 1500000

variable {n : ℕ} {f : Cube (n+1) → ℝ} (hf : Light f)

include hf
theorem marg_cont : Continuous (marg f) := by
  obtain ⟨C,hC,hb⟩ := hf.dom
  rw [continuous_iff_continuousAt]
  intro x
  refine continuousAt_of_dominated (F:=fun y t => f (splice (t,y))) (bound:=fun t => C*broad t)
    (.of_forall fun y => (slice_density hf y).cont.aestronglyMeasurable)
    (.of_forall fun y => ae_of_all _ fun t => ?_) (broad_int.const_mul _) ?_
  · rw [Real.norm_of_nonneg (hf.pos _).le]
    apply (hb _).trans
    rw [splice_wide,←mul_assoc]
    exact mul_le_of_le_one_right (mul_nonneg hC (Real.exp_pos _).le) (wide_le _)
  exact ae_of_all _ fun t => (hf.cont.comp ((splice_cont n).comp
    ((continuous_const (y:=t)).prodMk continuous_id))).continuousAt

theorem marg_light : Light (marg f) := by
  obtain ⟨C,hC,hb⟩ := hf.dom
  refine ⟨marg_cont hf,fun x => total_pos (slice_density hf x),
    C*(∫ t,broad t),mul_nonneg hC (integral_nonneg fun _ => (Real.exp_pos _).le),fun x => ?_⟩
  rw [←integral_const_mul,←integral_mul_const]
  apply integral_mono (slice_density hf x).int ((broad_int.const_mul C).mul_const (wide x))
  intro t
  dsimp only
  rw [mul_assoc,←splice_wide]
  exact hb _

theorem marg_integral : (∫ x,marg f x)=∫ x,f x := by
  have hp := splice_preserve n
  have hi : Integrable (fun p : ℝ × Cube n => f (splice p)) :=
    hp.integrable_comp_of_integrable (light_int hf)
  unfold marg
  rw [← integral_prod_symm _ hi]
  have he := integral_map hp.measurable.aemeasurable
    (hf.cont.aestronglyMeasurable (μ:=Measure.map splice (volume (α:=ℝ × Cube n))))
  rw [hp.map_eq] at he
  exact he.symm

omit hf
def midpoint {n : ℕ} (x y : Cube n) := fun i => (x i+y i)/2

theorem splice_mid (x y : Cube n) (r s : ℝ) :
    midpoint (splice (r,x)) (splice (s,y))=splice ((r+s)/2,midpoint x y) := by
  funext i
  refine Fin.cases ?_ (fun _ => ?_) i <;> simp [midpoint,splice]

theorem mass_empty (f : Cube 0 → ℝ) : (∫ x,f x)=f 0 := by
  have he : f=fun _ => f 0 := funext fun _ => congrArg f (Subsingleton.elim _ _)
  calc
    _ = ∫ _ : Cube 0,f 0 := congrArg (fun g : Cube 0 → ℝ => ∫ x,g x) he
    _ = f 0 := by
      have hh : (volume : Measure (Cube 0)) univ=1 :=
        Measure.pi_empty_univ (fun _ : Fin 0 => (volume : Measure ℝ))
      simp only [integral_const,measureReal_def,hh,ENNReal.toReal_one,one_smul]

theorem midpoint_cube {n : ℕ} {f g h : Cube n → ℝ} (hf : Light f) (hg : Light g)
    (hh : Light h) (hm : ∀ x y,f x*g y ≤ h (midpoint x y)^2) :
    (∫ x,f x)*(∫ x,g x)≤(∫ x,h x)^2 := by
  induction n with
  | zero =>
    rw [mass_empty,mass_empty,mass_empty]
    simpa only [show midpoint (0:Cube 0) 0=0 from Subsingleton.elim _ _] using hm 0 0
  | succ n ih =>
    rw [←marg_integral hf,←marg_integral hg,←marg_integral hh]
    apply ih (marg_light hf) (marg_light hg) (marg_light hh)
    intro x y
    exact midpoint_line (slice_density hf x) (slice_density hg y)
      (slice_density hh (midpoint x y)) fun r s => by simpa only [splice_mid] using hm (splice (r,x)) (splice (s,y))

end UV.SlabPhoton
