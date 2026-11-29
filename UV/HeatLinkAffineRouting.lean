import UV.HeatLinkRoutedMoments

/-! Fixed external four-momenta plus integer linear combinations of
independent reciprocal modes on one locked Euclidean chart. -/

noncomputable section
open MeasureTheory Real Set
namespace UV.HeatLinkMarks

structure AffineMomentum (n : ℕ) where
  external : OSFourSpace
  coeff : Fin n → ℤ

def AffineMomentum.eval {n b} (a : AffineMomentum n) (p : Fin n → NormalReciprocalLattice b) :=
  a.external+∑ i, (a.coeff i:ℝ) • (p i:OSFourSpace)

def AffineMomentum.cost {n} (a : AffineMomentum n) := 1+‖a.external‖+∑ i, ‖(a.coeff i:ℝ)‖

theorem modeMoment_one_le {n b} (p : Fin n → NormalReciprocalLattice b) : 1≤modeMoment 1 p := by
  simpa only [modeMoment,pow_one,Finset.prod_const_one] using
    Finset.prod_le_prod (s := Finset.univ) (f := fun _ => (1:ℝ)) (g := fun i => 1+‖(p i:OSFourSpace)‖)
      (fun _ _ => zero_le_one) (fun i _ => le_add_of_nonneg_right (norm_nonneg _))

private theorem mode_le_moment {n b} (p : Fin n → NormalReciprocalLattice b) (i : Fin n) :
    ‖(p i:OSFourSpace)‖≤modeMoment 1 p := by
  let f := fun j => 1+‖(p j:OSFourSpace)‖
  have h₁ : 1 ≤ ∏ j∈Finset.univ.erase i, f j := by
    simpa using Finset.prod_le_prod (s := Finset.univ.erase i) (f := fun _ => (1:ℝ)) (g := f)
      (fun _ _ => zero_le_one) (fun j _ => le_add_of_nonneg_right (norm_nonneg _))
  simp only [modeMoment,pow_one]
  change _ ≤ ∏ j, f j
  rw [←Finset.mul_prod_erase _ f (Finset.mem_univ i)]
  apply le_trans _ (le_mul_of_one_le_right (show 0≤f i by dsimp [f]; positivity) h₁)
  dsimp [f]; linarith

theorem affine_bound {n b} (a : AffineMomentum n) (p : Fin n → NormalReciprocalLattice b) :
    1+‖a.eval p‖≤a.cost*modeMoment 1 p := by
  have hV := modeMoment_one_le p
  have hsum : ‖∑ i, (a.coeff i:ℝ) • (p i:OSFourSpace)‖ ≤
      (∑ i, ‖(a.coeff i:ℝ)‖)*modeMoment 1 p := by
    apply (norm_sum_le ..).trans
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i _
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (mode_le_moment p i) (norm_nonneg _)
  have h := (norm_add_le a.external _).trans (add_le_add_left hsum _)
  rw [AffineMomentum.cost,add_mul]
  exact (add_le_add_left h 1).trans (by linarith [le_mul_of_one_le_right (show 0≤1+‖a.external‖ by positivity) hV])

/-- Explicit affine incoming and endpoint transfer data suffice at each
anchor. Directions remain the original unit vectors of the routing. -/
theorem controlled_of_affine {G b} (R : Routing G b)
    (inc : Fin G.cycles → AffineMomentum G.photons)
    (transfer : (i : Fin G.cycles) → Fin (G.anchorOrder i+1) → AffineMomentum G.photons)
    (hi : ∀ i p, (R.anchor i p).incoming=(inc i).eval p)
    (ht : ∀ i p j, (R.anchor i p).transfers j=(transfer i j).eval p) : R.Controlled := by
  let C := fun i => (inc i).cost+∑ j, (transfer i j).cost
  have hpos {n} (v : AffineMomentum n) : 0≤v.cost := by unfold AffineMomentum.cost; positivity
  refine ⟨C,fun i => add_nonneg (hpos _) (Finset.sum_nonneg fun _ _ => hpos _),fun i p => ?_⟩
  unfold Vertex.transferSize
  simp_rw [hi,ht]
  dsimp only [C]
  rw [add_mul,Finset.sum_mul]
  apply add_le_add (affine_bound _ p)
  exact Finset.sum_le_sum (fun j _ => (le_add_of_nonneg_left zero_le_one).trans (affine_bound (transfer i j) p))

structure InternalLine (G : Shape) where
  photons : AffineMomentum G.photons
  charged : Fin G.cycles → ℤ

def InternalLine.eval {G b} (a : InternalLine G) (z : G.Modes b) :=
  a.photons.eval z.1+∑ i, (a.charged i:ℝ) • (z.2 i:OSFourSpace)

def InternalLine.cost {G} (a : InternalLine G) := a.photons.cost+(1+∑ i, ‖(a.charged i:ℝ)‖)

theorem internal_line_bound {G b} (a : InternalLine G) (z : G.Modes b) :
    1+‖a.eval z‖ ≤ a.cost*(modeMoment 1 z.1*modeMoment 1 z.2) := by
  let t : AffineMomentum G.cycles := ⟨0,a.charged⟩
  have hk := affine_bound t z.2
  simp only [t,AffineMomentum.eval,zero_add,AffineMomentum.cost,norm_zero,add_zero] at hk
  have hp := affine_bound a.photons z.1
  have hc : 0≤a.photons.cost := by unfold AffineMomentum.cost; positivity
  have hK : 0≤1+∑ i, ‖(a.charged i:ℝ)‖ := by positivity
  have h₁ := modeMoment_one_le z.1
  have h₂ := modeMoment_one_le z.2
  have hP := le_mul_of_one_le_right (mul_nonneg hc (modeMoment_pos 1 z.1).le) h₂
  have hQ := le_mul_of_one_le_left (mul_nonneg hK (modeMoment_pos 1 z.2).le) h₁
  have hh := norm_add_le (a.photons.eval z.1) (∑ i, (a.charged i:ℝ) • (z.2 i:OSFourSpace))
  dsimp only [InternalLine.eval,InternalLine.cost]
  nlinarith only [hP,hQ,hp,hk,hh]

end UV.HeatLinkMarks
