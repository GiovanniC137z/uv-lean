import UV.NeutralTipRadialGrid
import Mathlib.Topology.ContinuousMap.Compact

/-! Polygonal interpolation on the closed unit time interval, including
both endpoints. Bounds use only the edges of a refinement. -/
noncomputable section
namespace UV.OpticalPairVolume
open Set Filter Real
open scoped Topology

private def hat (z : ℝ) := max 0 (1-|z|)

/-- Piecewise linear interpolation of a grid of 2^n intervals. -/
def neutralGridPolygon (n : ℕ) (p : NeutralGrid) : C(unitInterval,ℝ) where
  toFun t := ∑ i ∈ Finset.range (2^n+1),p i*hat ((2:ℝ)^n*(t:ℝ)-i)
  continuous_toFun := by unfold hat; fun_prop

theorem neutral_polygon_continuous (n : ℕ) : Continuous (neutralGridPolygon n) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun y : NeutralGrid × unitInterval => ∑ i ∈ Finset.range (2^n+1),
    y.1 i*hat ((2:ℝ)^n*(y.2:ℝ)-i))
  unfold hat
  fun_prop

private theorem cell_formula (n : ℕ) (p : NeutralGrid) (t : unitInterval) {k : ℕ}
    (hk : k<2^n) {b : ℝ} (hb : b∈Icc (0:ℝ) 1) (eqn : (2:ℝ)^n*(t:ℝ)=k+b) :
    neutralGridPolygon n p t=(1-b)*p k+b*p (k+1) := by
  let term := fun i : ℕ => p i*hat ((2:ℝ)^n*(t:ℝ)-i)
  have sub : ({k,k+1} : Finset ℕ)⊆Finset.range (2^n+1) := by
    intro i hi
    simp only [Finset.mem_insert,Finset.mem_singleton] at hi
    apply Finset.mem_range.mpr
    omega
  have rest (i : ℕ) (_ : i∈Finset.range (2^n+1)) (hi : i∉({k,k+1}:Finset ℕ)) : term i=0 := by
    suffices h : 1≤|((2:ℝ)^n*(t:ℝ)-i)| by
      simp [term,hat,max_eq_left (by linarith : 1-|((2:ℝ)^n*(t:ℝ)-i)|≤0)]
    rw [eqn]
    simp only [Finset.mem_insert,Finset.mem_singleton] at hi
    rcases lt_or_ge i k with h|h
    · have e : (i:ℝ)+1≤k := by exact_mod_cast (show i+1≤k by omega)
      exact (show 1≤(k:ℝ)+b-i by linarith [hb.1]).trans (le_abs_self _)
    · have e : (k:ℝ)+2 ≤ i := by exact_mod_cast (show k+2 ≤ i by omega)
      exact (show 1≤-((k:ℝ)+b-i) by linarith [hb.2]).trans (neg_le_abs _)
  change (∑ i ∈ Finset.range (2^n+1),term i)=_
  rw [←Finset.sum_subset sub rest]
  simp only [Finset.sum_insert (show k∉({k+1}:Finset ℕ) by simp),Finset.sum_singleton,term,eqn,
    Nat.cast_add,Nat.cast_one,hat]
  rw [show (k:ℝ)+b-k=b by ring,show (k:ℝ)+b-(k+1)=b-1 by ring,
    abs_of_nonneg hb.1,abs_of_nonpos (by linarith [hb.2] : b-1≤0),
    max_eq_right (by linarith [hb.2] : 0≤1-b),max_eq_right (by linarith [hb.1] : 0≤1- -(b-1))]
  ring

private theorem locate_cell (n : ℕ) (t : unitInterval) :
    ∃ k : ℕ, k<2^n ∧ ∃ b : ℝ, b∈Icc (0:ℝ) 1 ∧ (2:ℝ)^n*(t:ℝ)=k+b := by
  let y := (2:ℝ)^n*(t:ℝ)
  have pos : 0<(2:ℕ)^n := by positivity
  have yn : 0≤y := mul_nonneg (by positivity) t.property.1
  have hi : y≤(2:ℝ)^n := mul_le_of_le_one_right (by positivity) t.property.2
  rcases hi.eq_or_lt with e|e
  · refine ⟨2^n-1,by omega,1,⟨zero_le_one,le_rfl⟩,?_⟩
    change y=_
    rw [e,Nat.cast_sub (by omega)]
    push_cast
    ring
  · have hk : ⌊y⌋₊<2^n := by exact_mod_cast ((Nat.floor_le yn).trans_lt e)
    refine ⟨_,hk,y-⌊y⌋₊,⟨sub_nonneg.mpr (Nat.floor_le yn),by linarith [Nat.lt_floor_add_one y]⟩,?_⟩
    change y=_
    ring

theorem neutral_polygon_bounds (n : ℕ) (p : NeutralGrid) {a b : ℝ}
    (bound : ∀ i : ℕ,i≤2^n → p i∈Icc a b) (s : unitInterval) :
    neutralGridPolygon n p s∈Icc a b := by
  obtain ⟨k,hk,u,hu,e⟩ := locate_cell n s
  rw [cell_formula n p s hk hu e]
  have left := bound k hk.le
  have right := bound (k+1) hk
  exact ⟨by nlinarith only [mul_nonneg (sub_nonneg.mpr hu.2) (sub_nonneg.mpr left.1),
    mul_nonneg hu.1 (sub_nonneg.mpr right.1)],by nlinarith only [mul_nonneg (sub_nonneg.mpr hu.2) (sub_nonneg.mpr left.2),mul_nonneg hu.1 (sub_nonneg.mpr right.2)]⟩

theorem neutral_polygon_node (n : ℕ) (p : NeutralGrid) (s : unitInterval) {i : ℕ}
    (hi : i≤2^n) (e : (2:ℝ)^n*(s:ℝ)=i) : neutralGridPolygon n p s=p i := by
  rcases hi.eq_or_lt with rfl|hi
  · have hpos : 0<(2:ℕ)^n := by positivity
    let k := 2^n-1
    have hk : k<2^n := by dsimp [k]; omega
    have next : k+1=2^n := by dsimp [k]; omega
    have v : (2:ℝ)^n*(s:ℝ)=(k:ℝ)+1 := by rw [e,←Nat.cast_one,←Nat.cast_add,next]
    rw [cell_formula n p s hk ⟨zero_le_one,le_rfl⟩ v,next]
    ring
  · rw [cell_formula n p s hi (b:=0) ⟨le_rfl,zero_le_one⟩ (by simpa using e)]
    ring

/-- Uniform error between adjacent polygonal refinements with a common
coarse grid. Only the new midpoints contribute. -/
theorem neutral_polygon_refine (n : ℕ) (p : NeutralGrid) {d : ℝ} (hd : 0≤d)
    (edges : ∀ i : ℕ,i<2^(n+1) → |p i-p (i+1)|≤d) :
    dist (neutralGridPolygon n (neutralGridEven p)) (neutralGridPolygon (n+1) p) ≤ d := by
  apply (ContinuousMap.dist_le hd).mpr
  intro t
  obtain ⟨k,hk,b,hb,e⟩ := locate_cell n t
  have hN : 2^(n+1)=2*(2:ℕ)^n := by rw [pow_succ,Nat.mul_comm]
  have h0 : 2*k<2^(n+1) := by rw [hN]; omega
  have h1 : 2*k+1<2^(n+1) := by rw [hN]; omega
  have e' : (2:ℝ)^(n+1)*(t:ℝ)=2*((k:ℝ)+b) := by rw [←e,pow_succ]; ring
  have edge0 := abs_le.mp (edges (2*k) h0)
  have edge1 := abs_le.mp (edges (2*k+1) h1)
  let A := p (2*k) - p (2*k+1) + (p (2*k+1+1)-p (2*k+1))
  have a : |A|≤2*d := abs_le.mpr ⟨by dsimp [A]; linarith,by dsimp [A]; linarith⟩
  rw [Real.dist_eq,cell_formula n _ t hk hb e]
  simp only [neutralGridEven,show 2*(k+1)=2*k+1+1 by omega]
  by_cases h : b≤1/2
  · rw [cell_formula (n+1) _ t h0 (b:=2*b) ⟨by linarith [hb.1],by linarith⟩ (by push_cast; linarith)]
    have eqn : (1-b)*p (2*k)+b*p (2*k+1+1)-((1-2*b)*p (2*k)+(2*b)*p (2*k+1))=b*A := by dsimp [A]; ring
    rw [eqn,abs_mul,abs_of_nonneg hb.1]
    exact (mul_le_mul_of_nonneg_left a hb.1).trans (by nlinarith only [mul_nonneg (show 0≤1-2*b by linarith) hd])
  · rw [cell_formula (n+1) _ t h1 (b:=2*b-1) ⟨by linarith,by linarith [hb.2]⟩ (by push_cast; linarith)]
    have eqn : (1-b)*p (2*k)+b*p (2*k+1+1)-((1-(2*b-1))*p (2*k+1)+(2*b-1)*p (2*k+1+1))=(1-b)*A := by dsimp [A]; ring
    rw [eqn,abs_mul,abs_of_nonneg (sub_nonneg.mpr hb.2)]
    exact (mul_le_mul_of_nonneg_left a (sub_nonneg.mpr hb.2)).trans
      (by nlinarith only [mul_nonneg (show 0≤2*b-1 by linarith) hd])

end UV.OpticalPairVolume
