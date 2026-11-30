import UV.RealDegree
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Exact reciprocal cell volumes and a full-lattice Riemann limit with a
uniform Gaussian bound. The spatial application uses three Euclidean
coordinates of a fixed sector plane. -/
noncomputable section
namespace UV.EuclideanLattice
open MeasureTheory Filter Set Real
open scoped Topology

variable {n : ℕ}
abbrev Point (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev Index (n : ℕ) := Fin n → ℤ

def gridPoint (d : ℝ) (j : Index n) : Point n := WithLp.toLp 2 (fun i => d*(j i:ℝ))
def gridIndex (d : ℝ) (p : Point n) : Index n := fun i => ⌊p i/d⌋
def cellPoint (d : ℝ) (p : Point n) : Point n := gridPoint d (gridIndex d p)

private theorem index_measurable (d : ℝ) : Measurable (gridIndex (n:=n) d) := by
  apply measurable_pi_lambda
  intro i
  exact Int.measurable_floor.comp ((PiLp.continuous_apply 2 (fun _ : Fin n => ℝ) i).div_const d).measurable

theorem cell_point_measurable (d : ℝ) : Measurable (cellPoint (n:=n) d) :=
  (measurable_of_countable (gridPoint d)).comp (index_measurable d)

private theorem coord_bounds {d : ℝ} (hd : 0<d) (p : Point n) (i : Fin n) :
    0 ≤ p i - cellPoint d p i ∧ p i - cellPoint d p i ≤ d := by
  change 0 ≤ p i-d*(⌊p i/d⌋:ℝ) ∧ p i-d*(⌊p i/d⌋:ℝ) ≤ d
  have l := (le_div_iff₀ hd).mp (Int.floor_le (p i/d))
  have u := (div_lt_iff₀ hd).mp (Int.lt_floor_add_one (p i/d))
  constructor <;> linarith

theorem cell_point_distance {d : ℝ} (hd : 0<d) (p : Point n) :
    ‖p-cellPoint d p‖ ≤ (n+1:ℝ)*d := by
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [EuclideanSpace.norm_sq_eq]
  calc
    _ ≤ ∑ _ : Fin n, d^2 := Finset.sum_le_sum (fun i _ => by
      have h := coord_bounds hd p i
      change ‖p i-cellPoint d p i‖^2 ≤ _
      rw [Real.norm_of_nonneg h.1]
      exact pow_le_pow_left₀ h.1 h.2 2)
    _ = (n:ℝ)*d^2 := by simp
    _ ≤ _ := by nlinarith only [mul_nonneg (sq_nonneg ((n:ℝ))) (sq_nonneg d),
      mul_nonneg (Nat.cast_nonneg n) (sq_nonneg d),sq_nonneg d]

theorem cell_point_tendsto (d : ℕ→ℝ) (hd : ∀ j, 0<d j) (mesh : Tendsto d atTop (𝓝 0)) (p : Point n) :
    Tendsto (fun j => cellPoint (d j) p) atTop (𝓝 p) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have e := mesh.const_mul ((n:ℝ)+1)
  rw [mul_zero] at e
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds e
    (.of_forall fun _ => norm_nonneg _) (.of_forall fun j => by rw [norm_sub_rev]; exact cell_point_distance (hd j) p)

/-- Integrating the step samples assigns mass dⁿ to each lattice point,
including all cells crossing a coordinate boundary. -/
theorem grid_integral {d : ℝ} (hd : 0<d) (F : Point n→ℝ) (hi : Integrable (fun p => F (cellPoint d p))) :
    HasSum (fun j : Index n => d^n*F (gridPoint d j)) (∫ p, F (cellPoint d p)) := by
  let cell := fun j : Index n => (gridIndex d) ⁻¹' {j}
  have hm (j : Index n) : MeasurableSet (cell j) := (measurableSet_singleton j).preimage (index_measurable _)
  have hdj : Pairwise (fun i j => Disjoint (cell i) (cell j)) :=
    fun _ _ ne => disjoint_left.mpr (fun _ h h' => ne (h.symm.trans h'))
  have cover : ⋃ j : Index n, cell j = univ := eq_univ_of_forall fun p => mem_iUnion.mpr ⟨gridIndex d p,rfl⟩
  have volume_cell (j : Index n) : volume.real (cell j) = d^n := by
    let l := fun i => d*(j i:ℝ)
    let u := fun i => l i+d
    let box := univ.pi fun i => Ico (l i) (u i)
    have id : cell j = WithLp.ofLp ⁻¹' box := by
      ext p
      change (fun i => ⌊p i/d⌋) = j ↔ ∀ i ∈ (univ : Set (Fin n)), p i ∈ Ico (l i) (u i)
      simp only [funext_iff,Int.floor_eq_iff,mem_univ,true_implies,mem_Ico,le_div_iff₀ hd,div_lt_iff₀ hd]
      apply forall_congr'
      intro i
      dsimp [u,l]
      constructor <;> rintro ⟨h,l⟩ <;> constructor <;> linarith
    have hb : MeasurableSet box := MeasurableSet.univ_pi fun _ => measurableSet_Ico
    rw [id,Measure.real,(PiLp.volume_preserving_ofLp (Fin n)).measure_preimage hb.nullMeasurableSet]
    rw [Real.volume_pi_Ico_toReal (a:=l) (b:=u) (fun i => le_add_of_nonneg_right hd.le)]
    simp [u]
  have h := hasSum_integral_iUnion hm hdj hi.integrableOn
  rw [cover,setIntegral_univ] at h
  apply h.congr_fun
  intro j
  symm
  calc
    _ = ∫ _p in cell j, F (gridPoint d j) := by
      apply setIntegral_congr_fun (hm j)
      intro p hp
      change F (gridPoint d (gridIndex d p)) = _
      rw [show gridIndex d p = j from hp]
    _ = _ := by rw [setIntegral_const,smul_eq_mul,volume_cell]

/-- Unbounded reciprocal lattices, with arbitrary moving sample functions.
A common Gaussian estimate and local convergence along the actual cell
samples suffice. Both the summation and the limit are justified. -/
theorem gaussian_grid_limit {u C : ℝ} (hu : 0<u) (hC : 0≤C) (d : ℕ→ℝ) (hd : ∀ j, 0<d j)
    (mesh : Tendsto d atTop (𝓝 0)) (F : ℕ→Point n→ℝ) (f : Point n→ℝ)
    (meas : ∀ j, Measurable (F j))
    (cap : ∀ j p, |F j p|≤ C*exp (-(u*‖p‖^2)))
    (point : ∀ p, Tendsto (fun j => F j (cellPoint (d j) p)) atTop (𝓝 (f p))) :
    Tendsto (fun j => (d j)^n * ∑' k : Index n, F j (gridPoint (d j) k)) atTop (𝓝 (∫ p,f p)) := by
  let B := fun p : Point n => (C*exp (u*(n+1:ℝ)^2))*exp (-(u/2*‖p‖^2))
  have major : Integrable B := by
    have g := UV.integrable_real_degree_gaussian (μ := (volume : Measure (Point n))) (a:=u/2) (D:=0) (by positivity) le_rfl
    have g' : Integrable (fun p : Point n => exp (-(u/2*‖p‖^2))) := by
      simpa only [Real.rpow_zero,one_add_one_eq_two,mul_assoc,inv_mul_cancel_left₀ (by norm_num : (2:ℝ)≠0)]
        using g.const_mul (2:ℝ)⁻¹
    exact g'.const_mul _
  have low := mesh.eventually (Iio_mem_nhds (by norm_num : (0:ℝ)<1))
  have bound {j : ℕ} (hj : d j<1) (p : Point n) : |F j (cellPoint (d j) p)| ≤ B p := by
    let a := cellPoint (d j) p
    have dist : ‖p-a‖ ≤ n+1 := (cell_point_distance (hd j) _).trans
      (mul_le_of_le_one_right (by positivity) hj.le)
    have triangle : ‖p‖ ≤ ‖a‖+((n:ℝ)+1) := by
      have t' := norm_add_le (p-a) a
      rw [sub_add_cancel] at t'
      linarith
    have square := pow_le_pow_left₀ (norm_nonneg _) triangle 2
    have changeExp : -(u*‖a‖^2) ≤ u*((n:ℝ)+1)^2-(u/2)*‖p‖^2 := by
      nlinarith only [mul_le_mul_of_nonneg_left square hu.le,
        mul_nonneg hu.le (sq_nonneg (‖a‖-((n:ℝ)+1)))]
    calc |F j a| ≤ C*exp (-(u*‖a‖^2)) := cap j a
         _ ≤ C*exp (u*((n:ℝ)+1)^2-(u/2)*‖p‖^2) := mul_le_mul_of_nonneg_left (exp_le_exp.mpr changeExp) hC
         _ = B p := by dsimp [B]; rw [sub_eq_add_neg,exp_add,mul_assoc]
  have sm (j : ℕ) : Measurable (fun p => F j (cellPoint (d j) p)) := (meas j).comp (cell_point_measurable _)
  have lim := tendsto_integral_filter_of_dominated_convergence B
    (.of_forall fun j => (sm j).aestronglyMeasurable)
    (low.mono fun j hj => ae_of_all _ (bound hj)) major (ae_of_all _ point)
  apply lim.congr'
  filter_upwards [low] with j hj
  have fi := major.mono' (sm j).aestronglyMeasurable (ae_of_all _ (bound hj))
  have eq := (grid_integral (hd j) (F j) fi).tsum_eq
  rw [←eq,tsum_mul_left]

end UV.EuclideanLattice
