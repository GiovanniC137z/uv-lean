import UV.ThermalPairGraph
import Mathlib.Geometry.Euclidean.Angle.Unoriented.CrossProduct

/-! The two curls on an external transverse magnetic two-point coefficient
supply two powers of the external spatial momentum. Every selected spin
entry and its Hermitian conjugate are controlled uniformly in the unit
direction; the labels may vary with the internal momenta. -/
noncomputable section
namespace UV.ThermalPair.Graph
open Classical Real UV.SectorPlane
open scoped RealInnerProductSpace

theorem spin_entry (u : UnitVector ChargeSpatialMomentum) (s t : Fin 2) :
    ‖spinPair u s t‖ ≤ sqrt 2 := by
  apply (Real.le_sqrt (norm_nonneg _) (by norm_num)).mpr
  rw [Complex.sq_norm,←unit_spin_pair_weight u]
  have a := Finset.single_le_sum (f := fun t => Complex.normSq (spinPair u s t))
    (fun j _ => Complex.normSq_nonneg _) (Finset.mem_univ t)
  exact a.trans (Finset.single_le_sum (f := fun j => ∑ t,Complex.normSq (spinPair u j t))
    (fun j _ => Finset.sum_nonneg fun t _ => Complex.normSq_nonneg _) (Finset.mem_univ s))

/-- Matrix entries for pair creation and its Hermitian conjugate. -/
def vertexEntry (adj : Bool) (u : UnitVector ChargeSpatialMomentum) (s t : Fin 2) : ℂ :=
  if adj then star (spinPair u s t) else spinPair u s t

private theorem vertex_bound (adj : Bool) (u : UnitVector ChargeSpatialMomentum) (s t : Fin 2) :
    ‖vertexEntry adj u s t‖≤sqrt 2 := by
  cases adj <;> simpa [vertexEntry] using spin_entry u s t

/-- A readout of the external curl along a unit current direction. -/
def externalCurl (r : ℝ) (q : ChargeSpatialMomentum) (ε a : UnitVector ChargeSpatialMomentum) : ℝ :=
  exp (-r*‖q‖)*⟪a.val,(WithLp.toLp 2 (crossProduct (WithLp.ofLp q) (WithLp.ofLp ε.val)) : ChargeSpatialMomentum)⟫

theorem externalCurl_bound {r : ℝ} (hr : 0≤r) (q : ChargeSpatialMomentum)
    (ε a : UnitVector ChargeSpatialMomentum) (hε : ⟪q,ε.val⟫=0) :
    |externalCurl r q ε a| ≤ ‖q‖ := by
  let v : ChargeSpatialMomentum := WithLp.toLp 2 (crossProduct (WithLp.ofLp q) (WithLp.ofLp ε.val))
  have size : ‖v‖=‖q‖ := by
    dsimp only [v]
    rw [InnerProductGeometry.norm_ofLp_crossProduct,
      (InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two q ε.val).mp hε,Real.sin_pi_div_two,ε.property,mul_one,mul_one]
  have proj : |⟪a.val,v⟫|≤‖q‖ := (abs_real_inner_le_norm _ _).trans_eq (by rw [a.property,one_mul,size])
  rw [externalCurl,abs_mul,abs_of_pos (exp_pos _)]
  exact (mul_le_of_le_one_left (abs_nonneg _) (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hr) (norm_nonneg _)))).trans proj

variable {V E A : Type*} [Fintype V] [Fintype E] [Fintype A] [DecidableEq E]

/-- A fixed spin contraction with both external magnetic curls. Absolute
summability and the O(|q|²) bound hold jointly on the full Matsubara and
spatial lattices at fixed positive scales. Two transverse polarizations
may be chosen independently. -/
theorem proper_two_point (G : MomentumNetwork V E) (T : Finset E) (b : V→Transfer) {N : V→ℕ}
    (L : (MomentumNetwork.Chords T→Transfer)→(v : V)→Cycle (N v))
    (U : (MomentumNetwork.Chords T→Transfer) × (V→Transfer) → A → UnitVector ChargeSpatialMomentum)
    (s j : A→Fin 2) (adj : A→Bool) (q : ChargeSpatialMomentum)
    (ε ε' a a' : UnitVector ChargeSpatialMomentum) (he : ⟪q,ε.val⟫=0) (he' : ⟪q,ε'.val⟫=0)
    {t d r u m : ℝ} (ht : 0<t) (hd : 0<d) (hr : 0<r) (hu : 0<u) (hm : 0<m) :
    let F := amplitude G T b L t d r u m
    let P := fun z => ((externalCurl r q ε a*externalCurl r q ε' a':ℝ):ℂ)*
      (∏ i,vertexEntry (adj i) (U z i) (s i) (j i))*F z
    Summable (fun z => ‖P z‖) ∧ (∑' z,‖P z‖) ≤ ‖q‖^2*(sqrt 2)^Fintype.card A*
      ((∑' y,magneticLine t d r y)^Fintype.card (MomentumNetwork.Chords T)*∏ v,cycleCost (N v) t d u m) := by
  intro F P
  have g := absolute G T b L ht hd hr hu hm
  let C := ‖q‖^2*(sqrt 2)^Fintype.card A
  have pos : 0≤C := by dsimp [C]; positivity
  have le (z) : ‖P z‖≤C*‖F z‖ := by
    dsimp only [P,C]
    simp only [norm_mul,norm_prod,Complex.norm_real,Real.norm_eq_abs]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    rw [sq]
    apply mul_le_mul (mul_le_mul (externalCurl_bound hr.le q ε a he) (externalCurl_bound hr.le q ε' a' he')
      (abs_nonneg _) (norm_nonneg _)) _ (Finset.prod_nonneg (fun _ _ => norm_nonneg _)) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    simpa using Finset.prod_le_prod (s := Finset.univ) (fun i _ => norm_nonneg (vertexEntry (adj i) (U z i) (s i) (j i)))
      (fun i _ => vertex_bound (adj i) (U z i) (s i) (j i))
  have maj := g.1.mul_left C
  have full := maj.of_nonneg_of_le (fun _ => norm_nonneg _) le
  refine ⟨full,(full.tsum_le_tsum le maj).trans ?_⟩
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left g.2 pos

end UV.ThermalPair.Graph
