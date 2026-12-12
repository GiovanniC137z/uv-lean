import UV.SoftTorusPhotonGraph
import UV.EuclideanLatticeGaussianLimit

/-! The normalized grid measure for all independent photon chords. -/
noncomputable section
open MeasureTheory Real Set Filter UV.SectorPlane UV.EuclideanLattice
open scoped Classical Topology
namespace UV.HeatLinkMarks.HeatSewing
open Soft
variable {h t : ℕ} {V : Type} [DecidableEq V] [Fintype V]
variable {a m d : ℝ}
abbrev Chord (h : ℕ) := Fin h → K
abbrev Modes (h : ℕ) := Fin h → Index 4

def sample (d : ℝ) (z : Chord h) : Chord h := fun i => cellPoint d (z i)
def grid (d : ℝ) (j : Modes h) : Chord h := fun i => gridPoint d (j i)

theorem sample_limit (d : ℕ → ℝ) (hd : ∀ n,0<d n) (hmesh : Tendsto d atTop (𝓝 0))
    (z : Chord h) : Tendsto (fun n => sample (d n) z) atTop (𝓝 z) :=
  tendsto_pi_nhds.mpr fun _ => cell_point_tendsto d hd hmesh _

theorem sample_measurable (d : ℝ) : Measurable (sample (h:=h) d) :=
  measurable_pi_lambda _ fun i => (cell_point_measurable _).comp (measurable_pi_apply i)

private theorem cell_volume (hd : 0<d) (j : Index 4) :
    volume.real ((gridIndex d) ⁻¹' {j}) = d^4 := by
  let l := fun i => d*(j i:ℝ)
  let u := fun i => l i+d
  let box := univ.pi fun i => Ico (l i) (u i)
  have id : ((gridIndex d) ⁻¹' {j}) = WithLp.ofLp ⁻¹' box := by
    ext p
    change (fun i => ⌊p i/d⌋) = j ↔ ∀ i ∈ (univ : Set (Fin 4)), p i ∈ Ico (l i) (u i)
    simp only [funext_iff,Int.floor_eq_iff,mem_univ,true_implies,mem_Ico,le_div_iff₀ hd,div_lt_iff₀ hd]
    apply forall_congr'
    intro i
    dsimp [u,l]
    constructor <;> rintro ⟨h,l⟩ <;> constructor <;> linarith
  have hb : MeasurableSet box := MeasurableSet.univ_pi fun _ => measurableSet_Ico
  rw [id,Measure.real,(PiLp.volume_preserving_ofLp (Fin 4)).measure_preimage hb.nullMeasurableSet]
  rw [Real.volume_pi_Ico_toReal (a:=l) (b:=u) (fun i => le_add_of_nonneg_right hd.le)]
  simp [u]

theorem chord_grid_sum (hd : 0<d) (F : Chord h → ℂ) (hi : Integrable (fun z => F (sample d z))) :
    HasSum (fun j : Modes h => (d^4)^h • F (grid d j)) (∫ z,F (sample d z)) := by
  let id := fun z : Chord h => fun i => gridIndex d (z i)
  let cell := fun j : Modes h => id ⁻¹' {j}
  have hi' : Measurable id := by
    apply measurable_pi_lambda
    intro i
    apply measurable_pi_lambda
    intro j
    exact Int.measurable_floor.comp ((((PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) j).measurable.comp
      (measurable_pi_apply i)).div_const d))
  have hm (j : Modes h) : MeasurableSet (cell j) := (measurableSet_singleton j).preimage hi'
  have hdj : Pairwise (fun i j => Disjoint (cell i) (cell j)) :=
    fun _ _ ne => disjoint_left.mpr (fun _ h h' => ne (h.symm.trans h'))
  have cover : ⋃ j : Modes h, cell j = univ := eq_univ_of_forall fun p => mem_iUnion.mpr ⟨id p,rfl⟩
  have vol (j : Modes h) : volume.real (cell j) = (d^4)^h := by
    have he : cell j = univ.pi (fun i => gridIndex d ⁻¹' {j i}) := by
      ext z
      change id z=j ↔ ∀ i∈(univ : Set (Fin h)),gridIndex d (z i)=j i
      simp [id,funext_iff]
    rw [he,Measure.real,volume_pi,Measure.pi_pi,ENNReal.toReal_prod]
    change (∏ i,volume.real ((gridIndex d) ⁻¹' {j i})) = _
    simp only [cell_volume hd,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  have H := hasSum_integral_iUnion hm hdj hi.integrableOn
  rw [cover,setIntegral_univ] at H
  apply H.congr_fun
  intro j
  symm
  calc
    _ = ∫ _z in cell j,F (grid d j) := by
      apply setIntegral_congr_fun (hm j)
      intro z hz
      change F (grid d (id z)) = _
      rw [show id z=j from hz]
    _ = _ := by rw [setIntegral_const,vol]

def env (a : ℝ) (z : Chord h) := ∏ i,exp (-(2*a*‖z i‖))

theorem env_int (h : ℕ) (ha : 0<a) : Integrable (env (h:=h) a) :=
  Integrable.fintype_prod (fun _ : Fin h => (continuum_soft_edge_budgets ha).2.2.2)

theorem env_sample (ha : 0<a) (hd : 0<d) (hu : d ≤ 1) (z : Chord h) :
    env a (sample d z) ≤ exp (10*a)^h * env a z := by
  calc
    _ ≤ ∏ i,exp (10*a)*exp (-(2*a*‖z i‖)) := by
      apply Finset.prod_le_prod (fun _ _ => (exp_pos _).le)
      intro i _
      rw [←exp_add,exp_le_exp]
      have h1 := (cell_point_distance hd (z i)).trans (mul_le_mul_of_nonneg_left hu (by positivity))
      norm_num at h1
      have H := (norm_le_norm_sub_add (z i) (sample d z i)).trans (add_le_add_right h1 _)
      nlinarith only [mul_le_mul_of_nonneg_left H ha.le]
    _ = _ := by simp [Finset.prod_mul_distrib,env]

end UV.HeatLinkMarks.HeatSewing
