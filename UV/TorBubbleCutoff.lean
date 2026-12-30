import UV.TorBubbleAllModes
import UV.TorBubbleVolume

/-! First remove the common finite Fourier-spin section at each mesh,
then send the mesh to zero. A single section supports both marks. -/
noncomputable section
open Matrix Filter Real MeasureTheory
open scoped Topology
namespace UV.SoftMass.Torus
open EuclideanLattice

theorem grid_injective {d : ℝ} (hd : 0<d) :
    Function.Injective (gridPoint (n:=4) d) := by
  intro k j h
  ext a
  have t := congrArg (fun x : DiracMomentum => x a) h
  change d*(k a:ℝ) = d*(j a:ℝ) at t
  exact_mod_cast mul_left_cancel₀ hd.ne' t

theorem grid_add (d : ℝ) (k q : Index 4) : gridPoint d (k+q) = gridPoint d k + gridPoint d q := by
  ext a
  simp [gridPoint,mul_add]

def linked (q : Index 4) (s : Finset (Index 4)) := s.filter fun a => a+q ∈ s

theorem linked_tendsto (q : Index 4) : Tendsto (linked q) atTop atTop := by
  apply tendsto_atTop.mpr
  intro a
  filter_upwards [eventually_ge_atTop (a ∪ a.image (fun k => k+q))] with s hs
  intro k hk
  exact Finset.mem_filter.mpr ⟨hs (Finset.mem_union_left _ hk),hs
    (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨k,hk,rfl⟩))⟩

def cutoff (L m e : ℝ) (i : Fin 4) (d : ℝ) (q : Index 4) (s : Finset (Index 4)) :=
  (d:ℂ)^4*sectionResponse (fun a : ↥s => gridPoint d a.val) L m e i (gridPoint d q)

theorem cutoff_eq {d : ℝ} (hd : 0<d) (L : ℝ) {m : ℝ} (hm : 0<m) (e : ℝ)
    (i : Fin 4) (q : Index 4) (s : Finset (Index 4)) :
    cutoff L m e i d q s =
      ((∑ a ∈ linked q s, d^4 * term L m e i (gridPoint d q) (gridPoint d a):ℝ):ℂ) := by
  let p := fun a : ↥s => gridPoint d a.val
  have hp : Function.Injective p := (grid_injective hd).comp Subtype.val_injective
  have e' (a : ↥s) : p a+gridPoint d q ∈ Finset.univ.image p ↔ a.val+q ∈ s := by
    dsimp [p]
    rw [←grid_add,Finset.mem_image]
    constructor
    · rintro ⟨b,_,h⟩
      exact (grid_injective hd h) ▸ b.property
    intro h
    exact ⟨⟨_,h⟩,Finset.mem_univ _,rfl⟩
  rw [cutoff,section_formula p hp L hm,linked,Finset.sum_filter]
  conv_rhs => rw [←Finset.sum_attach]
  rw [Complex.ofReal_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro a _
  simp only [e']
  split <;> simp [p]

theorem cutoff_limit {L m d : ℝ} (hL : 0<L) (hm : 0<m) (hd : 0<d)
    (e : ℝ) (i : Fin 4) (q : Index 4) :
    Tendsto (cutoff L m e i d q) atTop
      (𝓝 ((∑' a : Index 4, d^4*term L m e i (gridPoint d q) (gridPoint d a):ℝ):ℂ)) := by
  have h := (mesh_sum hL hm hd e i (gridPoint d q)).summable.hasSum
  simp_rw [show cutoff L m e i d q = _ from funext (cutoff_eq hd L hm e i q)]
  exact (h.comp (linked_tendsto q)).ofReal

theorem determinant_limit {L m : ℝ} (hL : 0<L) (hm : 0<m) (e : ℝ) (i : Fin 4)
    (Q : DiracMomentum) :
    Tendsto (fun d => limUnder atTop (cutoff L m e i d (gridIndex d Q)))
      (𝓝[>] 0) (𝓝 (∫ k,density L m e i Q k)) := by
  refine (volume_limit hL hm e i Q).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with d hd
  exact (cutoff_limit hL hm hd e i (gridIndex d Q)).limUnder_eq.symm

end UV.SoftMass.Torus
