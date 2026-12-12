import UV.RadFinishOccupation

/-! The exact comparison in the moving normal coordinate. Work with
raw kinetic sums and omit all Pauli-blocked slots from the pair operator.
Dropping the singly occupied slots defines an isometry in physical norm.
The difference of the two expectations is the *exact* blocked energy,
without an error from the normal or unbounded optical part. -/
noncomputable section
open Set Real Filter MeasureTheory
open scoped ComplexInnerProductSpace ComplexConjugate Topology ENNReal
namespace UV.RadFinish
open SectorPlane ThermalPair RevisionPairThreshold

variable {I N X : Type} [MeasurableSpace X] {μ : Measure X}
  {S : Slots I} {R : Normal N μ} {P : Hop S R} [DecidableEq I]

namespace Shift
variable (T : Shift P) (m : ℝ) (B : Block I)

omit [DecidableEq I] in
theorem zero_coord (x : B.rows N) (d : Finset I) (h : ¬B.allowed d) (n : N) :
    J S R m T.large x (d,n) = 0 := by
  rw [J,occupationDiagonal_apply, x.property d h n,mul_zero]

omit [DecidableEq I] in
theorem zero_wave (x : B.rows N) (d : Finset I) (h : ¬B.allowed d) :
    wave S R m T.large x d = 0 := by
  have hv : row (J S R m T.large x) d = 0 := by
    ext n
    exact T.zero_coord m B x d h n
  rw [wave,hv,map_zero]

theorem zero_slot (x : B.rows N) (y : Pair I N) (i : I) (h : i ∈ B.p ∨ i ∈ B.h) :
    T.slot m x y i = 0 := by
  unfold slot
  refine Eq.trans (tsum_congr ?_) (tsum_zero : (∑' _: Finset I, (0:ℂ))=0)
  intro d
  unfold entry
  apply integral_eq_zero_of_ae
  by_cases hd : i ∈ d
  · apply ae_of_all
    intro t
    simp [integrand,mark,hd]
  have hr : ¬B.allowed (toggle i d) := by
    rw [toggle_empty i d hd]
    intro he
    obtain ⟨h₁,h₂⟩ := he i (Finset.mem_insert_self ..)
    exact h.elim h₁ h₂
  have hw := T.zero_wave m B x _ hr
  have he : wave S R m T.large x (toggle i d) =ᵐ[μ] (0 : X → ℂ) := by
    rw [hw]
    exact Lp.coeFn_zero ..
  filter_upwards [he] with t ht
  simp [integrand,ht]

def unblocked (x y : B.rows N) : ℂ :=
  ∑' i, if i ∈ B.p ∨ i ∈ B.h then 0 else T.slot m x y i

theorem same_directed (x y : B.rows N) :
    T.unblocked m B x y = T.directed m x y := by
  apply tsum_congr
  intro i
  split_ifs with h
  · exact (T.zero_slot m B x y i h).symm
  · rfl

def kinetic (x : B.rows N) (z : Finset I × N) : ℝ :=
  (R.e z.2 + Block.rawEnergy S m (B.occupied z.1)) * ‖J S R m T.large x z‖^2

theorem kinetic_sum (x : B.rows N) :
    let u := J S R m T.large x
    HasSum (T.kinetic m B x)
      ((∑' z, free S R m z * ‖u z‖^2) + B.energy S m * ‖u‖^2) := by
  intro u
  apply (((T.physical_energy m x).1.hasSum).add ((sq_coords u).mul_left
    (B.energy S m))).congr_fun
  rintro ⟨d,n⟩
  by_cases hd : B.allowed d
  · simp only [kinetic,B.occupied_free S m d hd,free,u]
    ring
  · simp [kinetic,u,T.zero_coord m B x d hd n]

def physical (x : B.rows N) :=
  (∑' z, T.kinetic m B x z) + 2 * (T.unblocked m B x x).re

def block := (T.base m).compress (B.rows N)

theorem block_norm (x : B.rows N) : ‖(T.block m B).J x‖ = ‖(T.base m).J x‖ := rfl

theorem exact_difference (x : B.rows N) :
    T.physical m B x =
      (T.base m).energy x - T.L * ‖(T.base m).J x‖^2 + B.energy S m * ‖(T.base m).J x‖^2 := by
  unfold physical
  rw [(T.kinetic_sum m B x).tsum_eq,T.same_directed]
  change _ = (T.base m).energy x - T.L * ‖J S R m T.large x‖^2 +
    B.energy S m * ‖J S R m T.large x‖^2
  rw [(T.physical_energy m x).2]
  ring

theorem compression (x : B.rows N) :
    T.physical m B x =
      (T.block m B).energy x + (B.energy S m-T.L)*‖(T.block m B).J x‖^2 := by
  refine (T.exact_difference m B x).trans ?_
  change _ = ((T.base m).compress (B.rows N)).energy x +
    (B.energy S m-T.L)*‖(T.base m).J x‖^2
  rw [(T.base m).compressed_energy _ x]
  ring

/-- Vacuum specified by the eigen-equation and normalization for the full
unblocked form. The value E includes the artificial shift. -/
structure Ground where
  E : ℝ
  u : Pair I N
  norm : ‖(T.base m).J u‖ = 1
  energy : (T.base m).energy u = E
  lower : ∀ v, E*‖(T.base m).J v‖^2 ≤ (T.base m).energy v
  eigen : ∀ z, ⟪z,(T.base m).B u⟫ = (E:ℂ)*⟪(T.base m).J z,(T.base m).J u⟫

theorem ground_exists [Nonempty N] : Nonempty (T.Ground m) := by
  classical
  obtain ⟨n⟩ := ‹Nonempty N›
  let z : Finset I × N := (∅,n)
  have he : (T.base m).J (lp.single 2 z 1) ≠ 0 := by
    intro h
    have e := (T.base m).injective (h.trans (map_zero _).symm)
    have e' := congrArg (fun u : Pair I N => u z) e
    simp only [lp.single_apply,Pi.single_eq_same,lp.coeFn_zero,Pi.zero_apply,one_ne_zero] at e'
  obtain ⟨E,u,h₁,h₂,h₃,h₄⟩ := (T.base m).ground ⟨_,he⟩
  exact ⟨⟨E,u,h₁,h₂,h₃,h₄⟩⟩

namespace Ground
variable {T m} (G : T.Ground m)

def vac : (Block.empty (I:=I)).rows N :=
  ⟨G.u,fun _ h => (h (by simp [Block.allowed,Block.empty])).elim⟩

theorem vacuum :
    (Block.empty (I:=I)).charge = 0 ∧ Block.empty.momentum S = 0 ∧
    ‖(T.block m Block.empty).J G.vac‖ = 1 ∧
    T.physical m Block.empty G.vac = G.E-T.L := by
  refine ⟨by simp [Block.charge,Block.empty], by simp [Block.momentum,Block.empty], G.norm,?_⟩
  rw [T.exact_difference]
  simp [vac,G.energy,G.norm,Block.energy,Block.empty]

theorem energy_floor (x : B.rows N) :
    (G.E-T.L+B.energy S m)*‖(T.block m B).J x‖^2 ≤ T.physical m B x := by
  change (G.E-T.L+B.energy S m)*‖(T.base m).J x‖^2 ≤ T.physical m B x
  rw [T.exact_difference m B x]
  linarith [G.lower x]

end Ground
end Shift
end UV.RadFinish
