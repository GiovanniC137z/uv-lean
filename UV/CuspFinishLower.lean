import UV.CuspSelection
import UV.ThermalPairCubeSpectrum
import UV.ThermalPairInteractionReadout
import UV.ThermalPairForm

/-! A depth-independent constant in the form and trace comparison for the
actual magnetic interaction, retaining the whole fermion energy. -/
noncomputable section
namespace UV.ThermalPair.Smeared.Interaction.Cube
open Real Set MeasureTheory UV.SectorPlane
open scoped ComplexInnerProductSpace


def lattice {L : ℝ} (_ : 0<L) := 2*π/L

theorem lattice_pos {L : ℝ} (hL : 0<L) : 0<lattice hL :=
  div_pos (by positivity) hL

def magnetic {L κ : ℝ} (hL : 0<L) (hκ : 0<κ) (g : ℝ) (r : Depth) :
    domain (lattice hL) →ₗ[ℂ] MatterOccupation :=
  projectedInteraction (lattice_pos hL) (pow_pos hL 3) hκ r.2.1 g (position L) direction
    (standingMode (lattice_pos hL) L) (standing_modes_orthonormal (lattice_pos hL) hL)

/-- Parseval applied to the actual projected currents, combined with
the annihilation-row identity for the magnetic operator on its domain. -/
theorem magnetic_uniform_form {L κ : ℝ} (hL : 0<L) (hκ : 0<κ) :
    ∃ D : ℝ, 0<D ∧ ∀ (g : ℝ) (r : Depth) (x : domain (lattice hL)), ‖x.val‖=1 →
      -(∑' z, photonEnergy (lattice hL) z * ‖x.val z‖^2)/2-D*g^2/(r:ℝ)^3 ≤
        (⟪x.val,magnetic hL hκ g r x⟫).re := by
  let d := lattice hL
  have hd := lattice_pos hL
  let v := standingMode hd L
  have hv := standing_modes_orthonormal hd hL
  have hV := pow_pos hL 3
  obtain ⟨C,hC,h⟩ := projected_maxwell_fock_form v hv hd hV hκ
  let D := (measure L).real univ * C
  have D0 : 0≤D := mul_nonneg measureReal_nonneg hC
  refine ⟨D+1,by positivity,?_⟩
  intro g r x hx
  have hr := r.2.1
  let J := fun j => projection d (L^3) κ r.val (position L) direction (v j)
  let M := projectedInteractionBound (μ := measure L) d (L^3) κ r.val
  have hM : 0≤M := projectedInteractionBound_nonnegative d (L^3) κ r.val
  have hj (j : MaxwellMode) : ‖J j‖≤M :=
    projection_norm hd hV (mul_pos hκ hr) _ (hv.norm_eq_one j)
  have fib (j : MaxwellMode) : Fiber (star (J j)) :=
    (projection_fibers hd hV (mul_pos hκ hr) (position_measurable L) direction_measurable (v j)).2
  have sum := (magnetic_expectation hd hr g J hM hj fib x).tsum_eq
  simp only [J,d,projection_apply hd hV (mul_pos hκ hr) (position_measurable L) direction_measurable] at sum
  have lower := (h r r.property x hx x.property (position L) direction
    (position_measurable L) direction_measurable g).2
  dsimp only at lower
  rw [←show (∑' j, _) = (⟪x.val,magnetic hL hκ g r x⟫).re from sum]
  have cost : g^2*(measure L).real univ*C/(r:ℝ)^3 ≤ (D+1)*g^2/(r:ℝ)^3 := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    dsimp [D]
    nlinarith [sq_nonneg g]
  linarith! only [lower,cost]

/-- A fixed free shift parametrizes the entire, depth-independent
operator domain. It need not be a resolvent point for the interacting operator. -/
abbrev liftVector (d m : ℝ) := physicalFreeResolvent d m (show (0:ℝ)<1 by norm_num)
abbrev liftDomain (d m : ℝ) := freeResolventToPhotonDomain d m (show (0:ℝ)<1 by norm_num)

def liftedAction {L κ : ℝ} (hL : 0<L) (hκ : 0<κ) (m g : ℝ) (r : Depth)
    (u : MatterOccupation) : MatterOccupation :=
  u-liftVector (lattice hL) m u+magnetic hL hκ g r (liftDomain (lattice hL) m u)

/-- The trace comparison needs the reference with the *entire* fermionic
energy. A weaker estimate with half the physical energy controls the rows. -/
def SharpComparison {L κ : ℝ} (hL : 0<L) (hκ : 0<κ) (m D : ℝ) : Prop :=
  ∀ (g : ℝ) (r : Depth) (u : MatterOccupation),
    let d := lattice hL
    let x := liftVector d m u
    let q := fun i => ‖⟪comparisonBasis i,x⟫‖^2*freeEnergy d m i
    let e := (⟪x,liftedAction hL hκ m g r u⟫).re
    ‖x‖=1 → Summable q ∧ (∑' i,q i)-D*g^2/(r:ℝ)^3 ≤ e ∧
      (∑' z, physicalFreeEnergy d m z * ‖x z‖^2)/2-D*g^2/(r:ℝ)^3 ≤ e

theorem magnetic_uniform_comparison {L κ : ℝ} (hL : 0<L) (hκ : 0<κ) (m : ℝ) :
    ∃ D : ℝ, 0<D ∧ SharpComparison hL hκ m D := by
  obtain ⟨D,hD,form⟩ := magnetic_uniform_form hL hκ
  refine ⟨D,hD,?_⟩
  intro g r u d x q e hx
  have f := form g r (liftDomain d m u) hx
  change -(∑' z,photonEnergy d z * ‖x z‖^2)/2-D*g^2/(r:ℝ)^3 ≤
    (⟪x,magnetic hL hκ g r (liftDomain d m u)⟫).re at f
  let P := fun z => physicalFreeEnergy d m z * ‖x z‖^2
  let G := fun z => photonEnergy d z * ‖x z‖^2
  have gs : Summable G := (liftDomain d m u).property
  have ps : Summable P ∧ (∑' z,P z)+1*‖x‖^2=(⟪x,u⟫).re :=
    shifted_diagonal_unshifted_form (physicalFreeEnergy d m) (physical_nonnegative d m) zero_lt_one u
  have rel (z : JointOccupation) : q (freeOccupationEquiv z) = P z - G z/2 := by
    dsimp only [q,P,G,physicalFreeEnergy]
    rw [comparison_basis_coordinate,reference_split]
    ring
  have qs : HasSum (q ∘ freeOccupationEquiv) ((∑' z,P z)-(∑' z,G z)/2) :=
    (ps.1.hasSum.sub (gs.hasSum.div_const 2)).congr_fun rel
  have qsum : HasSum q ((∑' z,P z)-(∑' z,G z)/2) := freeOccupationEquiv.hasSum_iff.mp qs
  have le : (∑' z,G z) ≤ ∑' z,P z := gs.tsum_le_tsum
    (fun z => mul_le_mul_of_nonneg_right (photon_le_physical d m z) (sq_nonneg _)) ps.1
  have ev : e = (∑' z,P z)+(⟪x,magnetic hL hκ g r (liftDomain d m u)⟫).re := by
    change (⟪x,u-x+magnetic hL hκ g r (liftDomain d m u)⟫).re=_
    rw [inner_add_right,inner_sub_right,inner_self_eq_norm_sq_to_K,
      Complex.add_re,Complex.sub_re,←ps.2]
    simp [hx]
  refine ⟨qsum.summable,?_,?_⟩
  · rw [qsum.tsum_eq,ev]
    linarith only [f]
  · rw [ev]
    linarith only [f,le]

end UV.ThermalPair.Smeared.Interaction.Cube
