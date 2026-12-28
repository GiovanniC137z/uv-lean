import UV.ZeroShellWave
import UV.ZeroShellPullback
import UV.ZeroMassPerturb

/-! Rotational invariance at the operator level. The Jacobi chart commutes with the rest rotations, and the prepared vector is fixed. These conditions give a scalar mass operator under the little group in every coupling. -/

noncomputable section
open MeasureTheory Filter Set UV.SectorPlane
open scoped Topology ComplexConjugate RealInnerProductSpace
namespace UV.MassShell

set_option maxHeartbeats 900000

open UV.InvariantMass
open scoped InnerProductSpace
variable {L m g : ℝ} {c : ℕ → ℂ}
  (hL : 0<L) (hc : HasSum (fun n => ‖c n‖^2) 1)

def prepared : Internal := (packet_mem hL hc).toLp _

theorem prepared_unit : ‖prepared hL hc‖=1 := by
  rw [prepared,Lp.norm_toLp,packet_norm hL hc,ENNReal.toReal_one]

theorem prepared_rot (R : Rot) : internal R (prepared hL hc) = prepared hL hc := by
  have he : ∀ᵐ k ∂total,prepared hL hc k=packet L c k := (packet_mem hL hc).coeFn_toLp
  apply Lp.ext
  filter_upwards [internal_eval R (prepared hL hc),he,
    (inside_law R).quasiMeasurePreserving.ae he] with k hk hx hy
  rw [hk,Function.comp_apply,hx,hy]
  simp only [packet,inside,singleWave,profile,Function.comp_apply,R.norm_map]

def Jacobi (J : RestChart) :=
  ∀ n (R : Rot) (x : Relative n), J n (R ∘ x) = R ∘ J n x

def independent : RestChart := fun _ => ContinuousLinearEquiv.refl _ _

theorem independent_chart : Jacobi independent := fun _ _ _ => rfl

theorem invariant_free {J : RestChart} (hJ : Jacobi J) (R : Rot) (m : ℝ) (k : Channels) :
    massSq J m (inside R k) = massSq J m k := by
  change restEnergy m (J k.1 (R ∘ k.2)) ^ 2 = _
  rw [hJ k.1 R k.2]
  simp only [massSq,restEnergy,Function.comp_apply,←map_sum,←map_neg,
    constituentEnergy,R.norm_map]

variable {J : RestChart} (hJ : Jacobi J) (hm : 0<m) (hg : 0≤g)
  {χ : Internal} (hχ : ∀ R : Rot,internal R χ = χ)

def interacting (J : RestChart) (hm : 0<m) (χ : Internal) (hg : 0≤g) :=
  (freeMass total J hm).coupled χ hg

theorem spin_charge (R : Rot) (x : Internal) (h : internal R χ = χ) :
    internal R (charge χ g x) = charge χ g (internal R x) := by
  have hh : ⟪χ,internal R x⟫_ℂ = ⟪χ,x⟫_ℂ := by
    have h' := (internal R).inner_map_map χ x
    rwa [h] at h'
  rw [charge,charge,map_smul,h,hh]

include hJ

theorem spin_free (R : Rot) {x y : Internal} (h : (freeMass total J hm).graph x y) :
    (freeMass total J hm).graph (internal R x) (internal R y) := by
  change ∀ᵐ k ∂total,y k = (massSq J m k:ℂ)*x k at h
  change ∀ᵐ k ∂total,internal R y k = (massSq J m k:ℂ)*internal R x k
  filter_upwards [internal_eval R x,internal_eval R y,
    (inside_law R).quasiMeasurePreserving.ae h] with k hx hy hk
  rw [hy,hx,Function.comp_apply,Function.comp_apply,hk,invariant_free hJ]

include hχ

theorem spin_graph (R : Rot) {x y : Internal} (h : (interacting J hm χ hg).graph x y) :
    (interacting J hm χ hg).graph (internal R x) (internal R y) := by
  change (freeMass total J hm).graph x (y-charge χ g x) at h
  have he := spin_free hJ hm R h
  rw [map_sub,spin_charge R x (hχ R)] at he
  exact he

theorem spin_resolvent (R : Rot) :
    Commute (interacting J hm χ hg).base (internal R).toContinuousLinearMap := by
  change _ * _ = _ * _
  apply ContinuousLinearMap.ext
  intro x
  exact (interacting J hm χ hg).base_unique
    (spin_graph hJ hm hg hχ R ((interacting J hm χ hg).at_base x))

end UV.MassShell