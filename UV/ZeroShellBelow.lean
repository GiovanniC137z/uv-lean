import UV.ZeroMassFree
import UV.ZeroMassPerturb
import UV.InvariantMassBorn

/-! Every real spectral parameter below threshold, including positive parameters. Solve on the whole channel space by conjugating the graph with the scalar shift. -/

noncomputable section
open MeasureTheory Filter Set UV.SectorPlane
open scoped Topology ComplexConjugate RealInnerProductSpace
namespace UV.MassShell

set_option maxHeartbeats 900000

open UV.InvariantMass
open scoped InnerProductSpace
variable {m ζ g : ℝ} (μ : Measure Channels) (J : RestChart) (hm : 0<m) (hz : ζ<4*m^2)
  (χ : State μ) (hg : 0≤g)

def below : Massive (State μ) (4*m^2-ζ) :=
  free μ ((mass_measurable J m).sub_const ζ) (sub_pos.mpr hz)
    (fun k => sub_le_sub_right (mass_gap J hm k) ζ)

theorem below_graph (x y : State μ) :
    (below μ J hm hz).graph x y ↔ (freeMass μ J hm).graph x (y+(ζ:ℂ) • x) := by
  change multiplication _ _ _ _ ↔ multiplication _ _ _ _
  unfold multiplication
  apply eventually_congr
  filter_upwards [Lp.coeFn_add y ((ζ:ℂ) • x),Lp.coeFn_smul (ζ:ℂ) x] with k h h'
  rw [h,Pi.add_apply,h',Pi.smul_apply,smul_eq_mul,Complex.ofReal_sub,sub_mul]
  exact eq_sub_iff_add_eq

theorem shift_graph (x y : State μ) :
    ((below μ J hm hz).coupled χ hg).graph x y ↔
    ((freeMass μ J hm).coupled χ hg).graph x (y+(ζ:ℂ) • x) := by
  change (below μ J hm hz).graph x (y-charge χ g x) ↔
    (freeMass μ J hm).graph x (y+(ζ:ℂ) • x-charge χ g x)
  rw [below_graph,sub_add_eq_add_sub]

theorem rank_resolvent (f x : State μ) :
    let B := below μ J hm hz
    let r := B.response χ (le_refl (0:ℝ))
    ((freeMass μ J hm).coupled χ hg).graph x (f+(ζ:ℂ) • x) ↔
      x = B.base f - (((g/(1+g*r):ℝ):ℂ)*⟪B.base χ,f⟫_ℂ) • B.base χ := by
  intro B r
  rw [←shift_graph μ J hm hz χ hg]
  have he : (B.coupled χ hg).base f =
      B.base f - (((g/(1+g*r):ℝ):ℂ)*⟪B.base χ,f⟫_ℂ) • B.base χ :=
    B.rank_inverse χ hg (le_refl (0:ℝ)) f
  rw [←he]
  exact ⟨fun h => ((B.coupled χ hg).base_unique h).symm,
    fun h => h.symm ▸ (B.coupled χ hg).at_base f⟩

theorem below_eval (f : State μ) :
    ∀ᵐ k ∂μ,(below μ J hm hz).base f k = freeFactor J m ζ k*f k := by
  have he := (below μ J hm hz).at_base f
  change multiplication μ (fun k => massSq J m k-ζ) _ _ at he
  filter_upwards [he] with k h
  have hn : ((massSq J m k:ℂ)-(ζ:ℂ)) ≠ 0 := by
    exact_mod_cast (sub_pos.mpr (hz.trans_le (mass_gap J hm k))).ne'
  rw [Complex.ofReal_sub] at h
  rw [freeFactor,h,inv_mul_cancel_left₀ hn]

end UV.MassShell