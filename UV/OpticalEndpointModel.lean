import UV.OpticalEndpointGapMinimum
import UV.OpticalEndpointLift
import UV.MovingIntervalFourier
import UV.ContinueOrderedTorusPhoton
import UV.ContinueOrderedTorusGaussian

/-! The model parameters and the actual path clock. One cubic box is a special case of three positive reciprocal spacings. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.SectorPlane UV.NeutralTipPair UV.MovingChargedDepth

abbrev Site := OrderedHopWinding
abbrev Photon := Site × ℝ
abbrev photonLaw : Measure Photon := Measure.count.prod volume

structure Model (cal : Bool := true) where
  E : Exponents cal
  m : ℝ
  g : ℝ
  T : ℝ
  κ : ℝ
  a : ℝ
  δ : Fin 3→ℝ
  d : ℝ
  hm : 0<m
  ht : 0<T
  hk : 0<κ
  ha : 0<a
  hd : 0<d
  gap : ∀ i,d≤δ i
  /-- Static flat connection in momentum units. Photons use the unshifted lattice. -/
  bias : Spatial := 0
  /-- Positive centrifugal coefficient used only in the exact moving transfer.
  For a conserved sector the specialization is j². -/
  barrier : {x:ℝ // 0<x} := ⟨1,zero_lt_one⟩

namespace Model
variable {cal : Bool} (M : Model cal)

abbrev Path := RadialHistory M.T
abbrev law := neutralContinuousRadialLaw M.ht
abbrev slab := (volume : Measure ℝ).restrict (Ioc 0 M.T)
def momentum (k : Site) := orderedTorusMomentum M.δ k
def charged (k : Site) := M.momentum k+M.bias
def placed (y : Spatial) : Model cal := {M with bias:=y}

theorem placed_zero (k : Site) : (M.placed 0).charged k=M.momentum k := add_zero _
theorem placed_momentum (y : Spatial) (k : Site) :
    (M.placed y).charged k=M.momentum k+y ∧ (M.placed y).momentum k=M.momentum k := ⟨rfl,rfl⟩
theorem placed_original : M.placed M.bias=M := rfl

def pulse (r : ℝ) := |r|^(M.E.α/2)
def width (r : ℝ) := M.a * |r|^M.E.γ
def aperture (p : M.Path) (t : ℝ) := M.width (p.val t)
def inside (p : M.Path) := ∀ t ∈ Icc (0:ℝ) M.T,p.val t≤1

def demand (p : M.Path) (t : ℝ) := M.E.rate (p.val t)
def B (p : M.Path) := neutralRadialOccupation M.E.rate p
def size (p : M.Path) := if cal then 1+M.B p else 1+M.B p+Gap.peak p^2

theorem B_nonneg (p : M.Path) : 0≤M.B p :=
  intervalIntegral.integral_nonneg M.ht.le fun _ _ => M.E.rate_nn _
theorem size_base (p : M.Path) : 1+M.B p≤M.size p := by
  unfold size
  split
  · exact le_rfl
  · exact le_add_of_nonneg_right (sq_nonneg _)
theorem size_B (p : M.Path) : M.B p≤M.size p :=
  (le_add_of_nonneg_left zero_le_one).trans (M.size_base p)
theorem size_one (p : M.Path) : 1≤M.size p :=
  (le_add_of_nonneg_right (M.B_nonneg p)).trans (M.size_base p)
theorem good : ∀ᵐ p ∂M.law, M.inside p := neutral_continuous_radial_wall M.ht
theorem spacings (i : Fin 3) : 0<M.δ i := M.hd.trans_le (M.gap i)
theorem freq_pos {k : Site} (h : k≠0) : 0<‖M.momentum k‖ :=
  M.hd.trans_le (ordered_torus_gap M.hd M.gap h)

theorem pulse_pos {r : ℝ} (h : 0<r) : 0<M.pulse r :=
  rpow_pos_of_pos (abs_pos.mpr h.ne') _
theorem width_pos {r : ℝ} (h : 0<r) : 0<M.width r :=
  mul_pos M.ha (rpow_pos_of_pos (abs_pos.mpr h.ne') _)
theorem width_nn (r : ℝ) : 0≤M.width r := mul_nonneg M.ha.le (rpow_nonneg (abs_nonneg _) _)
theorem width_meas : Measurable M.width := measurable_const.mul (continuous_abs.measurable.pow_const _)
theorem aperture_m (p : M.Path) : Measurable (M.aperture p) :=
  M.width_meas.comp p.val.continuous.measurable

theorem comparison {r : ℝ} (h : r∈Ioc (0:ℝ) 1) :
    (if cal then M.a*M.pulse r≤M.width r else M.width r=M.a*r) ∧ M.width r≤M.a ∧ M.pulse r≤1 := by
  unfold width pulse
  rw [abs_of_pos h.1]
  refine ⟨?_,
    mul_le_of_le_one_right M.ha.le (rpow_le_one h.1.le h.2 M.E.hg.le),
    rpow_le_one h.1.le h.2 (half_pos M.E.ha).le⟩
  cases cal with
  | true => exact mul_le_mul_of_nonneg_left (M.E.optical h.1 h.2) M.ha.le
  | false => simp [show M.E.γ=1 from M.E.close]

theorem demand_int (p : M.Path) : Integrable (M.demand p) M.slab :=
  ((M.E.rate_c p).integrableOn_Icc).mono_set Ioc_subset_Icc_self
theorem demand_m (p : M.Path) : Measurable (M.demand p) :=
  M.E.rate_m.comp p.val.continuous.measurable

theorem demand_total (p : M.Path) :
    (∫⁻ t, ENNReal.ofReal (M.demand p t) ∂M.slab) = ENNReal.ofReal (M.B p) := by
  rw [←ofReal_integral_eq_lintegral_ofReal (M.demand_int p)
    (ae_of_all _ fun _=>M.E.rate_nn _),B,neutralRadialOccupation,intervalIntegral.integral_of_le M.ht.le]
  rfl

theorem inverse_width {r : ℝ} (p : 0<r) :
    (M.width r)⁻¹≤M.a⁻¹*M.E.rate r := by
  rw [width,abs_of_pos p,mul_inv_rev,mul_comm _ (M.a⁻¹),M.E.rate_formula p,rpow_neg p.le M.E.γ]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left
    (add_nonneg (add_nonneg zero_le_one (rpow_nonneg p.le _)) (rpow_nonneg p.le _)))
      (inv_nonneg.mpr M.ha.le)

end Model

end UV.OpticalMoment
