import UV.CriticalWilsonSpin
import UV.CriticalWilsonCell

/-! Both Hilbert–Schmidt estimates on the very same real kernel as in the determinant. The spinor mass and cell volume are explicit. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.CriticalWilson

set_option maxHeartbeats 1300000

open UV.WilsonCharge UV.SectorPlane UV.HeatLinkMarks UV.RelativeSoft UV.CellSpectrum UV.BoundedHop
local notation "V" => OSFourSpace
local notation "Ix" => HalfIndex ⊕ HalfIndex
variable (D:ChordFrame) {σ:ℝ} (hs:0<σ) (F:UV.BoundedHop.Field) (m:ℝ)

def boxVolume := volume.real (ZSpan.fundamentalDomain D.basis)

theorem box_volume_pos : 0<boxVolume D:=by
  unfold boxVolume
  exact ENNReal.toReal_pos (ZSpan.measure_fundamentalDomain_ne_zero D.basis)
    (ZSpan.fundamentalDomain_isBounded D.basis).measure_lt_top.ne

include hs in
theorem spin_period (x:V) (e:ℝ):
    let g:=fun z=>phasedSpin (b:=D.basis) σ (fun k y=>chordPhase e F.A x ((k:V)+y)) z
    (∫⁻ y, ‖endpointSpin D.basis σ e F.A x y‖ₑ^2 ∂cellVolume D.basis)=
      ∫⁻ z, ‖g z‖ₑ^2 ∂cellVolume D.basis:=by
  intro g
  have mg:Measurable (fun z=>‖g z‖ₑ^2):=by
    have eq (z:V):g z=endpointSpin D.basis σ e F.A x (z+x):=by
      rw [endpointSpin,add_sub_cancel_right]
    simp_rw [eq,←spin_sum]
    refine Finset.measurable_sum _ fun i _=> Finset.measurable_sum _ fun j _=>?_
    exact ((endpoint_entry_measurable D.basis hs e F.ha i j).comp
      (measurable_const.prodMk (measurable_id.add_const x))).enorm.pow_const _
  apply cell_period D.basis _ mg _ x
  intro k z
  have eq:g ((k:V)+z)=g z:=by
    apply Eq.trans _ ((Equiv.addRight k).tsum_eq (fun l:NormalReciprocalLattice D.basis=>
      chordPhase e F.A x ((l:V)+z) • spinHS σ ((l:V)+z)))
    apply tsum_congr
    intro l
    simp [Equiv.addRight,add_assoc]
  rw [eq]

theorem total_sandwich :
    ∃ C c:ℝ, 0≤C ∧ 0<c ∧ ∀ {σ:ℝ}, 0<σ → σ≤1 → ∀ e (F:UV.BoundedHop.Field),
      let Z:=∫⁻ x, ∫⁻ y, ‖endpointSpin D.basis σ e F.A x y‖ₑ^2
        ∂cellVolume D.basis ∂cellVolume D.basis
      let W:=volume (ZSpan.fundamentalDomain D.basis)
      W*ENNReal.ofReal (liftDiagonal σ*(1-C*exp (-c/σ^2)))≤Z ∧
      Z≤W*ENNReal.ofReal (liftDiagonal σ*(1+C*exp (-c/σ^2))) :=by
  obtain ⟨A,a,hA,ha,L⟩:=wilson_lift_hs_lower D.basis
  obtain ⟨B,b,hB,hb,U⟩:=endpoint_hs_upper D.basis
  refine ⟨max A B,min a b,le_max_of_le_left hA,lt_min ha hb,?_⟩
  intro σ hs h1 e F Z W
  have p:0≤liftDiagonal σ:=by unfold liftDiagonal;positivity
  constructor
  · have h (x:V) : ENNReal.ofReal (liftDiagonal σ*(1-max A B*exp (-(min a b)/σ^2)))≤
        ∫⁻ y,‖endpointSpin D.basis σ e F.A x y‖ₑ^2 ∂cellVolume D.basis:=by
      rw [spin_period D hs F x e]
      refine le_trans (b:=ENNReal.ofReal (liftDiagonal σ-liftDiagonal σ*A*exp (-a/σ^2))) ?_ ?_
      · apply ENNReal.ofReal_le_ofReal
        rw [mul_sub,mul_one,←mul_assoc]
        gcongr <;> first | positivity | apply le_max_left | apply min_le_left
      rw [ENNReal.ofReal_sub _ (by positivity),tsub_le_iff_right]
      exact L σ hs h1 e F.A x
    refine le_trans ?_ (lintegral_mono (μ:=cellVolume D.basis) h)
    simp [cellVolume,W,mul_comm]
  apply (U σ hs h1 e F.A).trans
  dsimp [W]
  gcongr <;> first | positivity | apply le_max_right | apply min_le_right


end UV.CriticalWilson
