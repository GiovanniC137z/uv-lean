import UV.CriticalWilsonLipschitz
import UV.CriticalWilsonGain

/-! From a bound on the chord derivative to arbitrary power savings for the complete interacting source, with all L² open probes retained. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.CriticalWilson

set_option maxHeartbeats 1300000

open UV.WilsonCharge UV.SectorPlane UV.HeatLinkMarks UV.RelativeSoft UV.CellSpectrum UV.BoundedHop
local notation "V" => OSFourSpace
local notation "Ix" => HalfIndex ⊕ HalfIndex
open UV.ChargeGrowth
variable {D:ChordFrame} {m:ℝ} (hm:0<m)
open UV.FurtherCurvatureShell
variable (p:Point D) (e:ℝ) (u:V)

variable {Q S:ℝ} (g:Gradient p.σ p.F.A Q) (a:p.σ⁻¹≤S) (b:|e| * Q≤S)

include g a b in
theorem endpoint_move (k:Fin 4) (t:ℝ) (ht:|t|≤p.σ) (x y:SpinPoint):
    ‖(delta p e (step k t)).val x y‖ₑ ≤
      ENNReal.ofReal (slopePrice*S * |t|)*coat D.basis p.σ (y.1-x.1):=by
  have d:=p.hs
  have q:0<S:=(inv_pos.mpr d).trans_le a
  have l:=slope_price_pos
  let F (w:NormalReciprocalLattice D.basis) (z:V):=
    liftedEntry p.σ e p.F.A x.1 ((w:V)+(z-x.1)) x.2 y.2
  let z:=y.1+step k t
  have h:=((endpoint_entry_limit D.basis d e p.F.A x.1 z x.2 y.2).sub
    (endpoint_entry_limit D.basis d e p.F.A x.1 y.1 x.2 y.2))
  change ‖endpointSpin D.basis p.σ e p.F.A x.1 z (x.2,y.2)-
    endpointSpin D.basis p.σ e p.F.A x.1 y.1 (x.2,y.2)‖ₑ≤_
  rw [←h.tsum_eq,coat,←ENNReal.tsum_mul_left]
  apply enorm_tsum_le_tsum_enorm.trans
  apply ENNReal.tsum_le_tsum
  intro w
  rw [←ofReal_norm_eq_enorm,←ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  change ‖F w z-F w y.1‖≤_
  unfold F
  rw [show (w:V)+(z-x.1)=(w:V)+(y.1-x.1)+step k t by unfold z;abel]
  exact move_lift d x.2 y.2 g e a b p.ha x.1 _ k t ht

theorem gradient_shift (D:ChordFrame) (m:ℝ):
    ∃ A:ℝ,∀ (p:Point D) (e S Q:ℝ),Gradient p.σ p.F.A Q →
      p.σ⁻¹≤S → |e| * Q≤S → ShiftCost p e m (A*S/p.σ^3):=by
  obtain ⟨C,_,H⟩:=kernel_table D
  refine ⟨‖(m:ℂ)⁻¹‖*C*slopePrice,?_⟩
  intro p e S Q g a b i t ht
  have y:0<S:=(inv_pos.mpr p.hs).trans_le a
  have l:=slope_price_pos
  have h:=H p.hs p.h1 (delta p e (step i t)) (slopePrice*S * |t|) (by positivity)
    (endpoint_move p e g a b i t ht)
  rw [deltaTable,norm_smul]
  exact (mul_le_mul_of_nonneg_left h (norm_nonneg _)).trans_eq (by ring)

theorem open_window {l:ℕ} (v w:Fin l→SpinSpace D.basis) (n N:ℕ):
    ∃ C:ℝ,0≤C ∧ ∀ (p:Point D) (e S Q:ℝ),Gradient p.σ p.F.A Q →
      p.σ⁻¹≤S → |e| * Q≤S →
      ‖iteratedDeriv n (Point.source hm v w p) e‖ ≤
        C*p.bare m*(spend p.σ S)^N*p.scale^(Point.reach n):=by
  obtain ⟨A,H⟩:=gradient_shift D m
  obtain ⟨B,hB,U⟩:=save hm D A N
  obtain ⟨C,hC,Hv⟩:=Point.source_high hm v w n
  refine ⟨C*B,mul_nonneg hC hB,?_⟩
  intro p e S Q g a b
  have s:1≤S:=(one_le_inv₀ p.hs |>.mpr p.h1).trans a
  obtain ⟨q,hq,hu⟩:=U p e S s (H p e S Q g a b)
  apply (Hv p e q hq).trans
  have e0:=zero_le_one.trans p.scale_one
  have e1:0<p.bare m:=exp_pos _
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hu e1.le) hC)
      (pow_nonneg e0 (Point.reach n))).trans_eq (by ring)


end UV.CriticalWilson
