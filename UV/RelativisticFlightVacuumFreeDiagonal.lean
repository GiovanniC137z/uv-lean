import UV.RelativisticFlightVacuumFock

/-! The free jump form has no off-diagonal entries in the full signed occupation and photon basis. The statement holds before any radial integration. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal Classical
namespace UV.WilsonForm.FlightVacuum

set_option maxHeartbeats 1300000

open Band UV.ThermalPair UV.ThermalPair.Smeared UV.ThermalPair.Occupation
open UV.OpticalMoment UV.MovingGauss UV.SectorPlane UV.SlabPhoton
open UV.OpticalMoment.Model UV.OpticalMoment.SlabOrder
variable {cal:Bool} (M:Model cal)
variable {n:ℕ} (u:SpinFrame n)

theorem uncharged (s:Residual n) (r:ℝ) (z:Spatial) {a:fibres n} {i:Signed n} (p:removal s a i)
    (c:ℂ):displacementOp M u s 0 r z (Finsupp.single a c)=
      (c*Occupation.sign i s.2*(1-M.placeWave i.mode.2 z)) • orbital M u (i.mode,a.2):=by
  rw [op_one M u s 0 r z p,carried_free,mul_smul (c*Occupation.sign i s.2),sub_smul,one_smul]

theorem off_diagonal (h:unitFrame u) (s:Residual n) (r:ℝ) {a b:fibres n} (q:a≠b) (c f:ℂ):
    slot M u s 0 all r (Finsupp.single a c) (Finsupp.single b f)=0:=by
  have v (z:Spatial):overlap M u s 0 r z (Finsupp.single a c) (Finsupp.single b f)=0:=by
    rw [overlap]
    by_cases i:∃ i,removal s a i
    · by_cases k:∃ j,removal s b j
      · rw [uncharged M u s r z i.choose_spec,uncharged M u s r z k.choose_spec,
          inner_smul_left,inner_smul_right,
          (orbital_on M u h).2 (fun e=>q (same_input i.choose_spec k.choose_spec e)),mul_zero,mul_zero]
      rw [op_off M u s 0 r z k,inner_zero_right]
    rw [op_off M u s 0 r z i,inner_zero_left]
  simp only [slot,element,v,mul_zero,integral_zero]

theorem unit_slot (h:unitFrame u) (s:Residual n) (r:ℝ) (a:fibres n) (c:ℂ):
    (slot M u s 0 all r (Finsupp.single a c) (Finsupp.single a c)).re=
    ‖c‖^2*(slot M u s 0 all r (basisTest a) (basisTest a)).re:=by
  have g: Finsupp.single a c=c • basisTest a:=by simp [basisTest,Finsupp.smul_single]
  have b:=(slot_fibre M u s 0 all h).pair r
  rw [g,b.scale,b.right_smul,←mul_assoc,Complex.conj_mul',←Complex.ofReal_pow,
    Complex.re_ofReal_mul]

end UV.WilsonForm.FlightVacuum
