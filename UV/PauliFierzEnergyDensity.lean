import UV.PauliFierzMultiply
import UV.PauliFierzPickReal

/-! The energy-weighted one-slot integral equals the squared field-energy form norm on the common core, with the factorial and all spectator coordinates. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.PauliFierz

set_option maxHeartbeats 1300000

def slotEnergy (f:Wave) (p:Place):=freq p.1*‖f (push p)‖^2

variable {f:Wave}
theorem slotEnergy_nn (f:Wave) (p:Place):0≤slotEnergy f p:=mul_nonneg (freq_nn _) (sq_nonneg _)

theorem slotEnergy_m (h:Test f):Measurable (slotEnergy f):=
  (freq_m.comp measurable_fst).mul ((h.1.comp push_m).norm.pow_const (2:ℕ))

theorem energy_sum (h:Test f) (x:Config):
    pick (slotEnergy f) x=‖diag (fun z=>√(E z)) f x‖^2:=by
  rw [diag,norm_mul,Complex.norm_real,Real.norm_of_nonneg (sqrt_nonneg _),mul_pow,
    sq_sqrt (E_nn _),E,total_pick]
  have a:=pick_linear (AddMonoidHom.mulRight (‖f x‖^2)) (fun p=>freq p.1) x
  change pick (fun p=>freq p.1) x*‖f x‖^2=pick (fun p=>freq p.1*‖f x‖^2) x at a
  rw [a]
  exact pick_congr fun p hp=>by rw [slotEnergy,push,h.2.1 hp]

theorem slotEnergy_int (h:Test f):Integrable (slotEnergy f) (photon.prod fock):=by
  refine ⟨(slotEnergy_m h).aestronglyMeasurable,?_⟩
  change (∫⁻ p,‖slotEnergy f p‖ₑ ∂photon.prod fock)<⊤
  simp_rw [←ofReal_norm_eq_enorm,Real.norm_of_nonneg (slotEnergy_nn ..)]
  rw [←pick_integral (slotEnergy_m h).ennreal_ofReal]
  simp_rw [←(fun x=>(pick_unsigned (slotEnergy_nn f) x).2),energy_sum h]
  rw [←ofReal_integral_eq_lintegral_ofReal (h.diag root_symbol).sq_int
    (.of_forall fun _=>sq_nonneg _)]
  exact ENNReal.ofReal_lt_top

theorem energy_integral (h:Test f):
    (∫ x,∫ k,slotEnergy f (k,x) ∂photon ∂fock)=‖root_symbol.action.op h.ket‖^2:=by
  rw [←integral_prod_symm _ (slotEnergy_int h),←(pick_positive (slotEnergy_m h)
    (slotEnergy_int h) (slotEnergy_nn f)).2,DualAction.apply]
  simp_rw [energy_sum h]
  exact (h.diag root_symbol).square.symm

end UV.PauliFierz
