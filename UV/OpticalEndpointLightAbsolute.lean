import UV.OpticalEndpointLightIntersection

/-! Modulus on the remaining coordinates costs no extra magnetic energy. This step works on the full domain, independently of the size of the electric coupling. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.RadialLight

set_option maxHeartbeats 1300000

namespace Free
variable {V:Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
variable {Ω:Type} [MeasurableSpace Ω] {P:Measure Ω}
variable [IsProbabilityMeasure P] (F:Free V P) (D:Other P)


theorem same_size (x:F.graph D):
    ∀ᵐ w ∂P,‖mult D.W (F.J (F.A (F.fst D x))) w‖=‖F.snd D x w‖:=by
  rw [F.abs]
  filter_upwards [F.belongs D x,positive_at (F.J (F.fst D x))] with w a b
  simp only [a,mult,norm_mul,b,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _)]

def mag (x:F.graph D):F.graph D:=
  F.lift D (F.A (F.fst D x)) (((Lp.memLp (F.snd D x)).norm).mono'
    (mult_meas _ D.meas _).aestronglyMeasurable ((F.same_size D x).mono fun _ h=>h.le))

theorem mag_at (x:F.graph D):F.physical D (F.mag D x)=positive (F.physical D x):=
  F.abs (F.fst D x)

theorem mag_cost (x:F.graph D):‖F.mag D x‖≤‖x‖:=by
  have k:‖F.snd D (F.mag D x)‖=‖F.snd D x‖:=by
    apply equal_size
    filter_upwards [F.belongs D (F.mag D x),F.same_size D x] with w h a
    rw [h]
    exact a
  rw [←sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),F.cost,F.cost,k]
  exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) (F.price _) _) le_rfl

end Free

end UV.RadialLight
