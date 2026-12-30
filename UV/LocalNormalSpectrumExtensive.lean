import UV.LocalNormalSpectrumDomination

/-! The extensive bound for every positive exponential moment of the nonlinear depth cost, with constants uniform over regions. The exponent threshold enters only through sublinearity. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal SchwartzMap Classical
namespace UV.LocalNormal.Spectrum

set_option maxHeartbeats 1500000

open UV.SectorPlane UV.Conversion UV.Conversion.Cluster
open UV.MovingGauss UV.RootMagneticPhysicalFourier
local notation "S" => Spatial
local notation "R" => (Measure.restrict (volume : Measure ℝ) (Ioi 0))
variable {M t s : ℝ} {h : S → ℝ}
open UV.SlabPhoton UV.SlabPhoton.Vacuum UV.OpticalMoment.SlabOrder ProbabilityTheory
variable {I J : Type}
variable {G : Type} [NormedAddCommGroup G] [InnerProductSpace ℝ G]

variable {H : Packet h} {m : 0 < M} {b : HilbertBasis I ℝ G}
namespace Wave
variable (A : Wave H m b) (D : Region)

variable [Countable I]

theorem uniform (v : massive M h 0 0 = 1) (P : Depth) (d : P.δ < 3/5)
    {a : ℝ} (l : 0 < a) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (A : Wave H m b) (D : Region),
      Integrable (fun u => exp (a*A.Q D P u)) (white I) ∧
      1 ≤ (∫ u, exp (a*A.Q D P u) ∂white I) ∧
      log (∫ u, exp (a*A.Q D P u) ∂white I) ≤ K*D.V := by
  let ε := strength M h
  have p : 0 < ε := strength_pos m h
  obtain ⟨C,g,r⟩ := sublinear P d (div_pos p l)
  refine ⟨2*ε + a*C,by positivity,fun A D => ?_⟩
  let f := fun u => exp (a*A.Q D P u)
  let j := fun u => exp (ε*A.square D u)
  have h1 (u) : 1 ≤ f u := Real.one_le_exp (mul_nonneg l.le (A.Q_nonneg D P u))
  have h2 : ∀ᵐ u ∂white I, f u ≤ j u * exp (a*C*D.V) := by
    filter_upwards [A.Q_bound D P r] with u hu
    unfold f j
    rw [←exp_add]
    apply Real.exp_le_exp.mpr
    refine (mul_le_mul_of_nonneg_left hu.2 l.le).trans_eq ?_
    field_simp
  obtain ⟨ki,t,_⟩ := A.log_moment D v p.le (strength_small m h)
  have ii : Integrable (fun u => j u * exp (a*C*D.V)) (white I) := ki.mul_const _
  have k : Integrable f (white I) :=
    ii.mono' (measurable_const.mul (A.Q_meas D P)).exp.aestronglyMeasurable
      (h2.mono fun u hu => by rw [Real.norm_of_nonneg (zero_le_one.trans (h1 u))]; exact hu)
  have u : 1 ≤ ∫ x, f x ∂white I := by
    simpa using integral_mono (integrable_const 1) k h1
  refine ⟨k,u,?_⟩
  have h3 := Real.log_le_log (zero_lt_one.trans_le u) (integral_mono_ae k ii h2)
  have jp : 0 < ∫ x, j x ∂white I := by
    apply zero_lt_one.trans_le
    have h0 (x) : 1 ≤ j x := Real.one_le_exp (mul_nonneg p.le (integral_nonneg fun _ => sq_nonneg _))
    simpa using integral_mono (integrable_const 1) ki h0
  rw [integral_mul_const,log_mul jp.ne' (exp_ne_zero _),log_exp] at h3
  change log (∫ x, f x ∂white I) ≤ _
  change log (∫ x, j x ∂white I) ∈ _ at t
  linarith [t.2]
end Wave

end UV.LocalNormal.Spectrum
