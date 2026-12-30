import UV.LocalNormalSpectrumWave

/-! Integrating a jointly measurable sample against a real L² test function realizes the adjoint analysis vector on the same probability space. Test the identity against every measurable event. -/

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

theorem product_int (f : Samples D) :
    Integrable (fun z => f z.1 * A.X z) (D.μ.prod (white I)) :=
  ((Lp.memLp f).comp_fst (white I)).integrable_mul (A.joint D)

def probe (f : Samples D) (u : I → ℝ) := ∫ x, f x * A.X (x,u) ∂D.μ

def dualVector (p : Set (I → ℝ)) (hp : MeasurableSet p) :=
  ((noise b).comp A.lift).toContinuousLinearMap.adjoint
    (indicatorConstLp 2 hp (measure_ne_top (white I) p) (1:ℝ))

theorem event (p : Set (I → ℝ)) (hp : MeasurableSet p) (y : Space) :
    (∫ u in p, fieldVar b (A.lift y) u ∂white I) = ⟪y,A.dualVector p hp⟫_ℝ := by
  rw [dualVector,ContinuousLinearMap.adjoint_inner_right,real_inner_comm,L2.inner_indicatorConstLp_one]
  rfl

theorem sample_event (p : Set (I → ℝ)) (hp : MeasurableSet p) (x : S) :
    (∫ u in p, A.X (x,u) ∂white I) = ⟪state H m x,A.dualVector p hp⟫_ℝ :=
  (integral_congr_ae (ae_restrict_of_ae (A.version x).symm)).trans (event A p hp _)

theorem probe_event (f : Samples D) (p : Set (I → ℝ)) (hp : MeasurableSet p) :
    (∫ u in p, A.probe D f u ∂white I) =
    ∫ u in p, fieldVar b (A.lift ((analysis H m D).adjoint f)) u ∂white I := by
  have a : Integrable (Function.uncurry (fun (x:S) u => f x * A.X (x,u)))
      (D.μ.prod ((white I).restrict p)) := by
    have j := (A.product_int D f).restrict (s:=univ ×ˢ p)
    rw [←Measure.prod_restrict,Measure.restrict_univ] at j
    exact j
  unfold probe
  rw [←integral_integral_swap a,event A p hp,ContinuousLinearMap.adjoint_inner_left,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [analysis_ae H m D (A.dualVector p hp)] with x ex
  rw [integral_const_mul,sample_event A p hp,ex,RCLike.inner_apply,conj_trivial,mul_comm]

theorem probe_law (f : Samples D) :
    A.probe D f =ᵐ[white I] ⇑(fieldVar b (A.lift ((analysis H m D).adjoint f))) :=
  Integrable.ae_eq_of_forall_setIntegral_eq _ _ (A.product_int D f).integral_prod_right
    ((Lp.memLp _).integrable (by norm_num)) (fun p hp _ => A.probe_event D f p hp)

end Wave

end UV.LocalNormal.Spectrum
