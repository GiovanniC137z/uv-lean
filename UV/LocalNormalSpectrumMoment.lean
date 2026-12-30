import UV.LocalNormalSpectrumQuadratic
import UV.LocalNormalSpectrumLimit

/-! The logarithmic formula holds for the continuum integral of the original spatial field. Finite coordinate exhaustions are used only to evaluate an integral of an already defined field. -/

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

theorem exact_moment (e : HilbertBasis J ℝ (Samples D)) {w : J → ℝ}
    (r : ∀ j, covariance H m D (e j) = w j • e j)
    (p : ∀ j, 0 ≤ w j) {ε : ℝ} (a : 0 ≤ ε)
    (l : ∀ j, 4*ε*w j ≤ 1) (s : Summable (fun j => price ε (w j))) :
    Integrable (fun u => exp (ε*A.square D u)) (white I) ∧
    (∫ u, exp (ε*A.square D u) ∂white I) = exp (∑' j, price ε (w j)) := by
  letI := countable_region D e
  obtain ⟨F,inc,top⟩ := exists_seq_monotone_tendsto_atTop_atTop (Finset J)
  let c := fun j u => (fieldVar b (A.lift (modeRead H m D e j)) u)^2
  let f := fun n u => exp (ε*∑ j ∈ F n, c j u)
  refine monotone_limit (f:=f) (u:=fun n => ∑ j ∈ F n, price ε (w j))
    (fun n x => (exp_pos _).le) (fun u => (exp_pos _).le)
    ((measurable_const.mul (A.square_meas D)).exp) ?_ ?_
    (fun n => mode_price H m D e b A.lift r p l (F n)) (s.hasSum.comp top)
  · intro x n k hnk
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum_of_subset_of_nonneg (inc hnk) (fun j _ _ => sq_nonneg _)) a)
  filter_upwards [A.square_series D e] with u hu
  exact (tendsto_const_nhds.mul (hu.comp top)).rexp

theorem log_moment (v : massive M h 0 0 = 1) {ε : ℝ} (a : 0 ≤ ε)
    (l : 4*ε*ceiling M h ≤ 1) :
    Integrable (fun u => exp (ε*A.square D u)) (white I) ∧
    log (∫ u, exp (ε*A.square D u) ∂white I) ∈ Icc 0 (2*ε*D.V) ∧
    ∃ (J : Type) (e : HilbertBasis J ℝ (Samples D)) (w : J → ℝ),
      (∀ j, covariance H m D (e j) = w j • e j) ∧ HasSum w D.V ∧
      Summable (fun j => price ε (w j)) ∧
      log (∫ u, exp (ε*A.square D u) ∂white I) = ∑' j, price ε (w j) := by
  obtain ⟨J,_,e,w,r,bounds,s⟩ := diagonal H m v D
  obtain ⟨c,t⟩ := total_price s bounds a l
  obtain ⟨k,z⟩ := A.exact_moment D e r (fun j => (bounds j).1) a (fun j =>
    (mul_le_mul_of_nonneg_left (bounds j).2 (by positivity : 0 ≤ 4*ε)).trans l) c
  rw [z,log_exp]
  exact ⟨k,t,J,e,w,r,s,c,rfl⟩

end Wave

end UV.LocalNormal.Spectrum
