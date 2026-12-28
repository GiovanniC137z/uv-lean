import UV.PairDiracRepairGap

/-! The actual four-slot hole compression and its normalized determinant. The reciprocal product converges by a summable logarithm at every real pair coupling. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff RealInnerProductSpace
namespace UV.FixedShell
open UV.SectorPlane UV.FurtherOptical Real

set_option maxHeartbeats 1600000

open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate


def otherAxis : Spin := euclideanGamma 1

theorem other_square : otherAxis * otherAxis = 1 := by
  simpa [otherAxis,diracSlash_single] using
    diracSlash_sq (EuclideanSpace.single 1 (1:ℝ))

theorem exchange_slots : otherAxis * particle = hole * otherAxis ∧
    otherAxis * hole = particle * otherAxis := by
  have h : beta*otherAxis + otherAxis*beta = 0 := by
    rw [beta,massAxis,diracSlash_single,otherAxis,euclideanGamma_clifford,if_neg (by decide)]
  have he := eq_neg_of_add_eq_zero_right h
  rw [particle_expr,hole_expr]
  simp only [mul_smul_comm,smul_mul_assoc,mul_add,add_mul,mul_neg,neg_mul,
    mul_one,one_mul,he,sub_eq_add_neg,neg_neg]
  exact ⟨trivial,trivial⟩

theorem slot_det_square (z : ℂ) :
    Matrix.det (particle + z • hole)^2 = z^4 := by
  let A := particle + z • hole
  let B := hole + z • particle
  have h : otherAxis*A*otherAxis = B := by
    have he := exchange_slots
    unfold A B
    rw [mul_add,he.1,mul_smul_comm,he.2,add_mul,smul_mul_assoc,
      mul_assoc,mul_assoc particle,other_square,mul_one,mul_one]
  have hd : A.det=B.det := by
    rw [←h,Matrix.det_mul,Matrix.det_mul,mul_comm otherAxis.det, mul_assoc,←Matrix.det_mul,
      other_square,Matrix.det_one,mul_one]
  have ha : A*B=z • (1:Spin) := by
    simp only [A,B,add_mul,mul_add,smul_mul_assoc,mul_smul_comm,hole_particle,
      particle_hole,hole_sq,particle_sq,smul_zero,zero_add,add_zero,←smul_add,add_comm hole particle,spin_pair]
  change A.det^2=_
  rw [sq]
  calc
    _ = A.det * B.det := congrArg (A.det * ·) hd
    _ = _ := by rw [←Matrix.det_mul,ha,Matrix.det_smul,Matrix.det_one,mul_one,Fintype.card_fin]

theorem determinant_two (z : ℝ) (hz : 0≤z) :
    Matrix.det (particle + (z:ℂ) • hole) = (z:ℂ)^2 := by
  let w : ℂ := (sqrt z:ℂ)
  have hw : w^2 = (z:ℂ) := by unfold w; rw [←Complex.ofReal_pow,sq_sqrt hz]
  have he : particle + (z:ℂ) • hole =
      (particle + w • hole) * (particle + w • hole) := by
    rw [sq] at hw
    simp only [add_mul,mul_add,smul_mul_assoc,mul_smul_comm,hole_particle,particle_hole,
      particle_sq,hole_sq,smul_zero,zero_add,add_zero,smul_smul,hw]
  rw [he,Matrix.det_mul,←sq,slot_det_square,←hw]
  ring

def compressed (p : Fibre) (T : ℝ) := particle + hole * evol p T * hole

theorem det_compressed (p : Fibre) {T : ℝ} (hT : 0≤T) :
    Matrix.det (compressed p T) = (closing p T:ℂ)^2 := by
  have h : hole * evol p T * hole = (closing p T:ℂ) • hole :=
    (repair_slab_hole_endpoint p.hm p.ht.le hT p.g p.k).1
  rw [compressed,h,determinant_two _ (zero_le_one.trans (closing_pos p hT).1)]

structure Model where
  m : ℝ
  τ : ℝ
  g : ℝ
  δ : Fin 3 → ℝ
  hm : 0 < m
  ht : 0 < τ
  hd : ∀ i,0<δ i

def atSite (M : Model) (j : Site) : Fibre :=
  ⟨M.m,M.τ,M.g,orderedTorusMomentum M.δ j,M.hm,M.ht⟩

theorem mix_sum (M : Model) : Summable (fun j => ‖mixing (atSite M j)‖) := by
  obtain ⟨D,_,hf⟩ := translated_gaussian M.hd M.ht
  obtain ⟨B,_,hv⟩ := hop_derivatives M.ht M.g 0
  refine ((hf 0).1.mul_left B).of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => ?_)
  rw [mixing,alpha_norm]
  simpa only [norm_iteratedFDeriv_zero,add_zero,atSite] using hv (orderedTorusMomentum M.δ j)

theorem log_summable (M : Model) {T : ℝ} (hT : 0≤T) :
    Summable (fun j => slotLog (atSite M j) T) :=
  ((mix_sum M).mul_left (2*T)).of_nonneg_of_le
    (fun j => (log_bounds (atSite M j) hT).1) (fun j => (log_bounds (atSite M j) hT).2)

def zeroChargeVacuum (M : Model) (T : ℝ) := exp (∑' j, slotLog (atSite M j) T)

theorem vacuum_product (M : Model) {T : ℝ} (hT : 0≤T) :
    1 ≤ zeroChargeVacuum M T ∧
    HasProd (fun j => (closing (atSite M j) T / exp (kinetic (atSite M j)*T))^2)
      (zeroChargeVacuum M T) := by
  refine ⟨Real.one_le_exp_iff.mpr (tsum_nonneg fun j => (log_bounds _ hT).1),?_⟩
  have h := (Real.continuous_exp.tendsto _).comp (log_summable M hT).hasSum
  change Tendsto (fun s : Finset Site => exp (∑ j ∈ s,slotLog (atSite M j) T))
    atTop (𝓝 (zeroChargeVacuum M T)) at h
  simpa only [HasProd,Real.exp_sum,slot_weight _ hT] using h

end UV.FixedShell
