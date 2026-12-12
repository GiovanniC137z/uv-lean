import UV.TrialProfile
import UV.RadialWardSigned

/-! Contraction of the symmetrized vertex, including equal radii.
The cutoff result uses the Fourier commutator prescription for the
longitudinal contact on the flat chart. -/
noncomputable section
open MeasureTheory Filter Set Metric
open scoped Topology Matrix.Norms.Operator RealInnerProductSpace
namespace UV.SectorPlane.Trial

def symbolVertex (f : ℂ → ℂ) (m : ℝ) (k l : DiracMomentum) (ν : Fin 4) : DiracMatrix :=
  let u := ((‖k‖^2:ℝ):ℂ)
  let v := ((‖l‖^2:ℝ):ℂ)
  ((f u+f v)/2) • (Complex.I • euclideanGamma ν) +
    (((k ν:ℂ)+l ν)*dslope f u v/2) • (freeDiracSymbol m k + freeDiracSymbol m l)

theorem difference (f : ℂ → ℂ) (u v : ℂ) :
    (u-v)*dslope f u v = f u - f v := by
  have h := sub_smul_dslope f u v
  simp only [smul_eq_mul] at h
  rw [←neg_sub v u,neg_mul,h,neg_sub]

theorem contract (f : ℂ → ℂ) (m : ℝ) (k l : DiracMomentum) :
    (∑ ν, ((k ν - l ν : ℝ) : ℂ) • symbolVertex f m k l ν) =
      f (‖k‖^2:ℝ) • freeDiracSymbol m k - f (‖l‖^2:ℝ) • freeDiracSymbol m l := by
  let u : ℂ := (‖k‖^2:ℝ)
  let v : ℂ := (‖l‖^2:ℝ)
  let q := fun ν => ((k ν-l ν:ℝ):ℂ)
  let w := fun ν => (k ν:ℂ)+l ν
  have hs : (∑ ν, q ν • (Complex.I • euclideanGamma ν)) =
      freeDiracSymbol m k - freeDiracSymbol m l := by
    simp only [q,freeDiracSymbol,add_sub_add_right_eq_sub,diracSlash,Complex.ofReal_sub,
      sub_smul,Finset.sum_sub_distrib,Finset.smul_sum,smul_comm Complex.I]
  have ht : ∑ ν, q ν * w ν = u-v := by
    unfold u v
    rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq]
    simp [q,w,Fin.sum_univ_succ]
    ring
  have hl (x : ℂ) : (∑ ν, q ν • (x • (Complex.I • euclideanGamma ν))) =
      x • (freeDiracSymbol m k - freeDiracSymbol m l) := by
    rw [←hs,Finset.smul_sum]
    exact Finset.sum_congr rfl fun ν _ => smul_comm _ _ _
  have hr (Z : DiracMatrix) : (∑ ν, q ν • ((w ν*dslope f u v/2) • Z)) =
      ((f u-f v)/2) • Z := by
    simp only [smul_smul,←Finset.sum_smul,←mul_div_assoc,←mul_assoc,←Finset.sum_div,
      ←Finset.sum_mul,ht,difference]
  simp only [symbolVertex,smul_add,Finset.sum_add_distrib]
  rw [hl,hr,hr]
  unfold u v
  ext i j
  simp only [Matrix.smul_apply,Matrix.add_apply,Matrix.sub_apply,smul_eq_mul]
  ring

theorem ward (a M m : ℝ) : DressedWardCompatible a M m (symbolVertex (profile a M) m) := by
  intro k l
  rw [contract,profile_real a M (u := ‖k‖^2) (by positivity),
    profile_real a M (u := ‖l‖^2) (by positivity)]
  rfl

open RadialWard in
theorem commutator_growth {a m e : ℝ} (M : ℝ) {P : DiracMomentum}
    (hm : 0 < m) (ha : 0 < a) (he : e ≠ 0) (hp : P ≠ 0) :
    let H := combined (symbolVertex (profile a M) m) a M m e P
    let c := ∫ k in ball (0:DiracMomentum) 1, model (leading a e P) k
    0 < c ∧ ∃ D : ℝ, 0 ≤ D ∧ ∀ R : ℝ, 0 < R →
      |(∫ k in ball (0:DiracMomentum) R, (H k).re) - R^3*c| ≤ D*R^2 ∧
      |(∫ k in ball (0:DiracMomentum) R, ‖H k‖) - R^3*c| ≤ D*R^2 :=
  signed_and_absolute hm (ward a M m) ha he hp

end UV.SectorPlane.Trial
