import UV.HeatLinkLogCyclic

/-! A distinguished variation of the logarithm is the trace of the
varied source against the inverse. Summing over all subsets recovers the
full polarization in the remaining labels. -/
noncomputable section
open MeasureTheory Real Set UV.SectorPlane
open scoped Classical
namespace UV.HeatLinkMarks.Log
open Soft
variable {r : ℕ} {σ m v : ℝ}

def marked (i : Fin r) (σ : ℝ) (u : Fin r → UnitVector K) (p : Q r) (S : J r) (k : K) : M :=
  if i∈S then markedSourceHop σ u p S k else 0

def project (i : Fin r) : Mat r := Matrix.diagonal (fun S => if i∈S then 1 else 0)

theorem marked_comm (i : Fin r) (v σ : ℝ) (u : Fin r → UnitVector K) (p : Q r) (k : K) :
    lift p (marked i σ u p) k =
    project i * lift p (source v σ u p) k - lift p (source v σ u p) k * project i := by
  apply Matrix.ext
  intro T S
  rw [Matrix.sub_apply,project,Matrix.diagonal_mul,Matrix.mul_diagonal]
  by_cases hs : S⊆T
  · by_cases hi : i∈S
    · simp [lift,marked,hs,hi,hs hi]
    · by_cases ht : i∈T
      · have hne : T\S≠∅ := Finset.nonempty_iff_ne_empty.mp ⟨i,Finset.mem_sdiff.mpr ⟨ht,hi⟩⟩
        simp [lift,marked,hs,hi,ht,source,hne]
      · simp [lift,marked,hs,hi,ht]
  · simp [lift,hs]

theorem lift_top (p : Q r) (F : Coeff r) (k : K) :
    lift p F k Finset.univ ∅ = F Finset.univ k := by simp [lift]

theorem inverse_comm (i : Fin r) (hv : 0<v) (hσ : 0<σ) (u : Fin r → UnitVector K)
    (p : Q r) (k : K) :
    let A := massJet v σ u p
    mul p A (mul p (marked i σ u p) A) Finset.univ k = -A Finset.univ k := by
  intro A
  let D := lift p (source v σ u p) k
  have hu : IsUnit D := by
    rw [show D=_ from source_lift v hσ u p k]
    exact (marked_source_inverse_unit hv σ u p k).2.1
  let R := lift p A k
  have hl : R*D=1 := by rw [show R=Ring.inverse D from inverse_lift hv hσ u p k,Ring.inverse_mul_cancel _ hu]
  have hr : D*R=1 := by rw [show R=Ring.inverse D from inverse_lift hv hσ u p k,Ring.mul_inverse_cancel _ hu]
  have he : R*((project i*D-D*project i)*R) = R*project i - project i*R := by
    rw [sub_mul,mul_assoc (project i),hr,mul_one,mul_sub,←mul_assoc,←mul_assoc,hl,one_mul]
  rw [← lift_top p (mul p A (mul p (marked i σ u p) A)) k,lift_mul,lift_mul,marked_comm i v]
  change (R*((project i*D-D*project i)*R)) Finset.univ ∅ = _
  rw [he]
  simp [project,Matrix.diagonal_mul,Matrix.mul_diagonal,R,lift_top]

def tr (A : Mat r) := (A Finset.univ ∅).trace

open scoped Matrix.Norms.Operator in
private theorem matrix_mass (B D : Mat r) (f : ℝ → Mat r)
    (he : ∀ x, f x = x • (1:Mat r) + D) (hu : IsUnit (f v)) :
    HasDerivAt (fun x => tr (B * Ring.inverse (f x)))
      (-tr (B * Ring.inverse (f v) * Ring.inverse (f v))) v := by
  let L : Mat r →ₗ[ℝ] ℂ :=
    { toFun := tr
      map_add' := by intros; simp [tr]
      map_smul' := by intros; simp [tr] }
  have hd : HasDerivAt f (1:Mat r) v := by
    simpa only [show f = fun x => x • (1:Mat r)+D from funext he,one_smul] using
      ((hasDerivAt_id v).smul_const (1:Mat r)).add_const D
  obtain ⟨z,hz⟩ := hu
  have di := hasFDerivAt_ringInverse (𝕜:=ℝ) z
  rw [hz] at di
  have h := L.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt v
    ((di.comp_hasDerivAt v hd).const_mul B)
  have hi : (↑z⁻¹ : Mat r) = Ring.inverse (f v) := by rw [←hz,Ring.inverse_unit]
  simpa only [ContinuousLinearMap.neg_apply, ContinuousLinearMap.mulLeftRight_apply,hi,mul_one,
    mul_neg,mul_assoc,Function.comp_def,LinearMap.coe_toContinuousLinearMap',map_neg,L,
    LinearMap.coe_mk,AddHom.coe_mk,tr,Matrix.neg_apply,Matrix.trace_neg] using h

theorem marked_log_mass_derivative (i : Fin r) (hv : 0<v) (hσ : 0<σ)
    (u : Fin r → UnitVector K) (p : Q r) (k : K) :
    let A := fun v => mul p (marked i σ u p) (massJet v σ u p)
    HasDerivAt (fun x => (A x Finset.univ k).trace)
      (-(mul p (A v) (massJet v σ u p) Finset.univ k).trace) v := by
  intro A
  let D := fun x => lift p (source x σ u p) k
  let B := lift p (marked i σ u p) k
  have he (x) : D x = x • (1:Mat r)+D 0 := by
    apply Matrix.ext
    intro T S
    by_cases ht : T=S
    · subst S; simp [D,lift,source]
    · by_cases hs : S⊆T
      · have hn : T\S≠∅ := (Finset.sdiff_nonempty.mpr (fun h => ht (Finset.Subset.antisymm h hs))).ne_empty
        simp [D,lift,source,hs,ht,hn]
      · simp [D,lift,hs,ht]
  have hu : IsUnit (D v) := by
    rw [show D v = _ from source_lift v hσ u p k]
    exact (marked_source_inverse_unit hv σ u p k).2.1
  have hh := matrix_mass B (D 0) D he hu
  have hx (x) (hp : 0<x) : B * Ring.inverse (D x) = lift p (A x) k := by
    rw [show Ring.inverse (D x) = _ from (inverse_lift hp hσ u p k).symm]
    exact (lift_mul ..).symm
  rw [hx v hv, show Ring.inverse (D v) = _ from (inverse_lift hv hσ u p k).symm,←lift_mul,tr,lift_top] at hh
  apply hh.congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds hv] with x h
  rw [hx x h,tr,lift_top]

end UV.HeatLinkMarks.Log
