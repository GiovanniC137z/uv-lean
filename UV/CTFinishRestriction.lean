import UV.CTFinishGraph

/-! Fourier restriction commutes with taking actual elementary source jets.
The root insertion may be restricted to a single column of Fourier modes,
which makes the determinant logarithmic derivative a based trace. -/

noncomputable section
open MeasureTheory Matrix Finset
open scoped Matrix.Norms.L2Operator ContDiff

namespace UV.SectorPlane

variable {P ι κ : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
local notation "Mat" => Matrix ι ι ℂ
local notation "Big" => Matrix (ι × κ) (ι × κ) ℂ

def ctPack : (κ → κ → Mat) →L[ℝ] Big :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M => Matrix.of fun a b => M a.2 b.2 a.1 b.1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

def ctPick (i j : κ) : Big →L[ℝ] Mat :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M => ctBlock M i j
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

def ctMerge (M : κ → κ → P → Mat) (y : P) : Big :=
  ctPack (fun i j => M i j y)

theorem ct_merge_smooth {M : κ → κ → P → Mat} (hM : ∀ i j, ContDiff ℝ ∞ (M i j)) :
    ContDiff ℝ ∞ (ctMerge M) :=
  (ctPack (ι := ι) (κ := κ)).contDiff.comp (contDiff_pi.mpr fun i => contDiff_pi.mpr (hM i))

theorem ct_merge_block {M : κ → κ → P → Mat} (hM : ∀ i j, ContDiff ℝ ∞ (M i j))
    (vs : List P) (y : P) (i j : κ) :
    ctBlock (ctJet vs (ctMerge M) y) i j = ctJet vs (M i j) y := by
  induction vs generalizing y with
  | nil => rfl
  | cons v vs ih =>
    let f := fun t : ℝ => ctJet vs (ctMerge M) (y+t • v)
    have hc : DifferentiableAt ℝ f 0 :=
      (ctJet_smooth (ct_merge_smooth hM) vs).differentiable (by simp) |>.differentiableAt.comp 0 (by fun_prop)
    have he : (ctPick i j) ∘ f = fun t : ℝ => ctJet vs (M i j) (y+t • v) := funext fun _ => ih _
    have hd := ((ctPick i j).hasFDerivAt.comp_hasDerivAt 0 hc.hasDerivAt).deriv
    rw [he] at hd
    exact hd.symm

omit [DecidableEq ι] in
/-- Left multiplication by the block diagonal massive inverse fixes
the intermediate momentum label. -/
theorem ct_block_left (R : κ → Mat) (M : Big) (i j : κ) :
    ctBlock (Matrix.blockDiagonal R * M) i j = R i * ctBlock M i j := by
  rw [ct_block_mul,Finset.sum_eq_single i]
  · have he : ctBlock (blockDiagonal R) i i = R i := by
      ext a b
      simp [ctBlock]
    rw [he]
  · intro l _ h
    have he : ctBlock (blockDiagonal R) i l = 0 := by
      ext a b
      simp [ctBlock,Matrix.blockDiagonal_apply',Ne.symm h]
    rw [he,zero_mul]
  · simp

/-- A projected insertion extracts the based density without the
sum over the possible root positions. -/
def ctColumn (M : P → Big) (k : κ) (x : P) : Big :=
  M x * Matrix.blockDiagonal (fun j => if j=k then (1 : Mat) else 0)

theorem ct_column_trace (M : Big) (k : κ) :
    (M * Matrix.blockDiagonal (fun j => if j=k then (1 : Mat) else 0)).trace =
      (ctBlock M k k).trace := by
  rw [Matrix.trace_mul_comm,ct_block_trace]
  simp only [ct_block_left,ite_mul,one_mul,zero_mul]
  rw [Finset.sum_eq_single k]
  · simp
  · intro j _ hj; simp [hj]
  · simp

theorem ctJacobi_based {D T : P → Big} (hD : ContDiff ℝ ∞ D) (hT : ContDiff ℝ ∞ T)
    (us : List P) {x : P} (hu : IsUnit (D x)) (k : κ) :
    ctJet us (ctJacobi D (ctColumn T k)) x =
      (ctBlock ((CTVariation.mixed us).eval D T x) k k).trace := by
  have hcol (y : P) : ctJacobi D (ctColumn T k) y =
      (ctBlock ((D y)⁻¹ * T y) k k).trace := by
    rw [ctJacobi_trace,ctColumn,←mul_assoc,ct_column_trace]
  induction us generalizing x with
  | nil => exact hcol x
  | cons u us ih =>
    let tr := (Matrix.traceLinearMap ι ℝ ℂ).toContinuousLinearMap.comp
      (ctPick (ι := ι) k k)
    have hd := (CTVariation.mixed us).derivative hD hT hu u
    have h := tr.hasFDerivAt.comp_hasDerivAt 0 hd
    have hc : Continuous (fun t : ℝ => D (x+t • u)) := hD.continuous.comp (by fun_prop)
    have h0 : IsUnit (D (x+(0:ℝ) • u)) := by simpa only [zero_smul,add_zero] using hu
    have hU : ∀ᶠ t : ℝ in nhds 0, IsUnit (D (x+t • u)) := hc.continuousAt (Units.isOpen.mem_nhds h0)
    change deriv (fun t : ℝ => ctJet us (ctJacobi D (ctColumn T k)) (x+t • u)) 0 = _
    exact (h.congr_of_eventuallyEq (hU.mono fun _ ht => ih ht)).deriv

end UV.SectorPlane
