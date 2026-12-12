import UV.CTRootedEndpoint

/-! Evaluate the spacetime kernel on the diagonal *in position*.
Both Fourier labels survive. A common charged circulation cancels
from the test wave but remains inside every propagator and hop. -/

noncomputable section
open MeasureTheory Matrix Filter Set
open scoped Matrix.Norms.L2Operator Topology RealInnerProductSpace

namespace UV.SectorPlane

def ctPlaneMomentum (p : RootMomentum) := thinSpatialPoint p.1 p.2

theorem ct_plane_momentum_continuous : Continuous ctPlaneMomentum := by
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 4 => ℝ)).comp
  apply continuous_pi
  intro i
  exact Fin.cases continuous_fst (fun j => (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) j).comp continuous_snd) i

theorem ct_plane_momentum_diff (x a b : RootMomentum) :
    ctPlaneMomentum (x+a) - ctPlaneMomentum (x+b) = ctPlaneMomentum (a-b) := by
  ext i
  cases i using Fin.cases <;> simp [ctPlaneMomentum,thinSpatialPoint]

variable {Q P ι K : Type*} [MeasurableSpace Q] [NormedAddCommGroup P] [NormedSpace ℝ P]
  [Fintype ι] [DecidableEq ι] [DecidableEq K] {H : RootedHopping ι} {m : ℝ}

namespace CTAction

variable (A : CTAction H Q P K)

def pointWeight (X : ThinCurrentPlane) (k j : K) (s : Q) :=
  thinPlaneWave (ctPlaneMomentum (A.shift k s - A.shift j s)) X

omit [DecidableEq K] in
theorem pointWeight_fourier (X : ThinCurrentPlane) (k j : K) (s : Q) (x : RootMomentum) :
    A.pointWeight X k j s =
      thinPlaneWave (ctPlaneMomentum (x+A.shift k s)) X *
        thinPlaneWave (-ctPlaneMomentum (x+A.shift j s)) X := by
  rw [pointWeight,←ct_plane_momentum_diff x]
  simp only [thinPlaneWave,inner_sub_left,inner_neg_left,Complex.ofReal_sub,
    Complex.ofReal_neg,←Complex.exp_add]
  congr 1
  ring

omit [DecidableEq K] in
theorem pointWeight_measurable (X : ThinCurrentPlane) (k j : K) :
    Measurable (A.pointWeight X k j) := by
  have h : Continuous (fun p => thinPlaneWave (ctPlaneMomentum p) X) := by
    exact (show Continuous (fun p => thinPlaneWave p X) by unfold thinPlaneWave; fun_prop).comp
      ct_plane_momentum_continuous
  exact h.measurable.comp ((A.measurable k).sub (A.measurable j))

omit [DecidableEq K] in
theorem pointWeight_norm (X : ThinCurrentPlane) (k j : K) (s : Q) :
    ‖A.pointWeight X k j s‖ = 1 := by
  simp [pointWeight,thinPlaneWave,Complex.norm_exp,Complex.mul_re]

def positionSlice (m : ℝ) (S : Finset K) (k : ↥S) (X : ThinCurrentPlane)
    (s : Q) (x : RootMomentum) (t : ℝ) :=
  ctRelativeJacobi (ctPencil (A.base m S s x) (A.spatialPart S s x) t)
    (fun z => A.spatialPart S s x z * ctRootProjector k (fun j => A.pointWeight X k j s))
    (fun z => (A.base m S s x z).det)

theorem positionSlice_jet (hm : 0 < m) (us : List P) (S : Finset K) (k : ↥S)
    (hs : A.rowSupport m us k ⊆ S) (X : ThinCurrentPlane) (s : Q) (x : RootMomentum)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    ctJet us (A.positionSlice m S k X s x t) 0 =
      A.rowValue m us k (A.pointWeight X k) s x t := by
  have h0 : IsUnit (A.base m S s x 0) := by
    simpa [ctPencil] using A.pencil_unit hm S s x 0 ⟨le_rfl,zero_le_one⟩
  rw [positionSlice,ct_root_slice_jet (A.base_smooth m S s x) (A.spatial_smooth S s x)
    us k _ t (A.pencil_unit hm S s x t ht) h0,ct_root_functional]
  exact A.row_restricted hm us S k hs _ s x ht

/-- Equality with the ordinary based Fourier formula at every sufficiently
large finite section, simultaneously in all charged and photon variables,
base points and interpolation parameters. -/
theorem localized_stabilization (hm : 0 < m) (us : List P) (k : K) :
    ∀ᶠ S : Finset K in atTop, k ∈ S ∧ ∀ hk : k ∈ S, ∀ X s x,
      (∀ t ∈ Icc (0:ℝ) 1, ctJet us (A.positionSlice m S ⟨k,hk⟩ X s x t) 0 =
        A.rowValue m us k (A.pointWeight X k) s x t) ∧
      ctJet us (fun y => ∫ t in Icc (0:ℝ) 1, A.positionSlice m S ⟨k,hk⟩ X s x t y) 0 =
        ∫ t in Icc (0:ℝ) 1, A.rowValue m us k (A.pointWeight X k) s x t := by
  filter_upwards [eventually_ge_atTop (A.rowSupport m us k)] with S hs
  have h : A.rowSupport m us k ⊆ S := hs
  refine ⟨h (A.mem_rowSupport m us k),fun hk X s x => ⟨?_,?_⟩⟩
  · exact fun _ ht => A.positionSlice_jet hm us S ⟨k,hk⟩ h X s x ht
  · exact A.row_log_jet hm us S ⟨k,hk⟩ h (A.pointWeight X k) s x

theorem position_soft (hm : 0 < m) (us : List (Option OSFourSpace × P)) (k : K)
    (X : ThinCurrentPlane) (s : Q) (x : RootMomentum) (t : ℝ) :
    A.rowValue m (us.map fun u => ctSoft u.1 • u.2) k (A.pointWeight X k) s x t =
      (us.map fun u => ctSoft u.1).prod • A.rowValue m (us.map Prod.snd) k (A.pointWeight X k) s x t := by
  by_cases ht : t ∈ Icc (0:ℝ) 1
  · let vs := us.map fun u => ctSoft u.1 • u.2
    let ws := us.map Prod.snd
    let S := A.rowSupport m vs k ∪ A.rowSupport m ws k
    have hk : k ∈ S := Finset.mem_union_left _ (A.mem_rowSupport m vs k)
    rw [← A.positionSlice_jet hm vs S ⟨k,hk⟩ Finset.subset_union_left X s x ht,
      ← A.positionSlice_jet hm ws S ⟨k,hk⟩ Finset.subset_union_right X s x ht]
    exact ctJet_rescale _ _ _
  · simp [rowValue,ht]

theorem position_words {r : Q → ℝ} (hr : Measurable r) (hI : ∀ s, r s ∈ Icc (0:ℝ) 1)
    (us : List P) (k : K) (X : ThinCurrentPlane) :
    CTCombination (ctLoop H m r)
      (fun s x => A.rowValue m us k (A.pointWeight X k) s x (r s)) := by
  have hR : ∀ s, |r s| ≤ 1 := fun s => by rw [abs_of_nonneg (hI s).1]; exact (hI s).2
  let U := A.source m hr hR
  let F := fun j s x => A.pointWeight X k j s * (U.route s x (.mixed us) k j).trace
  have he (s : Q) (x : RootMomentum) :
      A.rowValue m us k (A.pointWeight X k) s x (r s) =
        ∑ j ∈ A.terminals (.mixed us) k, F j s x := by
    rw [rowValue,dif_pos (hI s)]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    unfold F U
    congr 2
    apply A.route_congr
    rfl
  simp only [he]
  refine CTCombination.sum _ (f := F) (fun j => ?_)
  exact (ct_chain_trace (U.route_words (.mixed us) k j)).scale _ (A.pointWeight_measurable X k j)
    1 (fun s => (A.pointWeight_norm X k j s).le)

end CTAction
end UV.SectorPlane
