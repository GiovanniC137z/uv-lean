import UV.CTFinishIntegration

/-! Coefficients of the finite, on-site normalized determinant.
The log of the ratio is split among its root Fourier modes by the
diagonal block trace. A derivative at any fixed root stabilizes as
the finite restriction grows, simultaneously for all momenta. -/

noncomputable section
open MeasureTheory Matrix Filter Set
open scoped Matrix.Norms.L2Operator ContDiff Topology

namespace UV.SectorPlane.CTAction

variable {Q P ι K : Type*} [MeasurableSpace Q] [NormedAddCommGroup P] [NormedSpace ℝ P]
  [Fintype ι] [DecidableEq ι] [DecidableEq K]
  {H : RootedHopping ι} (A : CTAction H Q P K) {m : ℝ}
local notation "Mat" => Matrix ι ι ℂ

def base (m : ℝ) (S : Finset K) (s : Q) (x : RootMomentum) :=
  ctMerge (fun i j : ↥S => A.onsite m i j s x)

def spatialPart (S : Finset K) (s : Q) (x : RootMomentum) :=
  ctMerge (fun i j : ↥S => A.hop i j s x)

theorem base_smooth (m : ℝ) (S : Finset K) (s : Q) (x : RootMomentum) :
    ContDiff ℝ ∞ (A.base m S s x) :=
  ct_merge_smooth (M := fun i j : ↥S => A.onsite m i j s x) (fun i j => A.onsite_smooth m i j s x)

theorem spatial_smooth (S : Finset K) (s : Q) (x : RootMomentum) :
    ContDiff ℝ ∞ (A.spatialPart S s x) :=
  ct_merge_smooth (M := fun i j : ↥S => A.hop i j s x) (fun i j => A.hop_smooth i j s x)

theorem pencil_unit (hm : 0 < m) (S : Finset K) (s : Q) (x : RootMomentum)
    (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    IsUnit (ctPencil (A.base m S s x) (A.spatialPart S s x) t 0) := by
  have he : |t| ≤ 1 := by rw [abs_of_nonneg ht.1]; exact ht.2
  exact ((A.source m (r := fun _ => t) measurable_const (fun _ => he)).inverse hm S s x).1

def basedLog (m : ℝ) (S : Finset K) (s : Q) (x : RootMomentum) (k : ↥S) :=
  let L := (Matrix.traceLinearMap ι ℝ ℂ).toContinuousLinearMap.comp (ctPick (ι := ι) k k)
  ctInterpolate (A.base m S s x) (A.spatialPart S s x) L (.root [])

/-- On a whole source neighborhood the sum of the based logarithms
exponentiates to the full determinant divided by its on-site value.
The on-site base retains the temporal source. -/
theorem normalized (hm : 0 < m) (S : Finset K) (s : Q) (x : RootMomentum) :
    ∀ᶠ y in 𝓝 (0:P), Complex.exp (∑ k, A.basedLog m S s x k y) =
      (A.base m S s x y + A.spatialPart S s x y).det / (A.base m S s x y).det := by
  let D := A.base m S s x
  let T := A.spatialPart S s x
  have hD := A.base_smooth m S s x
  have hT := A.spatial_smooth S s x
  filter_upwards [ct_gapped_neighborhood hD.continuous hT.continuous (A.pencil_unit hm S s x)] with y hu
  let F := fun k t => (ctBlock ((ctPencil D T t y)⁻¹ * T y) k k).trace
  have hI (k : ↥S) : IntegrableOn (F k) (Icc 0 1) := by
    apply ContinuousOn.integrableOn_compact isCompact_Icc
    intro t ht
    let w := CTVariation.root ([] : List P)
    let L := (Matrix.traceLinearMap ι ℝ ℂ).toContinuousLinearMap.comp (ctPick (ι := ι) k k)
    have hc := w.pencil_continuousAt hD hT (z := (y,t)) (hu t ht)
    have h := hc.comp (f := fun u : ℝ => (y,u)) (continuous_const.prodMk continuous_id).continuousAt
    exact (L.continuous.continuousAt.comp h).continuousWithinAt
  change Complex.exp (∑ k, ∫ t in Icc (0:ℝ) 1, F k t) = (D y + T y).det / (D y).det
  rw [← integral_finset_sum _ (fun k _ => hI k),← ct_log_exp hu]
  congr 1
  unfold ctLog
  refine setIntegral_congr_fun measurableSet_Icc (fun t _ => ?_)
  rw [ctJacobi_trace,ct_block_trace]

def reach (m : ℝ) (us : List P) (k : K) :=
  (A.source m (r := fun _ => 0) measurable_const (by simp)).needed (CTVariation.mixed us) k

theorem reach_eq (m : ℝ) {r : Q → ℝ} (hr : Measurable r) (hI : ∀ s, |r s| ≤ 1)
    (w : CTVariation P) (k : K) :
    (A.source m hr hI).needed w k =
      (A.source m (r := fun _ => 0) measurable_const (by simp)).needed w k := by
  induction w generalizing k with
  | root => rfl
  | neg _ ih => exact ih k
  | add _ _ ha hb => exact congrArg₂ (· ∪ ·) (ha k) (hb k)
  | insert v vs a ha =>
    simp only [CTShift.needed,funext ha]
    rfl

def rootDensity (m : ℝ) (us : List P) (k : K) (s : Q) (x : RootMomentum) (t : ℝ) : ℂ :=
  if ht : t ∈ Icc (0:ℝ) 1 then
    (A.source m (r := fun _ => t) measurable_const
      (fun _ => by rw [abs_of_nonneg ht.1]; exact ht.2)).density us k s x
  else 0

theorem based_jet (hm : 0 < m) (us : List P) (S : Finset K) (k : ↥S) (hs : A.reach m us k ⊆ S)
    (s : Q) (x : RootMomentum) :
    ctJet us (A.basedLog m S s x k) 0 =
      ∫ t in Icc (0:ℝ) 1, A.rootDensity m us k s x t := by
  let L := (Matrix.traceLinearMap ι ℝ ℂ).toContinuousLinearMap.comp (ctPick (ι := ι) k k)
  unfold basedLog
  rw [ct_interpolate_jets (A.base_smooth m S s x) (A.spatial_smooth S s x) L us (A.pencil_unit hm S s x)]
  unfold ctInterpolate
  apply setIntegral_congr_fun measurableSet_Icc
  intro t ht
  rw [rootDensity,dif_pos ht]
  have hI : ∀ _ : Q, |t| ≤ 1 := fun _ => by rw [abs_of_nonneg ht.1]; exact ht.2
  let U := A.source m (r := fun _ => t) measurable_const hI
  have hs' : U.needed (CTVariation.mixed us) k ⊆ S := by
    rw [show U.needed (CTVariation.mixed us) k = A.reach m us k from
      A.reach_eq m (r := fun _ => t) measurable_const hI _ k]
    exact hs
  exact congrArg Matrix.trace (U.stabilize hm S s x (CTVariation.mixed us) k k hs')

theorem stable_based_jet (hm : 0 < m) (us : List P) (k : K) :
    ∀ᶠ S : Finset K in atTop, ∀ hk : k ∈ S, ∀ s x,
      ctJet us (A.basedLog m S s x ⟨k,hk⟩) 0 =
        ∫ t in Icc (0:ℝ) 1, A.rootDensity m us k s x t :=
  (eventually_ge_atTop (A.reach m us k)).mono fun S hs hk => A.based_jet hm us S ⟨k,hk⟩ hs

end UV.SectorPlane.CTAction
