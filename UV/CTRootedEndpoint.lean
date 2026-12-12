import UV.CTRootedProjection

/-! Local stabilization, including the last hopping and all of its
possible endpoint modes. The terminal set is computed before averaging
over λ or the photon transfers. -/

noncomputable section
open MeasureTheory Matrix Filter Set
open scoped Matrix.Norms.L2Operator Topology ContDiff

namespace UV.SectorPlane

variable {Q P ι K J : Type*} [MeasurableSpace Q] [NormedAddCommGroup P] [NormedSpace ℝ P]
  [Fintype ι] [DecidableEq ι] [DecidableEq K] [Fintype J] [DecidableEq J]
local notation "Big" => Matrix (ι × J) (ι × J) ℂ

theorem ct_root_slice_jet {D T : P → Big} (hD : ContDiff ℝ ∞ D) (hT : ContDiff ℝ ∞ T)
    (us : List P) (k : J) (w : J → ℂ) (t : ℝ) {x : P}
    (hu : IsUnit (ctPencil D T t x)) (h0 : IsUnit (D x)) :
    ctJet us (ctRelativeJacobi (ctPencil D T t) (fun z => T z * ctRootProjector k w)
      (fun z => (D z).det)) x =
      ctRootFunctional k w ((CTVariation.mixed us).eval (ctPencil D T t) T x) := by
  induction us generalizing x with
  | nil =>
    exact ct_root_logarithmic_derivative _ _ _ _ _ _ ((Matrix.isUnit_iff_isUnit_det _).mp h0).ne_zero
  | cons u us ih =>
    have hd := (CTVariation.mixed us).derivative (ct_pencil_smooth hD hT t) hT hu u
    have h := (ctRootFunctional k w).hasFDerivAt.comp_hasDerivAt 0 hd
    have he : Tendsto (fun a : ℝ => x+a • u) (𝓝 0) (𝓝 x) := by
      have hc : Continuous (fun a : ℝ => x+a • u) := by fun_prop
      simpa only [zero_smul,add_zero] using hc.tendsto 0
    have h1 : ∀ᶠ y in 𝓝 x, IsUnit (ctPencil D T t y) :=
      (ct_pencil_smooth hD hT t).continuous.continuousAt (Units.isOpen.mem_nhds hu)
    have h2 : ∀ᶠ y in 𝓝 x, IsUnit (D y) := hD.continuous.continuousAt (Units.isOpen.mem_nhds h0)
    exact (h.congr_of_eventuallyEq ((he.eventually (h1.and h2)).mono fun _ hy => ih hy.1 hy.2)).deriv

namespace CTAction

variable {H : RootedHopping ι} (A : CTAction H Q P K) {m : ℝ}

/-- Endpoints of the rightmost hopping. The unmarked hopping preserves
the incoming mode. A marked one uses the allowed finite transfers. -/
def terminals : CTVariation P → K → Finset K
  | .root _, i => insert i (A.steps i)
  | .insert _ _ a, i => (A.steps i).biUnion (terminals a)
  | .add a b, i => terminals a i ∪ terminals b i
  | .neg a, i => terminals a i

theorem outside_terminals {r : Q → ℝ} (hr : Measurable r) (hI : ∀ s, |r s| ≤ 1)
    (w : CTVariation P) (i j : K) (hj : j ∉ A.terminals w i) (s : Q) (x : RootMomentum) :
    (A.source m hr hI).route s x w i j = 0 := by
  induction w generalizing i with
  | root vs =>
    simp only [terminals,Finset.mem_insert,not_or] at hj
    have he : A.hop i j s x = fun _ => 0 := by
      funext y
      simp only [hop,if_neg (Ne.symm hj.1),(A.support i j hj.2 s x y).2,add_zero]
    rw [CTShift.route]
    change _ * ctJet vs (A.hop i j s x) 0 = 0
    rw [he]
    cases vs with
    | nil => simp [ctJet]
    | cons v vs => rw [ctJet_const,mul_zero]
  | neg _ ha => rw [CTShift.route,ha i hj,neg_zero]
  | add a b ha hb =>
    simp only [terminals,Finset.mem_union,not_or] at hj
    rw [CTShift.route,ha i hj.1,hb i hj.2,zero_add]
  | insert v vs a ha =>
    rw [CTShift.route]
    apply Finset.sum_eq_zero
    intro l hl
    have h : j ∉ A.terminals a l := fun h => hj (Finset.mem_biUnion.mpr ⟨l,hl,h⟩)
    rw [ha l h,mul_zero]

def rowSupport (m : ℝ) (us : List P) (k : K) : Finset K :=
  A.reach m us k ∪ A.terminals (CTVariation.mixed us) k

theorem mem_rowSupport (m : ℝ) (us : List P) (k : K) : k ∈ A.rowSupport m us k :=
  Finset.mem_union_left _ ((A.source m (r := fun _ => 0) measurable_const (by simp)).mem_needed _ _)

/-- For general, possibly off-diagonal, test weights. -/
def rowValue (m : ℝ) (us : List P) (k : K) (w : K → Q → ℂ)
    (s : Q) (x : RootMomentum) (t : ℝ) : ℂ :=
  if ht : t ∈ Icc (0:ℝ) 1 then
    ∑ j ∈ A.terminals (.mixed us) k, w j s *
      ((A.source m (r := fun _ => t) measurable_const
        (fun _ => by rw [abs_of_nonneg ht.1]; exact ht.2)).route s x (.mixed us) k j).trace
  else 0

theorem row_restricted (hm : 0 < m) (us : List P) (S : Finset K) (k : ↥S)
    (hs : A.rowSupport m us k ⊆ S) (w : K → Q → ℂ) (s : Q) (x : RootMomentum)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    ∑ j : ↥S, w j s *
      (ctBlock ((CTVariation.mixed us).eval (ctPencil (A.base m S s x) (A.spatialPart S s x) t)
        (A.spatialPart S s x) 0) k j).trace = A.rowValue m us k w s x t := by
  have hI : ∀ _ : Q, |t| ≤ 1 := fun _ => by rw [abs_of_nonneg ht.1]; exact ht.2
  let U := A.source m (r := fun _ => t) measurable_const hI
  rw [rowSupport,Finset.union_subset_iff] at hs
  have hs' : U.needed (CTVariation.mixed us) k ⊆ S := by
    rw [show U.needed (CTVariation.mixed us) k = A.reach m us k from
      A.reach_eq m (r := fun _ => t) measurable_const hI _ k]
    exact hs.1
  let F := fun j => w j s * (U.route s x (.mixed us) k j).trace
  have he : ∑ j ∈ A.terminals (.mixed us) k, F j = ∑ j ∈ S, F j := by
    apply Finset.sum_subset hs.2
    intro j _ hj
    have hz : U.route s x (.mixed us) k j = 0 :=
      A.outside_terminals (m := m) (r := fun _ => t) measurable_const hI _ _ _ hj s x
    simp only [F,hz,trace_zero,mul_zero]
  rw [rowValue,dif_pos ht]
  change _ = ∑ j ∈ A.terminals (.mixed us) k, F j
  rw [he,Finset.sum_subtype S (p := fun j => j ∈ S) (fun _ => Iff.rfl)]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  exact congrArg (fun M => w j s * Matrix.trace M) (U.stabilize hm S s x (.mixed us) k j hs')

theorem row_log_jet (hm : 0 < m) (us : List P) (S : Finset K) (k : ↥S)
    (hs : A.rowSupport m us k ⊆ S) (w : K → Q → ℂ) (s : Q) (x : RootMomentum) :
    ctJet us (ctRootLog (A.base m S s x) (A.spatialPart S s x) k (fun j => w j s)) 0 =
      ∫ t in Icc (0:ℝ) 1, A.rowValue m us k w s x t := by
  rw [ct_root_log_jet (A.base_smooth m S s x) (A.spatial_smooth S s x) us k _ (A.pencil_unit hm S s x)]
  exact setIntegral_congr_fun measurableSet_Icc (fun _ ht => A.row_restricted hm us S k hs w s x ht)

end CTAction
end UV.SectorPlane
