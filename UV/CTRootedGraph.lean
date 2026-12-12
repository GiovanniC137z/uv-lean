import UV.CTRootedSource

/-! The rooted, based determinant coefficients themselves in the spatial
continuum. The existence of the limit in the definition of the bare
coefficient is proved by eventual equality. All chord and circulation
variables are retained in the absolute-integrability conclusion. -/

noncomputable section
open Matrix MeasureTheory Filter Set
open scoped Matrix.Norms.L2Operator Topology

namespace UV.SectorPlane

variable {Q P ι K : Type*} [MeasurableSpace Q] [NormedAddCommGroup P] [NormedSpace ℝ P]
  [Fintype ι] [DecidableEq ι] [DecidableEq K]

namespace CTRootedSource

variable (U : CTRootedSource Q P K) (H : RootedHopping ι) {m : ℝ}

def finiteCoefficient (m : ℝ) (us : List P) (k : K) (X : ThinCurrentPlane)
    (s : Q) (x : RootMomentum) (t : ℝ) (S : Finset K) :=
  if hk : k ∈ S then
    ctJet us ((U.action H).positionSlice m S ⟨k,hk⟩ X s x t) 0
  else 0

def bareCoefficient (m : ℝ) (us : List P) (k : K) (X : ThinCurrentPlane)
    (s : Q) (x : RootMomentum) (t : ℝ) :=
  limUnder atTop (U.finiteCoefficient H m us k X s x t)

theorem bare_eq (hm : 0 < m) (us : List P) (k : K) (X : ThinCurrentPlane)
    (s : Q) (x : RootMomentum) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    U.bareCoefficient H m us k X s x t =
      (U.action H).rowValue m us k ((U.action H).pointWeight X k) s x t := by
  unfold bareCoefficient
  apply Tendsto.limUnder_eq
  apply tendsto_const_nhds.congr'
  filter_upwards [(U.action H).localized_stabilization hm us k] with S hs
  rw [finiteCoefficient,dif_pos hs.1,(hs.2 hs.1 X s x).1 t ht]

/-- The coefficient limit commutes with the entire hopping integral
and the mixed derivative of the based logarithm. There is a single
sufficient mode set for all values of s, x and X. -/
theorem prepared_coefficient (hm : 0 < m) (us : List P) (k : K) :
    ∀ᶠ S : Finset K in atTop, k ∈ S ∧ ∀ hk : k ∈ S, ∀ X s x,
      (∀ t ∈ Icc (0:ℝ) 1, U.finiteCoefficient H m us k X s x t S = U.bareCoefficient H m us k X s x t) ∧
      ctJet us (fun y => ∫ t in Icc (0:ℝ) 1, (U.action H).positionSlice m S ⟨k,hk⟩ X s x t y) 0 =
        ∫ t in Icc (0:ℝ) 1, U.bareCoefficient H m us k X s x t := by
  filter_upwards [(U.action H).localized_stabilization hm us k] with S hs
  refine ⟨hs.1,fun hk X s x => ⟨?_,?_⟩⟩
  · intro t ht
    rw [finiteCoefficient,dif_pos hk,U.bare_eq H hm us k X s x ht,(hs.2 hk X s x).1 t ht]
  · rw [(hs.2 hk X s x).2]
    exact setIntegral_congr_fun measurableSet_Icc (fun _ ht => (U.bare_eq H hm us k X s x ht).symm)

/-- The operator used in the actual normalized determinant has the
filled-vacuum Green function as its free diagonal inverse. -/
theorem prepared_free_inverse (hm : 0 < m) (S : Finset K) (s : Q) (x : RootMomentum)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    let A := U.action H
    (ctPencil (A.base m S s x) (A.spatialPart S s x) t 0)⁻¹ =
      Matrix.blockDiagonal fun j : ↥S =>
        let p := x + U.shift j s
        ∫ u, ctCarrierWave p.1 u • ((H.data p.2).scale t).vacuumPropagator m u := by
  intro A
  let F := A.source m (r := fun _ => t) measurable_const
    (fun _ => by rw [abs_of_nonneg ht.1]; exact ht.2)
  change (F.restrictD S s x 0)⁻¹ = _
  rw [(F.inverse hm S s x).2]
  congr 1
  funext j
  exact (((H.data (x + U.shift j s).2).scale t).vacuum_fourier hm _).2.symm

theorem bare_soft (hm : 0 < m) (us : List (Option OSFourSpace × P)) (k : K)
    (X : ThinCurrentPlane) (s : Q) (x : RootMomentum) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    U.bareCoefficient H m (us.map fun u => ctSoft u.1 • u.2) k X s x t =
      (us.map fun u => ctSoft u.1).prod • U.bareCoefficient H m (us.map Prod.snd) k X s x t := by
  rw [U.bare_eq H hm _ k X s x ht,U.bare_eq H hm _ k X s x ht]
  exact (U.action H).position_soft hm us k X s x t

theorem bare_words (hm : 0 < m) {r : Q → ℝ} (hr : Measurable r) (hI : ∀ s, r s ∈ Icc (0:ℝ) 1)
    (us : List P) (k : K) (X : ThinCurrentPlane) :
    CTCombination (ctLoop H m r)
      (fun s x => U.bareCoefficient H m us k X s x (r s)) := by
  simp only [fun s x => U.bare_eq H hm us k X s x (hI s)]
  exact (U.action H).position_words hr hI us k X

end CTRootedSource

variable {E C S : Type*} [Fintype E] [DecidableEq E] [Fintype C] [MeasurableSpace S]
  {n : ℕ} {A : E → Fin n → ℝ}

def ctPointGraph (H : RootedHopping ι) (m : ℝ) {v : ℝ} (c : GradedGaugeCutoff v) (a : ℝ)
    (B : WilsonIncidenceBasis A) (b : Fin n → OSFourSpace) (line : E → RootedPhotonLine)
    (r : C → S × (B.Chord → OSFourSpace) → ℝ)
    (U : C → CTRootedSource (S × (B.Chord → OSFourSpace)) P K)
    (k : C → K) (X : C → ThinCurrentPlane) (us : C → List P) :=
  UV.wilsonJointFactors (fun s : S × (B.Chord → OSFourSpace) => rootedPhotonProduct B line c a b s.2)
    (fun i s x => (U i).bareCoefficient H m (us i) (k i) (X i) s x (r i s))

theorem ct_point_graph_absolute [Nonempty ι] (H : RootedHopping ι)
    {m v a : ℝ} (hm : 0<m) (c : GradedGaugeCutoff v) (hv : 0<v) (ha : 0<a)
    (B : WilsonIncidenceBasis A) (b : Fin n → OSFourSpace) (line : E → RootedPhotonLine)
    (μ : Measure S) [IsFiniteMeasure μ]
    {r : C → S × (B.Chord → OSFourSpace) → ℝ} (hr : ∀ i, Measurable (r i))
    (hI : ∀ i s, r i s ∈ Icc (0:ℝ) 1)
    (U : C → CTRootedSource (S × (B.Chord → OSFourSpace)) P K)
    (k : C → K) (X : C → ThinCurrentPlane) (us : C → List P) :
    Integrable (ctPointGraph H m c a B b line r U k X us)
      ((μ.prod (Measure.pi fun _ : B.Chord => volume)).prod (Measure.pi fun _ : C => (volume : Measure RootMomentum))) := by
  have hp := rooted_photon_product B line c hv ha b
  have h (i) := ct_loop_bounds hm (hr i) (fun s => by rw [abs_of_nonneg (hI i s).1]; exact (hI i s).2)
    ((U i).bare_words H hm (hr i) (hI i) (us i) (k i) (X i))
  choose M hM using fun i => (h i).2
  exact (UV.wilson_joint_factors_measure (fun _ : C => (volume : Measure RootMomentum))
    (μ.prod (Measure.pi fun _ : B.Chord => volume)) (hp.1.comp measurable_snd) (hp.2.comp_snd μ)
    (fun i => (h i).1) (fun i s => (hM i s).1)
    M (fun i s => (hM i s).2)).1

theorem ct_point_graph_soft (H : RootedHopping ι)
    {m v a : ℝ} (hm : 0<m) (c : GradedGaugeCutoff v)
    (B : WilsonIncidenceBasis A) (b : Fin n → OSFourSpace) (line : E → RootedPhotonLine)
    {r : C → S × (B.Chord → OSFourSpace) → ℝ} (hI : ∀ i s, r i s ∈ Icc (0:ℝ) 1)
    (U : C → CTRootedSource (S × (B.Chord → OSFourSpace)) P K)
    (k : C → K) (X : C → ThinCurrentPlane) (us : C → List (Option OSFourSpace × P)) (z) :
    ctPointGraph H m c a B b line r U k X (fun i => (us i).map fun u => ctSoft u.1 • u.2) z =
      (∏ i, ((((us i).map fun u => ctSoft u.1).prod : ℝ) : ℂ)) *
        ctPointGraph H m c a B b line r U k X (fun i => (us i).map Prod.snd) z := by
  simp only [ctPointGraph,UV.wilsonJointFactors,
    fun i s x => (U i).bare_soft H hm (us i) (k i) (X i) s x (hI i s),Complex.real_smul,Finset.prod_mul_distrib]
  ring

end UV.SectorPlane
