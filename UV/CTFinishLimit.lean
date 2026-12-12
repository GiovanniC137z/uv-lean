import UV.CTFinishShift

/-! Stabilized mixed derivatives of based relative determinants.
Every sufficiently large finite mode restriction gives exactly the same
integrand as a function of *all* the charged, photon and interpolation
variables. There is no interchange of a pointwise cutoff limit with an
improper integral. -/

noncomputable section
open MeasureTheory Matrix Finset Filter
open scoped Matrix.Norms.L2Operator ContDiff Topology

namespace UV.SectorPlane

variable {Q P ι K : Type*} [MeasurableSpace Q] [NormedAddCommGroup P] [NormedSpace ℝ P]
  [Fintype ι] [DecidableEq ι] [DecidableEq K]
local notation "Mat" => Matrix ι ι ℂ

/-- The denominator can depend on every electric source, but is fixed
under variation of the hopping. -/
def ctRelativeJacobi (D T : P → Mat) (d : P → ℂ) (y : P) : ℂ :=
  deriv (fun z : ℂ => (D y + z • T y).det / d y) 0 / ((D y).det / d y)

theorem ctJet_germ {f g : P → ℂ} {y : P} (h : f =ᶠ[𝓝 y] g) (us : List P) :
    ctJet us f y = ctJet us g y := by
  induction us generalizing y with
  | nil => exact h.eq_of_nhds
  | cons v vs ih =>
    have ht : Tendsto (fun t : ℝ => y + t • v) (𝓝 0) (𝓝 y) := by
      have hc : Continuous (fun t : ℝ => y + t • v) := by fun_prop
      simpa only [zero_smul,add_zero] using hc.tendsto 0
    apply Filter.EventuallyEq.deriv_eq
    exact (ht.eventually (eventually_eventually_nhds.mpr h)).mono fun _ he => ih he

theorem ct_relative_jets (D T : P → Mat) {d : P → ℂ} {y : P}
    (hd : ContinuousAt d y) (h0 : d y ≠ 0) (us : List P) :
    ctJet us (ctRelativeJacobi D T d) y = ctJet us (ctJacobi D T) y := by
  apply ctJet_germ
  filter_upwards [hd.eventually_ne h0] with z hz
  rw [ctRelativeJacobi,ctJacobi,deriv_div_const,div_div_div_cancel_right₀ hz]

variable {H : RootedHopping ι} {m : ℝ} {r : Q → ℝ}

namespace CTShift

variable (U : CTShift H m r P K)

theorem mem_needed (w : CTVariation P) (k : K) : k ∈ U.needed w k := by
  induction w with
  | root => simp [needed]
  | insert => simp [needed]
  | add a b ha _ => exact Finset.mem_union_left _ ha
  | neg a ha => exact ha

def density (us : List P) (k : K) : CTField Q ℂ :=
  fun s x => (U.route s x (CTVariation.mixed us) k k).trace

/-- The actual normalized finite determinant at a designated root.
The value assigned to restrictions missing the root is immaterial. -/
def sectionDensity (us : List P) (k : K) (d : Q → RootMomentum → P → ℂ)
    (S : Finset K) : CTField Q ℂ :=
  fun s x => if hk : k ∈ S then
    ctJet us (ctRelativeJacobi (U.restrictD S s x)
      (ctColumn (U.restrictT S s x) ⟨k,hk⟩) (d s x)) 0 else 0

theorem section_eq (hm : 0 < m) (us : List P) (k : K) {d : Q → RootMomentum → P → ℂ}
    (hd : ∀ s x, ContinuousAt (d s x) 0) (h0 : ∀ s x, d s x 0 ≠ 0)
    {S : Finset K} (hs : U.needed (CTVariation.mixed us) k ⊆ S) :
    U.sectionDensity us k d S = U.density us k := by
  funext s x
  have hk := hs (U.mem_needed (CTVariation.mixed us) k)
  have hD : ContDiff ℝ ∞ (U.restrictD S s x) :=
    ct_merge_smooth (M := fun i j : ↥S => U.D i j s x) (fun i j => U.smoothD i j s x)
  have hT : ContDiff ℝ ∞ (U.restrictT S s x) :=
    ct_merge_smooth (M := fun i j : ↥S => U.T i j s x) (fun i j => U.smoothT i j s x)
  rw [sectionDensity,dif_pos hk,ct_relative_jets _ _ (hd s x) (h0 s x),
    ctJacobi_based hD hT us (U.inverse hm S s x).1,U.stabilize hm S s x _ _ _ hs]
  rfl

theorem stabilized (hm : 0 < m) (us : List P) (k : K) {d : Q → RootMomentum → P → ℂ}
    (hd : ∀ s x, ContinuousAt (d s x) 0) (h0 : ∀ s x, d s x 0 ≠ 0) :
    ∀ᶠ S : Finset K in atTop, U.sectionDensity us k d S = U.density us k :=
  (eventually_ge_atTop (U.needed (CTVariation.mixed us) k)).mono fun _ hs =>
    U.section_eq hm us k hd h0 hs

theorem expansion (us : List P) (k : K) : CTCombination (ctLoop H m r) (U.density us k) :=
  ct_chain_trace (U.route_words (CTVariation.mixed us) k k)

end CTShift

variable {E C S : Type*} [Fintype E] [DecidableEq E] [Fintype C] [MeasurableSpace S]
  {n : ℕ} {A : E → Fin n → ℝ}

/-- Arbitrary ambient mode sets and arbitrary finite electric order.
The charged variables are continuous and all interpolation parameters
are integrated jointly with them and the photon momenta. -/
theorem ct_stabilized_graph_absolute [Nonempty ι]
    {v a : ℝ} (hm : 0<m) (c : GradedGaugeCutoff v) (hv : 0<v) (ha : 0<a)
    (B : WilsonIncidenceBasis A) (b : Fin n → OSFourSpace) (line : E → RootedPhotonLine)
    (μ : Measure S) [IsFiniteMeasure μ]
    {t : C → S × (B.Chord → OSFourSpace) → ℝ} (hr : ∀ i, Measurable (t i))
    (hI : ∀ i s, |t i s| ≤ 1) (U : ∀ i, CTShift H m (t i) P K)
    (us : C → List P) (k : C → K) :
    Integrable (UV.wilsonJointFactors (fun s : S × (B.Chord → OSFourSpace) => rootedPhotonProduct B line c a b s.2)
        (fun i => (U i).density (us i) (k i)))
      ((μ.prod (Measure.pi fun _ : B.Chord => volume)).prod (Measure.pi fun _ : C => (volume : Measure RootMomentum))) := by
  have hp := rooted_photon_product B line c hv ha b
  have h (i) := ct_loop_bounds hm (hr i) (hI i) ((U i).expansion (us i) (k i))
  choose M hM using fun i => (h i).2
  exact (UV.wilson_joint_factors_measure (fun _ : C => (volume : Measure RootMomentum))
    (μ.prod (Measure.pi fun _ : B.Chord => volume)) (hp.1.comp measurable_snd) (hp.2.comp_snd μ)
    (fun i => (h i).1) (fun i s => (hM i s).1)
    M (fun i s => (hM i s).2)).1

end UV.SectorPlane
