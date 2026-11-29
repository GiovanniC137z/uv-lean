import UV.ContinueTwoBandGradedFourierLink
import UV.ContinueTwoBandGradedWilsonTrace

/-! Routed graded matter words on the locked spatial torus. Spatial
shifts and unit polarizations can depend on every discrete photon
momentum. The signed carrier shifts may be arbitrary measurable
functions of all independent photons. -/

noncomputable section
open Matrix MeasureTheory MeasureTheory.Measure Finset
open scoped Matrix.Norms.L2Operator SchwartzMap

namespace UV.SectorPlane

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "Mat" => Matrix ι ι ℂ
local instance gradedSlotMeasurable : MeasurableSpace Mat := borel _
local instance gradedSlotBorel : BorelSpace Mat := ⟨rfl⟩

structure GradedMatterModel (ι : Type*) [Fintype ι] [DecidableEq ι] where
  mass : ℝ
  mass_pos : 0<mass
  spacing : Fin 3 → ℝ
  spacing_pos : ∀ i,0<spacing i
  carrier : Spatial → GradedHopping ι
  grading : Matrix ι ι ℂ
  fixed : ∀ k,(carrier k).beta=grading
  symbol : 𝓢(Spatial,Matrix ι ι ℂ)
  hopping : ∀ k,(carrier k).hop=symbol k

abbrev GradedChargedLoop := ℝ × (ℤ × ℤ × ℤ)
def gradedChargedMeasure : Measure GradedChargedLoop := volume.prod count
instance : SigmaFinite gradedChargedMeasure := inferInstanceAs (SigmaFinite (volume.prod (count : Measure (ℤ × ℤ × ℤ))))

def GradedMatterModel.momentum (M : GradedMatterModel ι) := repairTorusMomentum (M.spacing 0) (M.spacing 1) (M.spacing 2)

structure GradedVertexRoute (S : Type*) (d : ℕ) where
  direction : S → Fin d → UnitVector Spatial
  base : S → Spatial
  photon : S → Fin d → Spatial

def GradedVertexRoute.mark {S : Type*} {d : ℕ} (w : GradedVertexRoute S d) (f : 𝓢(Spatial,Mat)) (s : S) (k : Spatial) :=
  gradedWilsonMark f (w.direction s) (w.base s) (w.photon s) k

structure GradedCarrierRoute (Q S : Type*) [MeasurableSpace Q] where
  frequency : ℕ → Q → ℝ
  measurable : ∀ j, Measurable (frequency j)
  shift : ℕ → S → Spatial

structure GradedVertexWord (S : Type*) where
  spatial : ℕ → Bool
  order : ℕ → ℕ
  route : (j : ℕ) → GradedVertexRoute S (order j)

def GradedVertexWord.vertex {S : Type*} (W : GradedVertexWord S) (f : 𝓢(Spatial,Mat)) (j : ℕ) (s : S) (k : Spatial) : Mat :=
  if W.spatial j then (W.route j).mark f s k else 1

def GradedVertexWord.cap {S : Type*} (W : GradedVertexWord S) (f : 𝓢(Spatial,Mat)) (j : ℕ) : ℝ :=
  max 1 (SchwartzMap.seminorm ℝ 0 (W.order j) f)

variable [Nonempty ι]

theorem GradedVertexWord.vertex_bound {S : Type*} (W : GradedVertexWord S) (M : GradedMatterModel ι)
    (j : ℕ) (s : S) (x : Spatial) : ‖W.vertex M.symbol j s x‖ ≤ W.cap M.symbol j := by
  obtain ⟨_,_,hh⟩ := graded_wilson_lattice_bounds (M.spacing_pos 0) (M.spacing_pos 1) (M.spacing_pos 2) M.symbol (W.order j)
  unfold vertex cap
  split_ifs
  · exact ((hh _ _ _).1 x).trans (le_max_right _ _)
  · simp

variable {Q S : Type*} [MeasurableSpace Q]

/-- The three possible structures of a dressed loop. The mixed word records
which occurrence supplies spatial summability; the contact carries its
actual Wilson derivative and the closed scalar term uses onsite normalization. -/
inductive GradedClosedWord (Q S : Type*) [MeasurableSpace Q] where
  | relative (n : ℕ) (R : GradedCarrierRoute Q S)
  | mixed (r j : ℕ) (R : GradedCarrierRoute Q S) (V : GradedVertexWord S)
      (member : j ∈ range (r+2)) (spatial : V.spatial j=true)
  | contact (d : ℕ) (R : GradedCarrierRoute Q S) (V : GradedVertexRoute S d)

def GradedClosedWord.value (L : GradedClosedWord Q S) (M : GradedMatterModel ι)
    (q : Q) (s : S) (x : GradedChargedLoop) : ℂ :=
  match L with
  | .relative n R => gradedRelativeTrace (fun j => M.carrier (M.momentum x.2+R.shift j s)) M.mass
      (fun j => R.frequency j q) n x.1
  | .mixed r _ R V _ _ => (gradedMixedProduct (fun j => M.carrier (M.momentum x.2+R.shift j s))
      (fun j => V.vertex M.symbol j s (M.momentum x.2)) M.mass (fun j => R.frequency j q) x.1 (r+2)).trace
  | .contact _ R V => ((M.carrier (M.momentum x.2+R.shift 0 s)).resolvent M.mass (x.1+R.frequency 0 q)*
      V.mark M.symbol s (M.momentum x.2)).trace

theorem GradedClosedWord.uniform (L : GradedClosedWord Q S) (M : GradedMatterModel ι) :
    ∃ B : ℝ, 0≤B ∧ ∀ q s, Integrable (L.value M q s) gradedChargedMeasure ∧
      (∫ x, ‖L.value M q s x‖ ∂gradedChargedMeasure) ≤ B := by
  let h := M.spacing_pos
  cases L with
  | relative n R =>
    obtain ⟨B,hB,hh⟩ := graded_relative_schwartz_lattice M.mass_pos (h 0) (h 1) (h 2) M.carrier M.symbol M.hopping
    refine ⟨(Fintype.card ι:ℝ)*(max 1 M.mass⁻¹)^n*(Real.pi/M.mass)*(n*B),?_,fun q s => hh _ _ _⟩
    have hm := M.mass_pos; positivity
  | mixed r j R V hj hs =>
    obtain ⟨B,hB,hh⟩ := graded_wilson_mixed_trace M.mass_pos (h 0) (h 1) (h 2) M.symbol (V.order j) r j hj (V.cap M.symbol)
    refine ⟨B,hB,fun q s => hh (fun i k => M.carrier (M.momentum k+R.shift i s))
      (fun i k => V.vertex M.symbol i s (M.momentum k)) _ ((V.route j).direction s) ((V.route j).base s) ((V.route j).photon s)
      (fun k => by simp [GradedVertexWord.vertex,hs,GradedVertexRoute.mark,GradedMatterModel.momentum])
      (fun i _ k => V.vertex_bound M i s _)⟩
  | contact d R V =>
    obtain ⟨B,hB,hh⟩ := graded_wilson_contact_trace M.mass_pos (h 0) (h 1) (h 2) M.carrier M.grading M.fixed M.symbol M.hopping d
    exact ⟨B,hB,fun q s => hh _ _ _ _ _⟩

omit [Nonempty ι] in
theorem graded_resolvent_measurable {Y K : Type*} [MeasurableSpace Y] [MeasurableSpace K]
    [Countable K] [MeasurableSingletonClass K] (A : K → GradedHopping ι) {m : ℝ} (hm : 0<m)
    {idx : Y → K} (hi : Measurable idx) {ξ : Y → ℝ} (hξ : Measurable ξ) :
    Measurable (fun y => (A (idx y)).resolvent m (ξ y)) := by
  let F := fun p : ℝ × K => (A p.2).resolvent m p.1
  have hF : Measurable F := by
    refine measurable_from_prod_countable_left (f := F) (fun k => ?_)
    change Measurable ((A k).resolvent m)
    exact (A k).resolvent_continuous hm |>.measurable
  change Measurable (F ∘ fun y => (ξ y,idx y))
  exact hF.comp (hξ.prodMk hi)

variable [MeasurableSpace S] [Countable S] [MeasurableSingletonClass S]

omit [Nonempty ι] in
theorem GradedClosedWord.measurable (L : GradedClosedWord Q S) (M : GradedMatterModel ι)
    {idx : Q → S} (hidx : Measurable idx) : Measurable (fun p : Q × GradedChargedLoop => L.value M p.1 (idx p.1) p.2) := by
  let K := S × (ℤ × ℤ × ℤ)
  let Y := Q × GradedChargedLoop
  let i := fun p : Y => (idx p.1,p.2.2)
  have hi : Measurable i := (hidx.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd)
  let t := fun (R : GradedCarrierRoute Q S) (j : ℕ) (p : Y) => p.2.1+R.frequency j p.1
  have ht (R j) : Measurable (t R j) := (measurable_fst.comp measurable_snd).add ((R.measurable j).comp measurable_fst)
  let A := fun (R : GradedCarrierRoute Q S) (j : ℕ) (k : K) => M.carrier (M.momentum k.2+R.shift j k.1)
  have tr : Measurable (Matrix.trace : Mat → ℂ) := continuous_id.matrix_trace.measurable
  cases L with
  | relative n R =>
    have hh (a : ℝ) (n : ℕ) : Measurable (fun p : Y => gradedScalarProduct (fun j => A R j (i p)) M.mass a (fun j => R.frequency j p.1) p.2.1 n) := by
      induction n with
      | zero => exact measurable_const
      | succ n ih => exact ih.mul (graded_resolvent_measurable (fun k => (A R n k).scale a) M.mass_pos hi (ht R n))
    exact tr.comp ((hh 1 n).sub (hh 0 n))
  | mixed r j R V _ _ =>
    let W := fun j (k : K) => V.vertex M.symbol j k.1 (M.momentum k.2)
    have hW (j) : Measurable (fun p => W j (i p)) := (measurable_of_countable (W j)).comp hi
    have hh (n : ℕ) : Measurable (fun p : Y => gradedMixedProduct (fun j => A R j (i p)) (fun j => W j (i p)) M.mass
        (fun j => R.frequency j p.1) p.2.1 n) := by
      induction n with
      | zero => exact measurable_const
      | succ n ih => exact ih.mul ((graded_resolvent_measurable (A R n) M.mass_pos hi (ht R n)).mul (hW n))
    exact tr.comp (hh _)
  | contact d R V =>
    let W := fun k : K => V.mark M.symbol k.1 (M.momentum k.2)
    let Ψ := fun p : Y => (A R 0 (i p)).resolvent M.mass (t R 0 p)*W (i p)
    have hL : Measurable Ψ := (graded_resolvent_measurable (A R 0) M.mass_pos hi (ht R 0)).mul
      ((measurable_of_countable W).comp hi)
    exact tr.comp hL

end UV.SectorPlane
