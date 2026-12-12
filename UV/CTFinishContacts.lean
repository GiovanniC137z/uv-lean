import UV.CTFinishMoving

/-! Elementary source construction. Each contact is a smooth electric
source coefficient multiplying one translated Wilson matrix or the
temporal identity, with an optional bounded photon-dependent amplitude.
The coefficient need not be linear, so this includes genuine multiple
marks at one vertex. -/

noncomputable section
open MeasureTheory Matrix Finset
open scoped Matrix.Norms.L2Operator ContDiff

namespace UV.SectorPlane

variable {Q P ι A B : Type*} [MeasurableSpace Q] [NormedAddCommGroup P] [NormedSpace ℝ P]
  [Fintype ι] [DecidableEq ι]
local notation "Mat" => Matrix ι ι ℂ

omit [Fintype ι] [DecidableEq ι] in
theorem CTCombination.map {F : A → CTField Q Mat} {G : B → CTField Q Mat} {f}
    (hf : CTCombination F f) (j : A → B) (hj : ∀ a, F a = G (j a)) :
    CTCombination G f := by
  induction hf with
  | zero => exact .zero
  | atom a => rw [hj a]; exact .atom _
  | add _ _ ha hb => exact ha.add hb
  | scale u hu K hK _ ih => exact ih.scale u hu K hK

/-- Concrete source polynomials are built by taking the amplitude
to be a product of the marked source coordinates. Subtracting the
unmarked value in the moving case also allows a *pure* change in the
free momentum, with a constant amplitude. This generates coordinate
derivatives on dressed carriers as well as on marked hops. -/
inductive CTContacts (F : A → CTField Q Mat) : CTField Q (P → Mat) → Prop where
  | zero : CTContacts F (fun _ _ _ => 0)
  | mark (a : A) (p : P → ℂ) (hp : ContDiff ℝ ∞ p) (h0 : p 0 = 0) :
      CTContacts F (fun s x y => p y • F a s x)
  | moving (H : RootedHopping ι) (L : CTTranslation Q P) {d : ℕ} (u : Fin d → UnitVector Spatial)
      (a : P → ℝ) (ha : ContDiff ℝ ∞ a) (e : RootWilsonRoute Q → A)
      (he : ∀ w, ctRoot H w = F (e w)) :
      CTContacts F (fun s x y => L.mark H u a s x y + -L.mark H u a s x 0)
  | add {f g} : CTContacts F f → CTContacts F g → CTContacts F (fun s x y => f s x y + g s x y)
  | scale {f} (u : Q → ℂ) (hu : Measurable u) (K : ℝ) (hK : ∀ s, ‖u s‖ ≤ K) :
      CTContacts F f → CTContacts F (fun s x y => u s • f s x y)

namespace CTContacts

variable {F : A → CTField Q (Matrix ι ι ℂ)} {f : CTField Q (P → Matrix ι ι ℂ)}

theorem smooth (h : CTContacts F f) (s : Q) (x : RootMomentum) :
    ContDiff ℝ ∞ (f s x) := by
  induction h with
  | zero => exact contDiff_const
  | mark a _ hp _ => exact ((ContinuousLinearMap.toSpanSingleton ℂ (F a s x)).restrictScalars ℝ).contDiff.comp hp
  | moving H L u _ ha _ _ => exact (L.mark_smooth H u ha _ _).add contDiff_const
  | add _ _ ha hb => exact ha.add hb
  | scale u _ _ _ _ ih => exact ih.const_smul (u s)

theorem unmarked (h : CTContacts F f) (s : Q) (x : RootMomentum) : f s x 0 = 0 := by
  induction h with
  | zero => rfl
  | mark _ _ _ h0 => simp [h0]
  | moving _ _ _ _ _ _ _ => exact add_neg_cancel _
  | add _ _ ha hb => simp [ha,hb]
  | scale _ _ _ _ _ ih => simp [ih]

theorem jets (h : CTContacts F f) (vs : List P) :
    CTCombination F (fun s x => ctJet vs (f s x) 0) := by
  induction h with
  | zero =>
    cases vs with
    | nil => exact .zero
    | cons v vs => simp only [ctJet_const]; exact .zero
  | mark a p hp _ =>
    simp only [ctJet_amp hp]
    exact (CTCombination.atom a).scale (fun _ => ctJet vs p 0) measurable_const ‖ctJet vs p 0‖ (fun _ => le_rfl)
  | moving H L u a ha e he =>
    cases vs with
    | nil => simp only [ctJet,add_neg_cancel]; exact .zero
    | cons v vs =>
      convert (L.mark_jets H (v::vs) u ha).map e he using 1
      funext s x
      rw [ctJet_add (L.mark_smooth H u ha s x) contDiff_const,ctJet_const,add_zero]
  | add ha hb ia ib =>
    simp only [fun s x => ctJet_add (ha.smooth s x) (hb.smooth s x)]
    exact ia.add ib
  | scale u hu K hK _ ih =>
    simp only [ctJet_factor]
    exact ih.scale u hu K hK

theorem map {G : B → CTField Q Mat} (h : CTContacts F f) (j : A → B) (hj : ∀ a, F a = G (j a)) :
    CTContacts G f := by
  induction h with
  | zero => exact .zero
  | mark a p hp h0 => rw [hj a]; exact .mark _ _ hp h0
  | moving H L u a ha e he => exact .moving H L u a ha (j ∘ e) (fun w => (he w).trans (hj _))
  | add _ _ ha hb => exact ha.add hb
  | scale u hu K hK _ ih => exact ih.scale u hu K hK

end CTContacts

/-- Unmarked translated hopping is exactly the order-zero Wilson route. -/
theorem ct_unmarked_hopping (H : RootedHopping ι) (d : Q → RootMomentum) (hd : Measurable d) :
    CTCombination (ctRoot H) (fun s x => H.symbol (x+d s).2) := by
  let w : RootWilsonRoute Q :=
    ⟨0,Fin.elim0,fun s => (d s).2,Fin.elim0,measurable_snd.comp hd,fun j => Fin.elim0 j⟩
  convert CTCombination.atom (F := ctRoot H) w using 1
  funext s x
  simp [ctRoot,w,RootWilsonRoute.value,gradedWilsonMark,iteratedFDeriv_zero_apply]

end UV.SectorPlane
