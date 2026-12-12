import UV.CTFinishContactLemmas

/-! Radial gauge coordinates via auxiliary transfer derivatives.
At fixed path fractions every displacement-coordinate mark is a
directional derivative of an affine Fourier translation. The theorem
allows the translation coefficients to vary measurably with the
parameters; no new decay or moment hypothesis is needed. -/

noncomputable section
open MeasureTheory Matrix Finset
open scoped Matrix.Norms.L2Operator ContDiff

namespace UV.SectorPlane

variable {Q P ι : Type*} [MeasurableSpace Q] [NormedAddCommGroup P] [NormedSpace ℝ P]
  [Fintype ι] [DecidableEq ι]
local notation "Mat" => Matrix ι ι ℂ

theorem ctJet_append {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : P → E) (us vs : List P) (y : P) :
    ctJet (us ++ vs) f y = ctJet us (ctJet vs f) y := by
  induction us generalizing y with
  | nil => rfl
  | cons u us ih => simp only [List.cons_append,ctJet,ih]

theorem ctJet_sum {J : Type*} (S : Finset J) (f : J → P → Mat) (hf : ∀ j, ContDiff ℝ ∞ (f j))
    (us : List P) (y : P) : ctJet us (fun z => ∑ j ∈ S, f j z) y = ∑ j ∈ S, ctJet us (f j) y := by
  classical
  induction S using Finset.induction with
  | empty =>
    simp only [sum_empty]
    cases us with
    | nil => rfl
    | cons => exact ctJet_const _ _ _ _
  | insert j S hj ih =>
    simp only [sum_insert hj]
    rw [ctJet_add (hf j) (ContDiff.sum (f := f) (fun l _ => hf l)),ih]

/-- The coefficients of a translation direction include the signed
fractions of individual segments preceding the marked point. -/
structure CTTranslation (Q P : Type*) [MeasurableSpace Q] [NormedAddCommGroup P] [NormedSpace ℝ P] where
  base : Q → Spatial
  measurable : Measurable base
  slope : Q → P →L[ℝ] Spatial
  count : ℕ
  basis : Fin count → UnitVector Spatial
  coeff : Fin count → P → Q → ℝ
  measurable_coeff : ∀ i v, Measurable (coeff i v)
  bounded : ∀ i v, ∃ M, ∀ s, |coeff i v s| ≤ M
  resolve : ∀ s v, slope s v = ∑ i, coeff i v s • (basis i).val

namespace CTTranslation

variable (L : CTTranslation Q P) (H : RootedHopping ι) {d : ℕ}

def point (s : Q) (x : RootMomentum) (y : P) := x.2 + L.base s + L.slope s y

def kernel (u : Fin d → UnitVector Spatial) (s : Q) (x : RootMomentum) (y : P) : Mat :=
  iteratedFDeriv ℝ d H.symbol (L.point s x y) (fun j => (u j).val)

theorem kernel_smooth (u : Fin d → UnitVector Spatial) (s : Q) (x : RootMomentum) :
    ContDiff ℝ ∞ (L.kernel H u s x) := by
  let V := ContinuousMultilinearMap.apply ℝ (fun _ : Fin d => Spatial) Mat (fun j => (u j).val)
  have h : ContDiff ℝ ∞ H.symbol := H.symbol.smooth ⊤
  have hd : ContDiff ℝ ∞ (iteratedFDeriv ℝ d H.symbol) :=
    h.iteratedFDeriv_right (by simp [← WithTop.coe_natCast,← WithTop.coe_add])
  have hp : ContDiff ℝ ∞ (L.point s x) := contDiff_const.add (L.slope s).contDiff
  exact V.contDiff.comp (hd.comp hp)

theorem kernel_line (u : Fin d → UnitVector Spatial) (s : Q) (x : RootMomentum) (y v : P) :
    HasDerivAt (fun t : ℝ => L.kernel H u s x (y+t • v))
      (∑ i, L.coeff i v s • L.kernel H (Fin.cons (L.basis i) u) s x y) 0 := by
  let V := ContinuousMultilinearMap.apply ℝ (fun _ : Fin d => Spatial) Mat (fun j => (u j).val)
  let p := L.point s x
  have hd := (H.symbol.smooth (d+1)).differentiable_iteratedFDeriv (m := d) (by exact_mod_cast Nat.lt_succ_self d)
  have hp : HasDerivAt (fun t : ℝ => p (y+t • v)) (L.slope s v) 0 := by
    have hline : HasDerivAt (fun t : ℝ => p y+t • L.slope s v) (L.slope s v) 0 := by
      simpa using ((hasDerivAt_id (0:ℝ)).smul_const (L.slope s v)).const_add (p y)
    simpa only [p,point,map_add,map_smul,add_assoc] using hline
  have h' := V.hasFDerivAt.comp_hasDerivAt 0
    ((hd (p (y+(0:ℝ) • v))).hasFDerivAt.comp_hasDerivAt 0 hp)
  have he (i : Fin L.count) : L.kernel H (Fin.cons (L.basis i) u) s x y =
      V (fderiv ℝ (iteratedFDeriv ℝ d H.symbol) (p y) (L.basis i).val) := by
    rw [kernel,iteratedFDeriv_succ_apply_left,Fin.cons_zero]
    rfl
  simp only [he]
  simpa only [L.resolve s v,map_sum,map_smul,zero_smul,add_zero] using h'

def mark (u : Fin d → UnitVector Spatial) (a : P → ℝ) (s : Q) (x : RootMomentum) (y : P) : Mat :=
  a y • L.kernel H u s x y

theorem mark_smooth (u : Fin d → UnitVector Spatial) {a : P → ℝ} (ha : ContDiff ℝ ∞ a)
    (s : Q) (x : RootMomentum) :
    ContDiff ℝ ∞ (L.mark H u a s x) := ha.smul (L.kernel_smooth H u s x)

theorem mark_line (u : Fin d → UnitVector Spatial) {a : P → ℝ} (ha : ContDiff ℝ ∞ a)
    (s : Q) (x : RootMomentum) (v : P) :
    ctJet [v] (L.mark H u a s x) = fun y =>
      (∑ i, (L.coeff i v s:ℂ) • L.mark H (Fin.cons (L.basis i) u) a s x y) +
        L.mark H u (ctJet [v] a) s x y := by
  funext y
  have h : DifferentiableAt ℝ (fun t : ℝ => a (y+t • v)) 0 :=
    (ha.differentiable (by simp)).differentiableAt.comp 0 (by fun_prop)
  have hd := (h.hasDerivAt.smul (L.kernel_line H u s x y v)).deriv
  simpa only [ctJet,mark,zero_smul,add_zero,Finset.smul_sum,Complex.coe_smul,
    smul_comm (a y),Pi.smul_def] using hd


/-- Arbitrarily many source and auxiliary displacement derivatives
give a finite superposition of translated Wilson matrices. The extra
Wilson directions have zero transfer so that their fractions integrate
to one. Each direction remains an actual unit vector. -/
theorem mark_jets (vs : List P) (u : Fin d → UnitVector Spatial) {a : P → ℝ}
    (ha : ContDiff ℝ ∞ a) :
    CTCombination (ctRoot H) (fun s x => ctJet vs (L.mark H u a s x) 0) := by
  induction vs using List.reverseRecOn generalizing d a with
  | nil =>
    let w : RootWilsonRoute Q :=
      ⟨d,u,L.base,fun _ _ => 0,L.measurable,fun _ => measurable_const⟩
    have h : CTCombination (ctRoot H) (fun s x => (a 0:ℂ) • ctRoot H w s x) :=
      (CTCombination.atom w).scale (fun _ => (a 0:ℂ)) measurable_const ‖(a 0:ℂ)‖ (fun _ => le_rfl)
    convert h using 1
    funext s x
    simp [ctJet,mark,kernel,point,ctRoot,w,RootWilsonRoute.value,gradedWilsonMark]
  | append_singleton vs v ih =>
    let J := fun i => L.mark H (Fin.cons (L.basis i) u) a
    let F := fun s x i y => (L.coeff i v s:ℂ) • J i s x y
    have hf (s : Q) (x : RootMomentum) (i : Fin L.count) : ContDiff ℝ ∞ (F s x i) :=
      (L.mark_smooth H _ ha s x).const_smul _
    have he (s : Q) (x : RootMomentum) :
        ctJet (vs ++ [v]) (L.mark H u a s x) 0 =
          (∑ i, (L.coeff i v s:ℂ) • ctJet vs (J i s x) 0) +
          ctJet vs (L.mark H u (ctJet [v] a) s x) 0 := by
      rw [ctJet_append,L.mark_line H u ha]
      change ctJet vs (fun y => (∑ i, F s x i y) + L.mark H u (ctJet [v] a) s x y) 0 = _
      rw [ctJet_add (ContDiff.sum (f := F s x) (fun i _ => hf s x i))
        (L.mark_smooth H u (ctJet_smooth ha [v]) s x),ctJet_sum _ _ (hf s x)]
      simp only [F,ctJet_factor]
    simp only [he]
    refine CTCombination.add ?_ (ih u (ctJet_smooth ha [v]))
    apply CTCombination.sum Finset.univ (f := fun i s x => (L.coeff i v s:ℂ) • ctJet vs (J i s x) 0)
    intro i
    obtain ⟨M,hM⟩ := L.bounded i v
    exact (ih (Fin.cons (L.basis i) u) ha).scale (fun s => (L.coeff i v s:ℂ))
      (Complex.continuous_ofReal.measurable.comp (L.measurable_coeff i v)) M
      (fun s => by simpa using hM s)

end CTTranslation
end UV.SectorPlane
