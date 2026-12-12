import UV.CTPreparedTorus

/-! The original two Fourier denominators and the two measured incidences
of each line. Neither primitive has been taken in absolute value. -/
noncomputable section
open MeasureTheory Finset
namespace UV.SectorPlane.CTSew
variable {J : Type*} {n : ℕ} {v₀ : ℝ}

abbrev Edge (n : ℕ) (J : Type*) := Fin n ⊕ J

def bare (δ : Fin 3 → ℝ) (x : OrderedTorusTransfer) (l : GradedPhotonLine) :=
  let p := orderedTorusMomentum δ x.1
  if x.1=0 then 0 else
    match l with
    | .transverse i j => orderedSpatialProjector i j p / (x.2^2+‖p‖^2)
    | .coulomb .. => 1 / ‖p‖^2

def incidence (c : GradedGaugeCutoff v₀) (δ : Fin 3 → ℝ) (a : ℝ)
    (x : OrderedTorusTransfer) (l : GradedPhotonLine) (side : Bool) :=
  let r := ‖orderedTorusMomentum δ x.1‖
  Real.exp (-(a*r)) * match l with
    | .transverse .. => 1
    | .coulomb i j => if side then i.factor c r x.2 else j.factor c r (-x.2)

theorem both (c : GradedGaugeCutoff v₀) (δ : Fin 3 → ℝ) (a : ℝ)
    (x : OrderedTorusTransfer) (l : GradedPhotonLine) :
    l.value c δ a x=bare δ x l * ∏ s,incidence c δ a x l s := by
  have e (r : ℝ) : Real.exp (-(2*a*r)) = Real.exp (-(a*r))*Real.exp (-(a*r)) := by
    rw [←Real.exp_add]; congr 1; ring
  by_cases h : x.1=0
  · cases l <;> simp [bare,GradedPhotonLine.value,orderedTorusTransverse,h]
  · cases l <;> simp [bare,GradedPhotonLine.value,orderedTorusTransverse,h,incidence,e] <;> ring

variable (c : GradedGaugeCutoff v₀) (δ : Fin 3 → ℝ) (a : ℝ)
    (src dst : Fin n → Option (Fin n)) (u v : J → Option (Fin n)) (b : Fin n → OrderedTorusTransfer)
    (tree : Fin n → GradedPhotonLine) (chord : J → GradedPhotonLine)

def label := Sum.elim tree chord

variable [Fintype J]
def flow (q : GradedChordSpace J) := Sum.elim (orderedTorusTreeFlow src dst u v b q) q

def factors (q : GradedChordSpace J) (i : Edge n J × Bool) :=
  incidence c δ a (flow src dst u v b q i.1) (label tree chord i.1) i.2

def covariance (q : GradedChordSpace J) : ℂ :=
  ((∏ i : Edge n J, bare δ (flow src dst u v b q i) (label tree chord i) : ℝ):ℂ)

theorem line_product (q : GradedChordSpace J) :
    gradedPhotonWord c δ a src dst u v b tree chord q =
      covariance δ src dst u v b tree chord q *
      ((∏ i,factors c δ a src dst u v b tree chord q i : ℝ) : ℂ) := by
  rw [covariance,←Complex.ofReal_mul,Fintype.prod_prod_type,←prod_mul_distrib,Fintype.prod_sum_type]
  simp only [gradedPhotonWord,factors,flow,label,Sum.elim_inl,Sum.elim_inr,both]

end UV.SectorPlane.CTSew
