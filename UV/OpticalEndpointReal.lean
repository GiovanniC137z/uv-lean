import UV.OpticalEndpointVacuum

/-! A real hopping profile has a strictly positive onsite-relative diagonal. The sign is fixed at the incoming boundary and the flux excludes a zero. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open Real

set_option maxHeartbeats 1600000

namespace Flow

def mirror : Pair →L[ℝ] Pair :=
  (Complex.conjCLE.toContinuousLinearMap.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)).prod
    (Complex.conjCLE.toContinuousLinearMap.comp (ContinuousLinearMap.snd ℝ ℂ ℂ))

theorem mirror_pair (z : Pair) : mirror z=(conj z.1,conj z.2) := rfl
theorem mirror_drive (m : ℝ) {w : ℂ} (h : conj w=w) (z : Pair) :
    mirror (drive m w z)=drive m w (mirror z) := by
  change (conj (-(m:ℂ)*z.1+w*z.2),conj (conj w*z.1+(m:ℂ)*z.2)) =
    (-(m:ℂ)*conj z.1+w*conj z.2,conj w*conj z.1+(m:ℂ)*conj z.2)
  simp only [h,map_add,map_mul,map_neg,Complex.conj_ofReal]

variable {V : ℝ→ℂ} {m t : ℝ}

theorem real_iter (m : ℝ) (v : Continuous V) (h : ∀ s,conj (V s)=V s) (n : ℕ) (t : ℝ) :
    mirror (iter m V n t)=iter m V n t := by
  induction n generalizing t with
  | zero => simp [iter,mirror_pair]
  | succ n ih =>
    rw [iter,←mirror.intervalIntegral_comp_comm ((driven m v (iter_ct m V v n)).intervalIntegrable 0 t)]
    simp_rw [mirror_drive m (h _),ih]

theorem real_y (m : ℝ) (v : Continuous V) (h : ∀ s,conj (V s)=V s) (t : ℝ) :
    ((y m V t).re:ℂ)=y m V t := by
  have a := (series_sum m v t).mapL mirror
  simp_rw [real_iter m v h] at a
  have e := congrArg Prod.snd (a.unique (series_sum m v t))
  change conj (y m V t)=y m V t at e
  have i := congrArg Complex.im e
  rw [Complex.conj_im] at i
  exact Complex.ext rfl (show (0:ℝ)=(y m V t).im by linarith)

theorem diagonal_pos (hm : 0<m) (v : Continuous V) (h : ∀ s,conj (V s)=V s) (ht : 0≤t) :
    1≤(diagonal m V t).re ∧ ((diagonal m V t).re:ℂ)=diagonal m V t := by
  have p : 0<(y m V t).re := by
    by_contra! b
    have c : Continuous (fun s=>(y m V s).re) :=
      Complex.continuous_re.comp (series_ct m v).snd
    obtain ⟨s,hs,e⟩ := intermediate_value_Icc' ht c.continuousOn
      (show 0∈Icc (y m V t).re (y m V 0).re from ⟨b,by simp [y_zero m v]⟩)
    have q:=real_y m v h s
    rw [show (y m V s).re=0 from e,Complex.ofReal_zero] at q
    have u := (norm_nonneg _).trans_lt (separation hm v hs.1)
    rw [←q,norm_zero] at u
    exact lt_irrefl _ u
  have eq : ((exp (-(m*t))*(y m V t).re:ℝ):ℂ)=diagonal m V t := by
    rw [Complex.ofReal_mul,real_y m v h,diagonal]
  have r := normalized_lower hm v ht
  have a : ‖y m V t‖=(y m V t).re := by
    calc
      _ = ‖((y m V t).re:ℂ)‖ := congrArg norm (real_y m v h t).symm
      _ = _ := by rw [Complex.norm_real,Real.norm_of_nonneg p.le]
  rw [a] at r
  rw [←eq,Complex.ofReal_re]
  exact ⟨r,rfl⟩

end Flow

end UV.OpticalMoment
