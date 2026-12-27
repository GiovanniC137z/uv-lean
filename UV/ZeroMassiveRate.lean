import UV.WilsonChargeOpenJets
import UV.ZeroChargeGrowth
import UV.ZeroHeatSmooth

/-! Differentiation of the physical skew resolvent, including the
order of all insertions. No loss proportional to the charge aperture. -/

noncomputable section
open UV.SectorPlane UV.HeatLinkMarks UV.WilsonCharge UV.BoundedHop
open scoped ContDiff
namespace UV.ChargeGrowth

section Words

variable {X E : Type} [NormedRing E] {W : X → ℝ}
  {R : X → ℝ → E} {A : X → ℕ → ℝ → E}

theorem rate_word (hr : Rate W R) (ha : ∀ j, Rate W (fun x => A x j)) (l : List ℕ) :
    Rate W (fun x t => openMarkedWord (R x t) (fun j => A x j t) 1 l) := by
  induction l with
  | nil => simpa only [openMarkedWord,mul_one] using hr
  | cons j l ih =>
    simp only [openMarkedWord]
    exact rate_mul (rate_mul (rate_neg hr) (ha j)) ih

theorem rate_words (hw : ∀ x, 1 ≤ W x) (hr : Rate W R) (ha : ∀ j, Rate W (fun x => A x j))
    (L : List (List ℕ)) :
    Rate W (fun x t => (L.map (openMarkedWord (R x t) (fun j => A x j t) 1)).sum) := by
  induction L with
  | nil =>
    simp only [List.map_nil,List.sum_nil]
    exact bounded_rate (C:=0) fun _ _ => norm_zero.le
  | cons l L ih =>
    simp only [List.map_cons,List.sum_cons]
    exact rate_add hw (rate_word hr ha l) ih

end Words

variable {X : Type} (b : NormalReciprocalBasis) {σ m : ℝ} (hs : 0 < σ) (hm : 0 < m)
  (F : X → UV.BoundedHop.Field) (hp : ∀ x, LatticePeriodic b (F x).A)

def resolvent (x : X) (t : ℝ) :=
  massiveInverse hm (full_skew hs t (F x).ha (hp x))

def massUnit (x : X) (t : ℝ) : (SpinSpace b →L[ℂ] SpinSpace b)ˣ :=
  ⟨massShift m (fullHop b hs t (F x).ha),resolvent b hs hm F hp x t,
    ContinuousLinearMap.ext (fun v => (inverse_identities hm (full_skew hs t (F x).ha (hp x)) v).2),
    ContinuousLinearMap.ext (fun v => (inverse_identities hm (full_skew hs t (F x).ha (hp x)) v).1)⟩

theorem resolvent_ring (x : X) :
    resolvent b hs hm F hp x =
      Ring.inverse ∘ (fun t => massShift m (fullHop b hs t (F x).ha)) :=
  funext fun t => (Ring.inverse_unit (massUnit b hs hm F hp x t)).symm

theorem resolvent_derivative (x : X) (t : ℝ) :
    HasDerivAt (resolvent b hs hm F hp x)
      (-(resolvent b hs hm F hp x t * jetOp b hs (F x) 1 t * resolvent b hs hm F hp x t)) t := by
  let T := fun e => fullHop b hs e (F x).ha
  have hd : HasDerivAt T (jetOp b hs (F x) 1 t) t := by
    have h := op_derivative b hs (F x) 0 t
    rwa [show jetOp b hs (F x) 0 = T from funext (op_zero b hs (F x))] at h
  let u := massUnit b hs hm F hp x t
  have dT := hd.const_add ((m:ℂ) • ContinuousLinearMap.id ℂ (SpinSpace b))
  nth_rw 1 [resolvent_ring b hs hm F hp x]
  exact ((hasFDerivAt_ringInverse (𝕜:=ℝ) u).comp_hasDerivAt t dT).congr_deriv (by
    simp only [ContinuousLinearMap.neg_apply,ContinuousLinearMap.mulLeftRight_apply]; rfl)

theorem resolvent_order (x : X) (n : ℕ) :
    iteratedDeriv n (resolvent b hs hm F hp x) = fun t =>
      ((openMarkWords n).map (openMarkedWord (resolvent b hs hm F hp x t)
        (fun j => jetOp b hs (F x) j t) 1)).sum := by
  simpa only [mul_one] using ordered_inverse_derivatives (resolvent b hs hm F hp x)
    (jetOp b hs (F x)) 1 (resolvent_derivative b hs hm F hp x) (op_derivative b hs (F x)) n

theorem resolvent_jets (hw : ∀ x, 1 ≤ (F x).M) :
    Jets (fun x => (F x).M) (resolvent b hs hm F hp) := by
  constructor
  · intro x
    rw [resolvent_ring]
    apply contDiff_iff_contDiffAt.mpr
    intro t
    let u := massUnit b hs hm F hp x t
    have hd := (hopping_smooth b hs (F x)).1
    exact (contDiffAt_ringInverse ℝ u).comp t
      ((contDiffAt_const (c:=(m:ℂ) • ContinuousLinearMap.id ℂ (SpinSpace b))).add hd.contDiffAt)
  · intro n
    simp_rw [resolvent_order]
    refine rate_words hw (bounded_rate (C:=m⁻¹) (fun x t =>
      inverse_bound hm (full_skew hs t (F x).ha (hp x)))) ?_ _
    intro j
    let c := cost b hs j * opCost (spinVolume b)
    refine ⟨|c|,abs_nonneg _,j,fun x t => ?_⟩
    exact (op_bound b hs (F x) j t).trans (mul_le_mul_of_nonneg_right
      (le_abs_self c) (pow_nonneg (F x).hm _))

end UV.ChargeGrowth