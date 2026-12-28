import UV.ContinueTwoBandDeterminantSeries
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import UV.ContinueRepairResultKinetic
import UV.GaussianSymbol
import UV.ContinueOrderedTorusShell
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import UV.ContinueOrderedTorusMarks
import UV.ContinueRepairResultTransfer
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Vacuum source at finitely many marked times. The strictly retarded Volterra matrix has identity determinant after any instantaneous insertion. Eliminating the interior gives exactly the mixed-boundary Green determinant. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff RealInnerProductSpace
namespace UV.FixedShell
open UV.SectorPlane Real

set_option maxHeartbeats 1600000

open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate

open Matrix
abbrev Sq (J : Type) := Matrix J J ℂ

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

def Retarded (t : I → ℝ) (L : Sq I) := ∀ i j, t i ≤ t j → L i j = 0

def LocalTime (t : I → ℝ) (V : Sq I) := ∀ i j,t i ≠ t j → V i j = 0

theorem Retarded.mul {t : I → ℝ} {L V : Sq I}
    (hl : Retarded t L) (hv : LocalTime t V) : Retarded t (L*V) := by
  intro i j h
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro k _
  by_cases he : t k = t j
  · rw [hl i k (by rw [he]; exact h),zero_mul]
  rw [hv k j he,mul_zero]

theorem Retarded.det {t : I → ℝ} {L : Sq I} (hl : Retarded t L) :
    (1+L).det=1 := by
  let b := fun i => -t i
  have h : (1+L).BlockTriangular b := by
    intro i j hij
    have hlt : t i < t j := neg_lt_neg_iff.mp hij
    rw [Matrix.add_apply,Matrix.one_apply_ne (ne_of_apply_ne t hlt.ne),
      hl _ _ hlt.le,add_zero]
  rw [h.det]
  apply Finset.prod_eq_one
  intro a _
  have hb : (1+L).toSquareBlock b a = 1 := by
    ext i j
    have hi : -t i.val = a := i.property
    have hj : -t j.val = a := j.property
    change (1+L) i.val j.val = _
    rw [Matrix.add_apply,hl i.val j.val (by linarith),add_zero]
    simp [Matrix.one_apply,Subtype.ext_iff]
  rw [hb,Matrix.det_one]

def returnMap (L V : Sq I) (U : Matrix I J ℂ) := (1+L*V)⁻¹ * U

def boundaryMatrix (C : Sq J) (L V : Sq I) (U : Matrix I J ℂ) (F : Matrix J I ℂ) :=
  C - F*V*returnMap L V U

theorem pulse_equation {t : I → ℝ} {L V : Sq I} (hl : Retarded t L)
    (hv : LocalTime t V) (U : Matrix I J ℂ) :
    returnMap L V U = U-L*V*returnMap L V U := by
  have hi : IsUnit (1+L*V).det := by rw [(hl.mul hv).det]; exact isUnit_one
  have h : (1+L*V)*returnMap L V U = U := by
    rw [returnMap,←Matrix.mul_assoc,Matrix.mul_nonsing_inv _ hi,Matrix.one_mul]
  rw [Matrix.add_mul,Matrix.one_mul] at h
  exact eq_sub_of_add_eq h

theorem pulse_determinant {t : I → ℝ} {L V : Sq I} (hl : Retarded t L)
    (hv : LocalTime t V) (U : Matrix I J ℂ) (B : Matrix J I ℂ) (C : Sq J) :
    (boundaryMatrix C L V U (C*B)).det = C.det * (1+(L-U*B)*V).det := by
  let P := 1+L*V
  have hd : P.det=1 := (hl.mul hv).det
  have hi : IsUnit P.det := by rw [hd]; exact isUnit_one
  have he : boundaryMatrix C L V U (C*B) = C * (1-(B*V*P⁻¹)*U) := by
    rw [boundaryMatrix,returnMap,Matrix.mul_sub,Matrix.mul_one]
    simp only [P,Matrix.mul_assoc]
  rw [he,Matrix.det_mul,Matrix.det_one_sub_mul_comm]
  have hf : (1-U*(B*V*P⁻¹))*P = 1+(L-U*B)*V := by
    rw [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_assoc,Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ hi,Matrix.mul_one,Matrix.sub_mul,←Matrix.mul_assoc,
      ←add_sub_assoc]
  rw [←hf,Matrix.det_mul,hd,mul_one]

end UV.FixedShell

end

/-! A compact smooth chart for the order-one-half kinetic square root. The added boundary s = 0 represents large spatial momentum. It does not change the temporal component of the sector plane. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff RealInnerProductSpace
namespace UV.FixedShell
open UV.SectorPlane UV.FurtherOptical Real

set_option maxHeartbeats 1600000

abbrev K := ChargeSpatialMomentum
abbrev Z := ℝ × K

def scaledTail (τ : ℝ) (z : Z) := expNegInvGlue (z.1^2/(2*τ*‖z.2‖^2))
def shellRad (m τ : ℝ) (z : Z) := (m*z.1)^2+‖z.2‖^2*(1-scaledTail τ z)
def shell (m τ : ℝ) (z : Z) := Real.sqrt (Real.sqrt (shellRad m τ z)-m*z.1)
def outside : Set Z := {z | z.2 ≠ 0}

theorem outside_open : IsOpen outside :=
  isOpen_ne_fun continuous_snd continuous_const

theorem tail_lt (τ : ℝ) (z : Z) : scaledTail τ z < 1 := by
  unfold scaledTail expNegInvGlue
  split_ifs with h
  · exact zero_lt_one
  · exact exp_lt_one_iff.mpr (neg_neg_of_pos (inv_pos.mpr (lt_of_not_ge h)))

theorem strict_radical (m τ : ℝ) (z : Z) (hz : z ∈ outside) :
    (m*z.1)^2 < shellRad m τ z :=
  lt_add_of_pos_right _ (mul_pos (sq_pos_of_pos (norm_pos_iff.mpr hz))
    (sub_pos.mpr (tail_lt τ z)))

theorem shell_smooth (m : ℝ) {τ : ℝ} (hτ : 0<τ) :
    ContDiffOn ℝ ∞ (shell m τ) outside := by
  intro z hz
  have hu : 0 < ‖z.2‖ := norm_pos_iff.mpr hz
  have hs : ContDiffAt ℝ ∞ (fun y : Z => m*y.1) z := contDiffAt_const.mul contDiffAt_fst
  have hr : ContDiffAt ℝ ∞ (fun y : Z => ‖y.2‖^2) z :=
    ((contDiff_norm_sq ℝ).comp contDiff_snd).contDiffAt
  have ha : ContDiffAt ℝ ∞ (scaledTail τ) z :=
    expNegInvGlue.contDiff.contDiffAt.comp z
      ((contDiffAt_fst.pow 2).div (contDiffAt_const.mul hr)
        (show (2*τ:ℝ)*‖z.2‖^2 ≠ 0 by positivity))
  have hf : ContDiffAt ℝ ∞ (shellRad m τ) z :=
    (hs.pow 2).add (hr.mul (contDiffAt_const.sub ha))
  have hb := strict_radical m τ z hz
  have hp := (sq_nonneg _).trans_lt hb
  have hl : m*z.1 < Real.sqrt (shellRad m τ z) :=
    (le_abs_self _).trans_lt (by rw [←Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg _) hb)
  exact (((hf.sqrt hp.ne').sub hs).sqrt (sub_pos.mpr hl).ne').contDiffWithinAt

def zoom (s : ℝ) (k : K) : Z := (s,s • k)

theorem zoom_radius {m τ s : ℝ} (hτ : 0 < τ) (hs : 0 < s) (k : K) :
    shellRad m τ (zoom s k) = (s * diagonal m τ k)^2 := by
  rw [shellRad,mul_pow s,diagonal_sq hτ.le,energy_sq]
  by_cases hk : k = 0
  · simp [zoom,hk,mul_pow,mul_comm]
  have hu : 0 < ‖k‖ := norm_pos_iff.mpr hk
  have he : scaledTail τ (zoom s k) = attenuation τ k ^ 2 := by
    simp only [scaledTail,zoom,norm_smul,Real.norm_of_nonneg hs.le,expNegInvGlue,if_neg
      (show ¬ s^2/(2*τ*(s*‖k‖)^2) ≤ 0 by exact not_le_of_gt (by positivity))]
    rw [attenuation,pow_two (Real.exp _),←Real.exp_add]
    congr 1
    field_simp
    ring
  rw [he]
  simp only [zoom,norm_smul,Real.norm_of_nonneg hs.le]
  ring

theorem shell_zoom {m τ s : ℝ} (hm : 0<m) (hτ : 0<τ) (hs : 0<s) (k : K) :
    shell m τ (zoom s k) = Real.sqrt s * repairKineticRoot m τ k := by
  obtain hd := hm.trans_le (repair_diagonal_lower hm hτ.le k)
  rw [shell,zoom_radius hτ hs,Real.sqrt_sq (mul_pos hs hd).le,repairKineticRoot,
    ←Real.sqrt_mul hs.le]
  congr 1
  change s * diagonal m τ k - m*s = _
  ring

end UV.FixedShell

end

/-! Uniform jet bounds on the closed chart, including its boundary at spatial infinity. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff RealInnerProductSpace
namespace UV.FixedShell
open UV.SectorPlane UV.FurtherOptical Real

set_option maxHeartbeats 1600000

def rim : Set Z := Icc (0:ℝ) 1 ×ˢ Metric.sphere (0:K) 1

theorem rim_inside : rim ⊆ outside := by
  intro z hz
  have h : ‖z.2‖ = 1 := by simpa [Metric.mem_sphere] using hz.2
  exact norm_pos_iff.mp (h.symm ▸ (by norm_num : (0:ℝ) < 1) : 0 < ‖z.2‖)

theorem finite_shell_bound (m : ℝ) {τ : ℝ} (hτ : 0<τ) (n : ℕ) :
    ∃ C : ℝ, 0<C ∧ ∀ j : ℕ, j ≤ n → ∀ z ∈ rim,
      ‖iteratedFDerivWithin ℝ j (shell m τ) outside z‖ ≤ C := by
  have hc : IsCompact rim := isCompact_Icc.prod (isCompact_sphere _ _)
  have hn (j : ℕ) := hc.exists_bound_of_continuousOn
    (((shell_smooth m hτ).continuousOn_iteratedFDerivWithin
      (m := j) (by exact_mod_cast le_top) outside_open.uniqueDiffOn).mono rim_inside)
  induction n with
  | zero =>
    obtain ⟨C,hC⟩ := hn 0
    refine ⟨max 1 C,lt_of_lt_of_le zero_lt_one (le_max_left _ _),fun j hj z hz => ?_⟩
    obtain rfl := Nat.eq_zero_of_le_zero hj
    exact (hC z hz).trans (le_max_right _ _)
  | succ n ih =>
    obtain ⟨C,hC,hd⟩ := ih
    obtain ⟨D,hD⟩ := hn (n+1)
    refine ⟨max C D,hC.trans_le (le_max_left _ _),fun j hj z hz => ?_⟩
    rcases Nat.eq_or_lt_of_le hj with rfl|hs
    · exact (hD z hz).trans (le_max_right _ _)
    · exact (hd j (by omega) z hz).trans (le_max_left _ _)

def planeMap (s : ℝ) : K →L[ℝ] Z := s • ContinuousLinearMap.inr ℝ ℝ K

theorem planeMap_apply (s : ℝ) (k : K) : planeMap s k = (0,s • k) := by
  simp [planeMap]

theorem zoom_smooth (s : ℝ) : ContDiff ℝ ∞ (zoom s) :=
  contDiff_const.prodMk (contDiff_const.smul contDiff_id)

theorem zoom_d (s : ℝ) : fderiv ℝ (zoom s) = fun _ => planeMap s := by
  have he : zoom s = fun k => (s,(0:K)) + planeMap s k := by
    funext k
    rw [planeMap_apply]
    simp [zoom]
  rw [he]
  funext k
  exact (((planeMap s).hasFDerivAt).const_add _).fderiv

theorem zoom_bound {s : ℝ} (hs : 0≤s) (k : K) (i : ℕ) (hi : 1 ≤ i) :
    ‖iteratedFDeriv ℝ i (zoom s) k‖ ≤ s^i := by
  obtain _|j := i
  · omega
  rw [←norm_iteratedFDeriv_fderiv,zoom_d]
  cases j with
  | zero =>
    rw [norm_iteratedFDeriv_zero,pow_one]
    refine ContinuousLinearMap.opNorm_le_bound _ hs (fun x => ?_)
    simp [planeMap_apply,Prod.norm_def,norm_smul,Real.norm_of_nonneg hs,
      mul_nonneg hs (norm_nonneg x)]
  | succ j =>
    rw [iteratedFDeriv_succ_const,Pi.zero_apply,norm_zero]
    exact pow_nonneg hs _

end UV.FixedShell

end

/-! Exact derivative rescaling. Estimates of different orders follow from the same smooth chart, without a cut in the reciprocal lattice. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff RealInnerProductSpace
namespace UV.FixedShell
open UV.SectorPlane UV.FurtherOptical Real

set_option maxHeartbeats 1600000

theorem all_orders (n : ℕ) : (n : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top

theorem zoom_to {s : ℝ} (hs : 0<s) :
    MapsTo (zoom s) ({0}ᶜ : Set K) outside := by
  intro k hk
  exact smul_ne_zero hs.ne' (show k ≠ 0 from hk)

theorem zoom_ext {k : K} (hk : 1 ≤ ‖k‖) :
    zoom ‖k‖⁻¹ k ∈ rim := by
  have h : 0 < ‖k‖ := zero_lt_one.trans_le hk
  refine ⟨⟨(inv_pos.mpr h).le,inv_le_one_of_one_le₀ hk⟩,?_⟩
  simp [zoom,norm_smul,Real.norm_of_nonneg (inv_pos.mpr h).le,h.ne']

theorem kinetic_rescale {m τ s : ℝ} (hm : 0<m) (hτ : 0<τ) (hs : 0<s)
    (k : K) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (shell m τ ∘ zoom s) k‖ =
      Real.sqrt s * ‖iteratedFDeriv ℝ n (repairKineticRoot m τ) k‖ := by
  have ha : shell m τ ∘ zoom s = Real.sqrt s • repairKineticRoot m τ := funext (shell_zoom hm hτ hs)
  rw [ha,iteratedFDeriv_const_smul_apply
    ((repair_kinetic_root_contDiff hm hτ).of_le (all_orders n)).contDiffAt,norm_smul,
    Real.norm_of_nonneg (Real.sqrt_nonneg _)]

theorem high_kinetic {m τ : ℝ} (hm : 0<m) (hτ : 0<τ) (n : ℕ) :
    ∃ C : ℝ, 0<C ∧ ∀ k : K, 1 ≤ ‖k‖ →
      Real.sqrt ‖k‖⁻¹ * ‖iteratedFDeriv ℝ n (repairKineticRoot m τ) k‖ ≤ C * (‖k‖⁻¹)^n := by
  obtain ⟨C,hC,hd⟩ := finite_shell_bound m hτ n
  refine ⟨(n.factorial:ℝ)*C,by positivity,fun k hk => ?_⟩
  let s := ‖k‖⁻¹
  have hn : 0 < ‖k‖ := zero_lt_one.trans_le hk
  have hs : 0 < s := inv_pos.mpr hn
  have hx : k ∈ ({0}ᶜ : Set K) := norm_pos_iff.mp hn
  have ho : UniqueDiffOn ℝ ({0}ᶜ : Set K) := isClosed_singleton.isOpen_compl.uniqueDiffOn
  have hm' : ContDiff ℝ ∞ (shell m τ ∘ zoom s) := by
    have he : shell m τ ∘ zoom s = fun y => Real.sqrt s * repairKineticRoot m τ y :=
      funext (shell_zoom hm hτ hs)
    rw [he]
    exact contDiff_const.mul (repair_kinetic_root_contDiff hm hτ)
  have hu (i : ℕ) (hi : 1 ≤ i) (_ : i ≤ n) :
      ‖iteratedFDerivWithin ℝ i (zoom s) ({0}ᶜ : Set K) k‖ ≤ s^i := by
    rw [iteratedFDerivWithin_eq_iteratedFDeriv ho
      ((zoom_smooth s).of_le (all_orders i)).contDiffAt hx]
    exact zoom_bound hs.le k i hi
  have ht := norm_iteratedFDerivWithin_comp_le (shell_smooth m hτ)
    (zoom_smooth s).contDiffOn (all_orders n) outside_open.uniqueDiffOn ho (zoom_to hs)
    hx (fun i hi => hd i hi (zoom s k) (zoom_ext hk)) hu
  rw [iteratedFDerivWithin_eq_iteratedFDeriv ho
    (hm'.of_le (all_orders n)).contDiffAt hx,kinetic_rescale hm hτ hs] at ht
  exact ht

end UV.FixedShell

end

/-! Order bounds in the exact bracket ⟨k⟩ = √(1 + |k|²). The constants cover the origin and the entire exterior. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff RealInnerProductSpace
namespace UV.FixedShell
open UV.SectorPlane UV.FurtherOptical Real

set_option maxHeartbeats 1600000

def bracket (k : K) := Real.sqrt (1+‖k‖^2)

theorem one_bracket (k : K) : 1 ≤ bracket k := by
  unfold bracket
  exact Real.one_le_sqrt.mpr (by nlinarith [sq_nonneg ‖k‖])

theorem norm_bracket (k : K) : ‖k‖ ≤ bracket k := by
  unfold bracket
  exact Real.le_sqrt_of_sq_le (by linarith)

theorem bracket_le (k : K) : bracket k ≤ 1+‖k‖ :=
  Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith [norm_nonneg k]⟩

theorem root_bracket (k : K) : 1 ≤ Real.sqrt (bracket k) :=
  Real.one_le_sqrt.mpr (one_bracket k)

theorem exterior {m τ : ℝ} (hm : 0<m) (hτ : 0<τ) (n : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ k : K, 1 ≤ ‖k‖ →
      ‖iteratedFDeriv ℝ n (repairKineticRoot m τ) k‖ * bracket k ^ n ≤
        B * Real.sqrt (bracket k) := by
  obtain ⟨C,hC,hd⟩ := high_kinetic hm hτ n
  refine ⟨C*2^n,by positivity,fun k hk => ?_⟩
  have h := hd k hk
  rw [Real.sqrt_inv,inv_mul_le_iff₀ (Real.sqrt_pos.mpr (zero_lt_one.trans_le hk))] at h
  have hu : ‖k‖⁻¹ * bracket k ≤ 2 := by
    rw [inv_mul_le_iff₀ (zero_lt_one.trans_le hk)]
    linarith [bracket_le k]
  have hp := zero_lt_one.trans_le (one_bracket k)
  calc
    _ ≤ Real.sqrt ‖k‖ * (C * (‖k‖⁻¹)^n) * bracket k^n :=
      mul_le_mul_of_nonneg_right h (pow_nonneg hp.le _)
    _ = C*(‖k‖⁻¹ * bracket k)^n * Real.sqrt ‖k‖ := by rw [mul_pow]; ring
    _ ≤ _ := mul_le_mul
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hu n) hC.le)
      (Real.sqrt_le_sqrt (norm_bracket k)) (by positivity) (by positivity)

theorem symbol_order {m τ : ℝ} (hm : 0<m) (hτ : 0<τ) (n : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ k : K,
      ‖iteratedFDeriv ℝ n (repairKineticRoot m τ) k‖ * bracket k ^ n ≤
        B * Real.sqrt (bracket k) := by
  obtain ⟨C,hC,hd⟩ := exterior hm hτ n
  obtain ⟨D,hD⟩ := (isCompact_closedBall (0:K) 1).exists_bound_of_continuousOn
    ((repair_kinetic_root_contDiff hm hτ).continuous_iteratedFDeriv (all_orders n)).continuousOn
  let B := max C (D*2^n)
  have hp : 0 < B := hC.trans_le (le_max_left _ _)
  refine ⟨B,hp,fun k => ?_⟩
  rcases le_total 1 ‖k‖ with hk|hk
  · exact (hd k hk).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _))
  have hu := hD k (by simpa [Metric.mem_closedBall] using hk)
  have hb : bracket k ≤ 2 := by linarith [bracket_le k]
  calc
    _ ≤ D*2^n := mul_le_mul hu
      (pow_le_pow_left₀ (zero_le_one.trans (one_bracket k)) hb n)
      (pow_nonneg (zero_le_one.trans (one_bracket k)) _) ((norm_nonneg _).trans hu)
    _ ≤ B := le_max_right _ _
    _ ≤ _ := le_mul_of_one_le_right hp.le (root_bracket k)

end UV.FixedShell

end

/-! Uniform bounds on kinetic contacts with their two transported factors at different momenta. Each spatial polarization is a unit vector in the fixed plane. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff RealInnerProductSpace
namespace UV.FixedShell
open UV.SectorPlane UV.FurtherOptical Real

set_option maxHeartbeats 1600000

theorem shift_ratio (x y : K) :
    Real.sqrt (bracket x) ≤ (2+‖x-y‖)*Real.sqrt (bracket y) := by
  have hh : bracket x ≤ (2+‖x-y‖)*bracket y := by
    have h := norm_add_le (x-y) y
    rw [sub_add_cancel] at h
    nlinarith [one_bracket y,bracket_le x,norm_bracket y,
      mul_le_mul_of_nonneg_left (one_bracket y) (norm_nonneg (x-y))]
  refine (Real.sqrt_le_sqrt hh).trans ?_
  rw [Real.sqrt_mul (by positivity)]
  exact mul_le_mul_of_nonneg_right
    (Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith [norm_nonneg (x-y)]⟩) (sqrt_nonneg _)

abbrev Directions (n : ℕ) := Fin n → UnitVector Spatial

def mark {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : K → E) {n : ℕ} (u : Directions n) (k : K) : E :=
  iteratedFDeriv ℝ n f k (fun j => (u j).val)

theorem mark_norm {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : K → E) {n : ℕ} (u : Directions n) (k : K) :
    ‖mark f u k‖ ≤ ‖iteratedFDeriv ℝ n f k‖ := by
  have h := (iteratedFDeriv ℝ n f k).le_opNorm (fun j => (u j).val)
  have hu (j : Fin n) : ‖(u j).val‖ = 1 := (u j).property
  simpa only [hu,Finset.prod_const_one,mul_one,mark] using h

abbrev lmark (m τ : ℝ) {n : ℕ} (u : Directions n) := mark (repairKineticRoot m τ) u

theorem root_mark {m τ : ℝ} (hm : 0<m) (hτ : 0<τ) (n : ℕ) :
    ∃ C : ℝ, 0<C ∧ ∀ (u : Directions n) (k : K),
      ‖lmark m τ u k‖ ≤ C*Real.sqrt (bracket k) ∧
      (0<n → ‖lmark m τ u k‖*Real.sqrt (bracket k) ≤ C) := by
  obtain ⟨C,hC,he⟩ := symbol_order hm hτ n
  refine ⟨C,hC,fun u k => ?_⟩
  have hk := one_bracket k
  have hb := zero_lt_one.trans_le hk
  have h := (mul_le_mul_of_nonneg_right (mark_norm (repairKineticRoot m τ) u k)
    (pow_nonneg hb.le n)).trans (he k)
  refine ⟨(le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ hk)).trans h,fun hn => ?_⟩
  apply le_of_mul_le_mul_right _ (Real.sqrt_pos.mpr hb)
  rw [mul_assoc,←sq,Real.sq_sqrt hb.le]
  exact (mul_le_mul_of_nonneg_left (le_self_pow₀ hk hn.ne') (norm_nonneg _)).trans h

theorem pair_right {m τ : ℝ} (hm : 0<m) (hτ : 0<τ) (i j : ℕ) (hj : 0<j) :
    ∃ C : ℝ, 0<C ∧ ∀ (u : Directions i) (v : Directions j) (x y : K),
    ‖lmark m τ u x‖ * ‖lmark m τ v y‖ ≤ C*(2+‖x-y‖) := by
  obtain ⟨B,hB,hu⟩ := root_mark hm hτ i
  obtain ⟨D,hD,hv⟩ := root_mark hm hτ j
  refine ⟨B*D,by positivity,fun u v x y => ?_⟩
  have he := (hu u x).1.trans (mul_le_mul_of_nonneg_left (shift_ratio x y) hB.le)
  calc
    _ ≤ B*((2+‖x-y‖)*Real.sqrt (bracket y))*‖lmark m τ v y‖ :=
      mul_le_mul_of_nonneg_right he (norm_nonneg _)
    _ = B*(‖lmark m τ v y‖*Real.sqrt (bracket y))*(2+‖x-y‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left ((hv v y).2 hj) hB.le) (by positivity)

theorem kinetic_contact {m τ : ℝ} (hm : 0<m) (hτ : 0<τ) (i j : ℕ) (hij : 0 < i+j) :
    ∃ C : ℝ, 0<C ∧ ∀ (u : Directions i) (v : Directions j) (x y k : K),
    ‖lmark m τ u (k+x)‖ * ‖lmark m τ v (k+y)‖ ≤ C*(2+‖x-y‖) := by
  by_cases hj : 0<j
  · obtain ⟨C,hC,h⟩ := pair_right hm hτ i j hj
    exact ⟨C,hC,fun u v x y k => by simpa only [add_sub_add_left_eq_sub] using h u v (k+x) (k+y)⟩
  obtain ⟨C,hC,h⟩ := pair_right hm hτ j i (by omega)
  refine ⟨C,hC,fun u v x y k => ?_⟩
  rw [mul_comm,norm_sub_rev]
  simpa only [add_sub_add_left_eq_sub] using h v u (k+y) (k+x)

end UV.FixedShell

end

/-! Absorb the polynomial cost of Wilson transfers in a strictly positive fraction of the optical width, and Gaussian momentum powers in half of a charged lapse. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff RealInnerProductSpace
namespace UV.FixedShell
open UV.SectorPlane UV.FurtherOptical Real

set_option maxHeartbeats 1600000

theorem polynomial_loss {a : ℝ} (ha : 0<a) (n : ℕ) :
    ∃ C : ℝ, 0<C ∧ ∀ x : ℝ, 0≤x →
      (1+x)^n ≤ C*exp (a*x) := by
  refine ⟨a⁻¹^n * n.factorial * exp a,by positivity,fun x hx => ?_⟩
  have hf : 0<(n.factorial:ℝ) := by positivity
  have h := (div_le_iff₀ hf).mp (pow_div_factorial_le_exp (a*(1+x)) (by positivity) n)
  calc
    _ = a⁻¹^n * (a*(1+x))^n := by rw [←mul_pow,←mul_assoc,inv_mul_cancel₀ ha.ne',one_mul]
    _ ≤ a⁻¹^n * (exp (a*(1+x))*n.factorial) := mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by rw [mul_add,mul_one,exp_add]; ring

theorem gaussian_loss {τ : ℝ} (hτ : 0<τ) (n : ℕ) :
    ∃ C : ℝ, 0<C ∧ ∀ x : ℝ, 0≤x →
      (1+x)^n * exp (-(τ*x^2)) ≤ C*exp (-(τ/2*x^2)) := by
  obtain ⟨C,hC,h⟩ := polynomial_loss (half_pos hτ) n
  refine ⟨2^n*C,by positivity,fun x hx => ?_⟩
  have hr : 1+x ≤ 2*(1+x^2) := by nlinarith [sq_nonneg (x-1/4)]
  have hv := (pow_le_pow_left₀ (by positivity) hr n)
  rw [mul_pow] at hv
  have hu := hv.trans (mul_le_mul_of_nonneg_left (h (x^2) (sq_nonneg x)) (by positivity))
  refine (mul_le_mul_of_nonneg_right hu (exp_pos _).le).trans_eq ?_
  rw [←mul_assoc, mul_assoc (_ * C),←exp_add]
  ring_nf

theorem temporal_loss {a : ℝ} (ha : 0<a) (n : ℕ) :
    ∃ B : ℝ, 0<B ∧ ∀ x : ℝ, 0≤x →
      (1+x)^n * exp (-(a*x)) ≤ B*exp (-(a/2*x)) := by
  obtain ⟨C,hC,h⟩ := polynomial_loss (half_pos ha) n
  refine ⟨C,hC,fun x hx => ?_⟩
  refine (mul_le_mul_of_nonneg_right (h x hx) (exp_pos _).le).trans_eq ?_
  rw [mul_assoc,←exp_add]
  ring_nf

end UV.FixedShell

end

/-! The heat-damped Clifford vector differentiated on a Wilson chord. All orders retain a Gaussian with half the original lapse. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff RealInnerProductSpace
namespace UV.FixedShell
open UV.SectorPlane UV.FurtherOptical Real

set_option maxHeartbeats 1600000

def vhop (g τ : ℝ) (k : K) : K := twoBandSpatialHop g (Real.sqrt τ) k • k

theorem vhop_apply {τ : ℝ} (hτ : 0<τ) (g : ℝ) (x : K) :
    vhop g τ x = (g*attenuation τ x) • x := by
  simp only [vhop,twoBandSpatialHop,attenuation,sq_sqrt hτ.le,neg_mul]

theorem vhop_smooth (g τ : ℝ) : ContDiff ℝ ∞ (vhop g τ) :=
  (twoBand_gaussian_hop_smooth g _).smul contDiff_id

theorem index_derivative (n : ℕ) (x : K) :
    ‖iteratedFDeriv ℝ n (id : K → K) x‖ ≤ 1+‖x‖ := by
  cases n with
  | zero => rw [norm_iteratedFDeriv_zero,id]; linarith
  | succ i =>
    have he : fderiv ℝ (id : K → K) = fun _ => ContinuousLinearMap.id ℝ K :=
      funext fun x => (hasFDerivAt_id x).fderiv
    rw [← norm_iteratedFDeriv_fderiv,he]
    cases i with
    | zero =>
      rw [norm_iteratedFDeriv_zero]
      refine (ContinuousLinearMap.opNorm_le_bound _ zero_le_one ?_).trans
        (le_add_of_nonneg_right (norm_nonneg _))
      intro y
      simp
    | succ i =>
      rw [iteratedFDeriv_succ_const,Pi.zero_apply,norm_zero]
      positivity

theorem heating {τ : ℝ} (hτ : 0<τ) (g : ℝ) (n : ℕ) :
    ∃ C : ℝ, 0≤C ∧ ∀ k : K,
      ‖iteratedFDeriv ℝ n (twoBandSpatialHop g (sqrt τ)) k‖*(1+‖k‖) ≤
        C * exp (-(τ/2*‖k‖^2)) := by
  obtain ⟨C,hC,hh⟩ := gaussian_loss hτ (n+1)
  let A := |g| * n.factorial*(1+2*τ)^n
  have ha : 0 ≤ A := by unfold A; positivity
  refine ⟨A*C,by positivity,fun k => ?_⟩
  have h := twoBand_gaussian_hop_derivative_norm g (sqrt τ) n k
  rw [sq_sqrt hτ.le,mul_pow] at h
  refine (mul_le_mul_of_nonneg_right h (show 0≤1+‖k‖ by positivity)).trans ?_
  calc
    _ = A*((1+‖k‖)^(n+1)*exp (-(τ*‖k‖^2))) := by unfold A; rw [pow_succ]; ring
    _ ≤ _ := by rw [mul_assoc A C]; exact mul_le_mul_of_nonneg_left (hh ‖k‖ (norm_nonneg k)) ha

theorem hop_derivatives {τ : ℝ} (hτ : 0<τ) (g : ℝ) (n : ℕ) :
    ∃ B : ℝ, 0≤B ∧ ∀ k : K,
      ‖iteratedFDeriv ℝ n (vhop g τ) k‖ ≤ B * exp (-(τ/2*‖k‖^2)) := by
  choose C hc using fun i => heating hτ g i
  refine ⟨∑ i ∈ Finset.range (n+1),(n.choose i:ℝ)*C i,
    Finset.sum_nonneg (fun i _ => mul_nonneg (by positivity) (hc i).1),fun k => ?_⟩
  have h := norm_iteratedFDeriv_smul_le (twoBand_gaussian_hop_smooth g (sqrt τ))
    (contDiff_id (E := K)) k (all_orders n)
  refine h.trans ?_
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  rw [mul_assoc,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (mul_le_mul_of_nonneg_left (index_derivative _ k) (norm_nonneg _)).trans ((hc i).2 k)

end UV.FixedShell

end

/-! Absolute reciprocal sums for the marked vector hop, uniform in its real translation. No truncation of the reciprocal fibre. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff RealInnerProductSpace
namespace UV.FixedShell
open UV.SectorPlane UV.FurtherOptical Real

set_option maxHeartbeats 1600000

abbrev Site := OrderedHopWinding

theorem translated_gaussian {δ : Fin 3 → ℝ} (hδ : ∀ i,0<δ i) {τ : ℝ} (hτ : 0<τ) :
    ∃ D : ℝ, 0≤D ∧ ∀ y : K,
      let G := fun k : Site => exp (-(τ/2*‖orderedTorusMomentum δ k+y‖^2))
      Summable G ∧ (∑' k,G k) ≤ D := by
  obtain ⟨D,hD,he⟩ := ordered_torus_gaussian_shift hδ (half_pos hτ)
  refine ⟨D,hD,fun y => ?_⟩
  simpa only [mul_one,neg_mul,sqrt_one,inv_one,one_pow] using he 1 zero_lt_one le_rfl y

def hopMark (g τ : ℝ) {n : ℕ} (u : Directions n) (y : K) (δ : Fin 3 → ℝ) (k : Site) :=
  mark (vhop g τ) u (orderedTorusMomentum δ k+y)

theorem hop_sum {δ : Fin 3 → ℝ} (hδ : ∀ i,0<δ i) {τ : ℝ} (hτ : 0<τ)
    (g : ℝ) (n : ℕ) :
    ∃ C : ℝ, 0≤C ∧ ∀ (u : Directions n) (y : K),
      Summable (fun k => ‖hopMark g τ u y δ k‖) ∧
      (∑' k, ‖hopMark g τ u y δ k‖) ≤ C := by
  obtain ⟨D,hD,he⟩ := translated_gaussian hδ hτ
  obtain ⟨B,hB,hh⟩ := hop_derivatives hτ g n
  refine ⟨B*D,by positivity,fun u y => ?_⟩
  obtain ⟨hs,hg⟩ := he y
  have hp (k : Site) := (mark_norm (vhop g τ) u (orderedTorusMomentum δ k+y)).trans (hh _)
  have hi := (hs.mul_left B).of_nonneg_of_le (fun k => norm_nonneg _) hp
  refine ⟨hi,(hi.tsum_le_tsum hp (hs.mul_left B)).trans ?_⟩
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left hg hB

theorem hop_square_sum {δ : Fin 3 → ℝ} (hδ : ∀ i,0<δ i) {τ : ℝ} (hτ : 0<τ)
    (g : ℝ) (n : ℕ) :
    ∃ C : ℝ, 0≤C ∧ ∀ (u : Directions n) (y : K),
      Summable (fun k => ‖hopMark g τ u y δ k‖^2) ∧
      (∑' k, ‖hopMark g τ u y δ k‖^2) ≤ C := by
  obtain ⟨D,hD,he⟩ := hop_sum hδ hτ g n
  refine ⟨D^2,sq_nonneg _,fun u y => ?_⟩
  obtain ⟨hs,h⟩ := he u y
  have hp (k : Site) : ‖hopMark g τ u y δ k‖^2 ≤ D*‖hopMark g τ u y δ k‖ := by
    rw [sq]
    exact mul_le_mul_of_nonneg_right ((hs.le_tsum k fun _ _ => norm_nonneg _).trans h)
      (norm_nonneg _)
  have hi := (hs.mul_left D).of_nonneg_of_le (fun _ => sq_nonneg _) hp
  refine ⟨hi,(hi.tsum_le_tsum hp (hs.mul_left D)).trans ?_⟩
  rw [tsum_mul_left,sq]
  exact mul_le_mul_of_nonneg_left h hD

end UV.FixedShell

end

/-! Exact spin blocks before taking the carrier inverse. The scalar c and the spatial hop are the components of a Clifford coefficient vector, not the components of a sector momentum. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff RealInnerProductSpace
namespace UV.FixedShell
open UV.SectorPlane UV.FurtherOptical Real

set_option maxHeartbeats 1600000

open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate

abbrev Spin := DiracMatrix
def beta : Spin := diracSlash massAxis
def hole : Spin := projector massAxis
def particle : Spin := 1 - hole
def slabVector (x : K) : DiracMomentum := WithLp.toLp 2 (Fin.cons 0 (fun i : Fin 3 => x i))
def alpha (x : K) : Spin := diracSlash (slabVector x)

theorem clifford_norm (p : DiracMomentum) : ‖diracSlash p‖ = ‖p‖ := by
  have h := Matrix.l2_opNorm_conjTranspose_mul_self (diracSlash p)
  rw [slash_adjoint,diracSlash_sq,norm_smul,norm_one,mul_one,Complex.norm_real,
    Real.norm_of_nonneg (sq_nonneg _)] at h
  nlinarith [norm_nonneg (diracSlash p),norm_nonneg p]

theorem beta_norm : ‖beta‖ = 1 := by simp [beta,clifford_norm,massAxis]
theorem beta_sq : beta * beta = 1 := by simp [beta,diracSlash_sq,massAxis]

theorem alpha_norm (x : K) : ‖alpha x‖=‖x‖ := by
  rw [alpha,clifford_norm]
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_succ,EuclideanSpace.norm_sq_eq]
  simp [slabVector]

theorem flip (x : K) : beta*alpha x + alpha x*beta = 0 := by
  rw [beta,alpha,wilson_slash_anticommutator]
  simp [massAxis,slabVector,PiLp.inner_apply]

theorem decouple {τ : ℝ} (hτ : 0<τ) (m g : ℝ) (k : K) :
    repairHamiltonian m τ g k = (diagonal m τ k:ℂ) • beta + alpha (vhop g τ k) := by
  have he : repairCliffordCoefficients m τ g k =
      diagonal m τ k • massAxis + slabVector (vhop g τ k) := by
    rw [vhop_apply hτ]
    ext i
    cases i using Fin.cases with
    | zero => simp [repairCliffordCoefficients,massAxis,slabVector]
    | succ i => simp [repairCliffordCoefficients,massAxis,slabVector]
  rw [repairHamiltonian,he,diracSlash_add,diracSlash_real_smul,beta,alpha]

theorem spin_pair : particle + hole = 1 := sub_add_cancel _ _
theorem hole_expr : hole = (1/2:ℂ) • (1-beta) := rfl
theorem particle_expr : particle = (1/2:ℂ) • (1+beta) := by
  rw [particle,hole_expr]
  module

theorem hole_sq : hole * hole = hole := projector_idempotent _ (by simp [massAxis])
theorem particle_sq : particle * particle = particle := by
  rw [particle,sub_mul,one_mul,mul_sub,mul_one,hole_sq]
  abel

theorem hole_particle : hole * particle = 0 := by rw [particle,mul_sub,mul_one,hole_sq,sub_self]
theorem particle_hole : particle * hole = 0 := by rw [particle,sub_mul,one_mul,hole_sq,sub_self]

theorem hole_norm : ‖hole‖ ≤ 1 := by
  rw [hole_expr,norm_smul]
  refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (norm_nonneg _)).trans ?_
  norm_num [beta_norm]

theorem particle_norm : ‖particle‖ ≤ 1 := by
  rw [particle_expr,norm_smul]
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (norm_nonneg _)).trans ?_
  norm_num [beta_norm]

theorem opposite (m τ g : ℝ) (k : K) :
    repairHamiltonian m τ g k * particle - hole * repairHamiltonian m τ g k =
      (diagonal m τ k:ℂ) • (1:Spin) := by
  have hInner : ⟪massAxis,repairCliffordCoefficients m τ g k⟫ = diagonal m τ k := by
    simp [massAxis,repairCliffordCoefficients,PiLp.inner_apply]
  have h := wilson_slash_anticommutator massAxis (repairCliffordCoefficients m τ g k)
  rw [hInner] at h
  rw [particle_expr,hole_expr,repairHamiltonian,beta,mul_smul_comm,
    smul_mul_assoc,mul_add,sub_mul,one_mul,mul_one]
  rw [show ((diagonal m τ k:ℝ):ℂ) • (1:Spin) =
    (1/2:ℂ) • (((2*diagonal m τ k:ℝ):ℂ) • (1:Spin)) by push_cast; module,←h]
  module

end UV.FixedShell

end

/-! The constant charged generator at one reciprocal mode, with its actual slab transfer at arbitrary hopping. The transfer length is the full slab length. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff RealInnerProductSpace
namespace UV.FixedShell
open UV.SectorPlane UV.FurtherOptical Real

set_option maxHeartbeats 1600000

open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate

structure Fibre where
  m : ℝ
  τ : ℝ
  g : ℝ
  k : K
  hm : 0 < m
  ht : 0 < τ

variable (p : Fibre)

def generator := repairHamiltonian p.m p.τ p.g p.k
def freq := repairSlotEnergy p.m p.τ p.g p.k
def kinetic := diagonal p.m p.τ p.k
def mixing := alpha (vhop p.g p.τ p.k)
def evol := repairSlabTransfer p.m p.τ p.g p.k
def closing (T : ℝ) := cosh (freq p*T) + sinh (freq p*T)/freq p * kinetic p

theorem generator_split :
    generator p = (kinetic p : ℂ) • beta + mixing p := decouple p.ht _ _ _

theorem freq_pos : 0 < freq p := p.hm.trans_le (repair_slot_energy_lower p.hm p.ht.le _ _)
theorem kinetic_pos : 0 < kinetic p := p.hm.trans_le (repair_diagonal_lower p.hm p.ht.le _)
theorem generator_norm : ‖generator p‖ = freq p := clifford_norm _
theorem generator_sq : generator p * generator p = ((freq p^2:ℝ):ℂ) • (1:Spin) :=
  diracSlash_sq _

theorem evol_zero : evol p 0 = 1 := repair_slab_transfer_zero ..
theorem evol_formula (t : ℝ) : evol p t =
    (cosh (freq p*t):ℂ) • (1:Spin) - ((sinh (freq p*t)/freq p:ℝ):ℂ) • generator p := rfl

theorem evol_step (t : ℝ) :
    HasDerivAt (evol p) (-(generator p * evol p t)) t :=
  repair_slab_transfer_equation p.hm p.ht.le _ _ _

theorem evol_add (u v : ℝ) : evol p (u+v) = evol p u * evol p v := by
  have hr : (freq p:ℂ) ≠ 0 := by exact_mod_cast (freq_pos p).ne'
  rw [evol_formula,evol_formula,evol_formula,mul_add,Real.cosh_add,Real.sinh_add]
  simp only [mul_sub,sub_mul,mul_smul_comm,smul_mul_assoc,smul_smul,one_mul,mul_one,generator_sq]
  push_cast
  match_scalars
  all_goals field_simp
  all_goals ring

theorem evol_norm (t : ℝ) : ‖evol p t‖ ≤ exp (freq p*|t|) := by
  have hp := freq_pos p
  have h : |sinh (freq p*t)| = sinh (freq p*|t|) := by
    rcases le_total 0 t with ht|ht
    · rw [abs_of_nonneg (sinh_nonneg_iff.mpr (mul_nonneg hp.le ht)),abs_of_nonneg ht]
    rw [abs_of_nonpos ht,mul_neg,Real.sinh_neg]
    have h₁ := sinh_nonneg_iff.mpr (mul_nonneg hp.le (neg_nonneg.mpr ht))
    rw [mul_neg,Real.sinh_neg] at h₁
    rw [abs_of_nonpos (neg_nonneg.mp h₁)]
  rw [evol_formula]
  refine (norm_sub_le _ _).trans_eq ?_
  rw [norm_smul,norm_smul,norm_one,mul_one,Complex.norm_real,Complex.norm_real,
    Real.norm_of_nonneg (cosh_pos _).le,Real.norm_eq_abs,abs_div,abs_of_pos hp,generator_norm,
    div_mul_cancel₀ _ hp.ne',h,← Real.cosh_add_sinh]
  have hh : cosh (freq p*|t|) = cosh (freq p*t) := by
    rw [←Real.cosh_abs (freq p*t),abs_mul,abs_of_pos hp]
  rw [hh]

theorem closing_pos {T : ℝ} (hT : 0 ≤ T) :
    1 ≤ closing p T ∧ exp (freq p*T) ≤ 2 * closing p T := by
  have hh := (repair_slab_hole_endpoint p.hm p.ht.le hT p.g p.k).2
  refine ⟨hh,?_⟩
  have h := mul_nonneg (div_nonneg
    (sinh_nonneg_iff.mpr (mul_nonneg (freq_pos p).le hT)) (freq_pos p).le) (kinetic_pos p).le
  rw [closing,Real.cosh_eq]
  linarith [exp_pos (-(freq p*T))]

end UV.FixedShell

end

/-! Onsite particle at the initial face and hole at the terminal face. Both branches are written in numerically stable order with a common nonzero denominator. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff RealInnerProductSpace
namespace UV.FixedShell
open UV.SectorPlane UV.FurtherOptical Real

set_option maxHeartbeats 1600000

open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate

variable (p : Fibre) (T : ℝ)

def ret (t s : ℝ) := (closing p T:ℂ)⁻¹ •
  (evol p (t-T) * particle * evol p (-s))
def adv (t s : ℝ) := -((closing p T:ℂ)⁻¹ •
  (evol p t * hole * evol p (T-s)))
def green (t s : ℝ) := if s≤t then ret p T t s else adv p T t s

theorem glue :
    evol p (-T) * particle + hole * evol p T = (closing p T:ℂ) • (1:Spin) := by
  have hop : generator p * particle - hole * generator p =
      (kinetic p:ℂ) • (1:Spin) := opposite ..
  rw [evol_formula,evol_formula,mul_neg,Real.cosh_neg,Real.sinh_neg,neg_div,
    sub_mul,mul_sub,mul_smul_comm,smul_mul_assoc,smul_mul_assoc,mul_smul_comm,one_mul,mul_one]
  have h : (closing p T:ℂ) • (1:Spin) =
      (cosh (freq p*T):ℂ) • (particle+hole) + ((sinh (freq p*T)/freq p:ℝ):ℂ) •
      (generator p * particle - hole * generator p) := by
    rw [hop,spin_pair,smul_smul,closing,Complex.ofReal_add,Complex.ofReal_mul,add_smul]
  rw [h,Complex.ofReal_neg]
  module

theorem jumps (hT : 0 ≤ T) (t s : ℝ) :
    ret p T t s - adv p T t s = evol p (t-s) := by
  have hc : (closing p T:ℂ) ≠ 0 := by
    exact_mod_cast (zero_lt_one.trans_le (closing_pos p hT).1).ne'
  have he := congrArg (fun M : Spin => evol p t * M * evol p (-s)) (glue p T)
  dsimp only at he
  rw [mul_add,add_mul,←mul_assoc,←evol_add,
    mul_assoc (evol p t) (hole * evol p T),mul_assoc hole,←evol_add,←mul_assoc (evol p t) hole,
    mul_smul_comm,mul_one,smul_mul_assoc,←evol_add] at he
  rw [ret,adv,sub_neg_eq_add,←smul_add,sub_eq_add_neg t T,sub_eq_add_neg T s,
    he,inv_smul_smul₀ hc,sub_eq_add_neg]

theorem initial (s : ℝ) : particle * adv p T 0 s = 0 := by
  rw [adv,evol_zero,one_mul,mul_neg,mul_smul_comm,←mul_assoc,particle_hole,
    zero_mul,smul_zero,neg_zero]

theorem terminal (s : ℝ) : hole * ret p T T s = 0 := by
  rw [ret,sub_self,evol_zero,one_mul,mul_smul_comm,←mul_assoc,hole_particle,
    zero_mul,smul_zero]

theorem jump_diagonal (hT : 0≤T) (t : ℝ) : ret p T t t - adv p T t t = 1 := by
  rw [jumps p T hT,sub_self,evol_zero]

theorem pull_left (t u s : ℝ) :
    evol p (t-u) * ret p T u s = ret p T t s ∧
    evol p (t-u) * adv p T u s = adv p T t s := by
  have h₁ : t-u+(u-T)=t-T := by ring
  have h₂ : t-u+u=t := sub_add_cancel _ _
  constructor
  · rw [ret,ret,mul_smul_comm,←mul_assoc,←mul_assoc,←evol_add,h₁]
  · rw [adv,adv,mul_neg,mul_smul_comm,←mul_assoc,←mul_assoc,←evol_add,h₂]

end UV.FixedShell

end

/-! Uniform operator-norm bounds up to the actual endpoint faces. Both one-sided values at the discontinuity are bounded independently of momentum and hopping strength. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff RealInnerProductSpace
namespace UV.FixedShell
open UV.SectorPlane UV.FurtherOptical Real

set_option maxHeartbeats 1600000

open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate

scoped instance spinMeasurable : MeasurableSpace Spin := borel Spin
scoped instance spinBorel : BorelSpace Spin := ⟨rfl⟩

variable (p : Fibre) {T : ℝ}

theorem sandwich_bound (hT : 0≤T) {x y : ℝ} (h : |x|+|y| ≤ T)
    {M : Spin} (hM : ‖M‖ ≤ 1) :
    ‖(closing p T:ℂ)⁻¹ • (evol p x * M * evol p y)‖ ≤ 2 := by
  have hc := zero_lt_one.trans_le (closing_pos p hT).1
  rw [norm_smul,norm_inv,Complex.norm_real,Real.norm_of_nonneg hc.le,inv_mul_le_iff₀ hc]
  calc
    _ ≤ ‖evol p x * M‖ * ‖evol p y‖ := norm_mul_le _ _
    _ ≤ (exp (freq p*|x|)*1)*exp (freq p*|y|) :=
      mul_le_mul ((norm_mul_le _ _).trans
        (mul_le_mul (evol_norm p x) hM (norm_nonneg _) (exp_pos _).le))
        (evol_norm p y) (norm_nonneg _) (by positivity)
    _ ≤ exp (freq p*T) := by
      rw [mul_one,←exp_add,←mul_add]
      exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left h (freq_pos p).le)
    _ ≤ _ := by rw [mul_comm (closing p T)]; exact (closing_pos p hT).2

theorem green_bound {t s : ℝ} (ht : t ∈ Icc 0 T) (hs : s ∈ Icc 0 T) :
    ‖green p T t s‖ ≤ 2 := by
  have hT := ht.1.trans ht.2
  unfold green
  split_ifs with h
  · refine sandwich_bound p hT ?_ particle_norm
    rw [abs_of_nonpos (sub_nonpos.mpr ht.2),abs_neg,abs_of_nonneg hs.1]
    linarith
  rw [adv,norm_neg]
  refine sandwich_bound p hT ?_ hole_norm
  rw [abs_of_nonneg ht.1,abs_of_nonneg (sub_nonneg.mpr hs.2)]
  linarith

theorem green_meas (T : ℝ) :
    Measurable (fun z : ℝ × ℝ => green p T z.1 z.2) := by
  have hu : Continuous (evol p) := continuous_iff_continuousAt.mpr
    fun x => (evol_step p x).continuousAt
  have h₁ : Continuous (fun z : ℝ × ℝ => ret p T z.1 z.2) := by unfold ret; fun_prop
  have h₂ : Continuous (fun z : ℝ × ℝ => adv p T z.1 z.2) := by unfold adv; fun_prop
  exact Measurable.ite (measurableSet_le measurable_snd measurable_fst)
    h₁.measurable h₂.measurable

end UV.FixedShell

end

/-! Differentiate inside each open time chamber, leaving the discontinuity as an explicit boundary jump. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff RealInnerProductSpace
namespace UV.FixedShell
open UV.SectorPlane UV.FurtherOptical Real

set_option maxHeartbeats 1600000

open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate

variable (p : Fibre) (T : ℝ)

def branch (z : Bool) := if z then ret p T else adv p T

theorem slide_left (z : Bool) (t u s : ℝ) :
    evol p (t-u) * branch p T z u s = branch p T z t s := by
  cases z
  · exact (pull_left p T t u s).2
  · exact (pull_left p T t u s).1

theorem slide_right (z : Bool) (t u s : ℝ) :
    branch p T z t u * evol p (u-s) = branch p T z t s := by
  cases z
  · change adv p T t u * _ = adv p T t s
    rw [adv,adv,neg_mul,smul_mul_assoc,mul_assoc _ (evol p (T-u)),←evol_add,
      show T-u+(u-s)=T-s by ring]
  · change ret p T t u * _ = ret p T t s
    rw [ret,ret,smul_mul_assoc,mul_assoc _ (evol p (-u)),←evol_add,
      show -u+(u-s) = -s by ring]

theorem branch_first (z : Bool) (t s : ℝ) :
    HasDerivAt (fun x => branch p T z x s) (-(generator p * branch p T z t s)) t := by
  have h := ((evol_step p (t-t)).scomp (h := fun x => x-t) t ((hasDerivAt_id' t).sub_const t)).mul_const
    (branch p T z t s)
  simpa only [Function.comp_def,slide_left,sub_self,evol_zero,one_smul,mul_one,neg_mul] using h

theorem branch_second (z : Bool) (t s : ℝ) :
    HasDerivAt (fun x => branch p T z t x) (branch p T z t s * generator p) s := by
  have h := ((evol_step p (s-s)).scomp s ((hasDerivAt_id' s).const_sub s)).const_mul
    (branch p T z t s)
  simpa only [Function.comp_def,slide_right,sub_self,evol_zero,neg_smul,one_smul,
    mul_one,neg_neg] using h

theorem product_step (r : Fibre) (b d : Bool) (t s u : ℝ) :
    HasDerivAt (fun x => branch p T b t x * branch r T d x s)
      (branch p T b t u * (generator p - generator r) * branch r T d u s) u := by
  have hv := (branch_second p T b t u).fun_mul (branch_first r T d u s)
  simpa only [mul_add,add_mul,mul_assoc,mul_neg,neg_mul,sub_eq_add_neg] using hv

end UV.FixedShell

end

/-! Integrate a smooth chamber exactly. The endpoint values for the primitive are the appropriate one-sided limits, independent of the convention at a jump. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff RealInnerProductSpace
namespace UV.FixedShell
open UV.SectorPlane UV.FurtherOptical Real

set_option maxHeartbeats 1600000

open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate

variable (p r : Fibre) (T t s : ℝ)

def insertion (u : ℝ) := green p T t u * (generator p - generator r) * green r T u s
def primitive (b d : Bool) (u : ℝ) := branch p T b t u * branch r T d u s

theorem segment (b d : Bool) {a c : ℝ} (hac : a ≤ c)
    (hc : ∀ u ∈ Ioo a c, green p T t u = branch p T b t u ∧
      green r T u s = branch r T d u s) :
    IntervalIntegrable (insertion p r T t s) volume a c ∧
    (∫ u in a..c, insertion p r T t s u) =
      primitive p r T t s b d c - primitive p r T t s b d a := by
  have hi : IntervalIntegrable (insertion p r T t s) volume a c := by
    let f := fun u => branch p T b t u * (generator p - generator r) * branch r T d u s
    have hf : Continuous f :=
      ((continuous_iff_continuousAt.mpr fun u =>
        (branch_second p T b t u).continuousAt).mul continuous_const).mul
          (continuous_iff_continuousAt.mpr fun u => (branch_first r T d u s).continuousAt)
    have hfi := hf.intervalIntegrable a c (μ := volume)
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hac] at hfi ⊢
    refine hfi.congr_fun (fun u hu => ?_) measurableSet_Ioo
    rw [insertion,(hc u hu).1,(hc u hu).2]
  refine ⟨hi,intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hac
    (f := primitive p r T t s b d)
    (continuous_iff_continuousAt.mpr (fun u =>
      (product_step p T r b d t s u).continuousAt)).continuousOn (fun u hu => ?_) hi⟩
  rw [insertion,(hc u hu).1,(hc u hu).2]
  exact product_step p T r b d t s u

theorem at_start : primitive p r T t s true false 0 = 0 := by
  change ret p T t 0 * adv r T 0 s = 0
  rw [ret,neg_zero,evol_zero,mul_one,smul_mul_assoc,mul_assoc,initial,mul_zero,smul_zero]

theorem at_end : primitive p r T t s false true T = 0 := by
  change adv p T t T * ret r T T s = 0
  rw [adv,sub_self,evol_zero,mul_one,neg_mul,smul_mul_assoc,mul_assoc,terminal,
    mul_zero,smul_zero,neg_zero]

theorem jump_left (hT : 0≤T) (d : Bool) :
    primitive p r T t s true d t - primitive p r T t s false d t =
      branch r T d t s := by
  rw [primitive,primitive,←sub_mul]
  change (ret p T t t - adv p T t t)*_ = _
  rw [jump_diagonal p T hT,one_mul]

theorem jump_right (hT : 0≤T) (b : Bool) :
    primitive p r T t s b true s - primitive p r T t s b false s =
      branch p T b t s := by
  rw [primitive,primitive,←mul_sub]
  change _ * (ret r T s s - adv r T s s) = _
  rw [jump_diagonal r T hT,mul_one]

end UV.FixedShell

end

/-! The mixed Green resolvent identity on the full time square, including coincident vertices, without an operator-norm power series in the hopping. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff RealInnerProductSpace
namespace UV.FixedShell
open UV.SectorPlane UV.FurtherOptical Real

set_option maxHeartbeats 1600000

open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate

variable (p r : Fibre) {T t s : ℝ}

theorem resolvent_identity (ht : t ∈ Icc 0 T) (hs : s ∈ Icc 0 T) :
    IntervalIntegrable (insertion p r T t s) volume 0 T ∧
    (∫ u in (0:ℝ)..T,insertion p r T t s u) = green r T t s - green p T t s := by
  have hT := ht.1.trans ht.2
  by_cases h : s ≤ t
  · obtain ⟨ha,ha'⟩ := segment p r T t s true false hs.1 (fun u hu => by
      simp [green,branch,hu.2.le.trans h,not_le.mpr hu.2])
    obtain ⟨hb,hb'⟩ := segment p r T t s true true h (fun u hu => by
      simp [green,branch,hu.1.le,hu.2.le])
    obtain ⟨hc,hc'⟩ := segment p r T t s false true ht.2 (fun u hu => by
      simp [green,branch,not_le.mpr hu.1,h.trans hu.1.le])
    refine ⟨(ha.trans hb).trans hc,?_⟩
    rw [←intervalIntegral.integral_add_adjacent_intervals (ha.trans hb) hc,
      ←intervalIntegral.integral_add_adjacent_intervals ha hb,ha',hb',hc',at_start,at_end,
      green,green,if_pos h,if_pos h]
    change _ = branch r T true t s - branch p T true t s
    rw [←jump_left p r T t s hT true,←jump_right p r T t s hT true]
    abel
  have h' := le_of_not_ge h
  obtain ⟨ha,ha'⟩ := segment p r T t s true false ht.1 (fun u hu => by
    simp [green,branch,hu.2.le,not_le.mpr (hu.2.trans_le h')])
  obtain ⟨hb,hb'⟩ := segment p r T t s false false h' (fun u hu => by
    simp [green,branch,not_le.mpr hu.1,not_le.mpr hu.2])
  obtain ⟨hc,hc'⟩ := segment p r T t s false true hs.2 (fun u hu => by
    simp [green,branch,not_le.mpr (h'.trans_lt hu.1),hu.1.le])
  refine ⟨(ha.trans hb).trans hc,?_⟩
  rw [←intervalIntegral.integral_add_adjacent_intervals (ha.trans hb) hc,
    ←intervalIntegral.integral_add_adjacent_intervals ha hb,ha',hb',hc',at_start,at_end,
    green,green,if_neg h,if_neg h]
  change _ = branch r T false t s - branch p T false t s
  rw [←jump_left p r T t s hT false,←jump_right p r T t s hT false]
  abel

def empty := {p with g := 0}

theorem unperturbed : generator (empty p) = (kinetic p:ℂ) • beta := by
  rw [generator_split,mixing]
  have he : vhop (empty p).g (empty p).τ (empty p).k = 0 := by
    rw [vhop_apply (empty p).ht]; simp [empty]
  have hn : alpha 0 = 0 := norm_eq_zero.mp (by rw [alpha_norm,norm_zero])
  rw [he,hn,add_zero]
  rfl

theorem insert_hop (ht : t ∈ Icc 0 T) (hs : s ∈ Icc 0 T) :
    green p T t s - green (empty p) T t s =
      -(∫ u in (0:ℝ)..T,green (empty p) T t u * mixing p * green p T u s) := by
  have h := (resolvent_identity (empty p) p ht hs).2
  have hh : generator (empty p) - generator p = -mixing p := by
    rw [unperturbed,generator_split]; abel
  simp only [insertion,hh,mul_neg,neg_mul,intervalIntegral.integral_neg] at h
  exact h.symm

end UV.FixedShell

end

/-! Sharp positive vacuum normalization at zero electric order. The empty particle–hole preparation divides out the complete number-preserving transfer. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff RealInnerProductSpace
namespace UV.FixedShell
open UV.SectorPlane UV.FurtherOptical Real

set_option maxHeartbeats 1600000

open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate

variable (p : Fibre)

theorem frequency_gap : kinetic p ≤ freq p ∧ freq p ≤ kinetic p + ‖mixing p‖ := by
  have hc := kinetic_pos p
  constructor
  · apply (sq_le_sq₀ hc.le (freq_pos p).le).mp
    unfold freq repairSlotEnergy kinetic
    rw [repair_clifford_norm_sq]
    exact le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (sq_nonneg _))
  · rw [←generator_norm,generator_split]
    refine (norm_add_le _ _).trans_eq ?_
    rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg hc.le,beta_norm,mul_one]

theorem closing_le {T : ℝ} (hT : 0 ≤ T) :
    closing p T ≤ exp (freq p*T) := by
  rw [closing,←Real.cosh_add_sinh,add_le_add_iff_left]
  have h := div_nonneg
    (sinh_nonneg_iff.mpr (mul_nonneg (freq_pos p).le hT)) (freq_pos p).le
  exact (mul_le_mul_of_nonneg_left (frequency_gap p).1 h).trans_eq
    (div_mul_cancel₀ _ (freq_pos p).ne')

theorem closing_lower (T : ℝ) : exp (kinetic p*T) ≤ closing p T := by
  let x := kinetic p * T
  let y := freq p * T
  let r := kinetic p / freq p
  have h (u : ℝ) : exp x * (u-x+1) ≤ exp u := by
    refine (mul_le_mul_of_nonneg_left (Real.add_one_le_exp (u-x)) (exp_pos x).le).trans_eq ?_
    rw [←exp_add,show x+(u-x) = u by ring]
  have hr : 0 ≤ r := div_nonneg (kinetic_pos p).le (freq_pos p).le
  have hb : r ≤ 1 := (div_le_one (freq_pos p)).mpr (frequency_gap p).1
  have he : r*y=x := by
    dsimp [r,y,x]
    rw [←mul_assoc,div_mul_cancel₀ _ (freq_pos p).ne']
  have hf : closing p T = ((1+r)*exp y + (1-r)*exp (-y))/2 := by
    unfold closing
    change cosh y + sinh y/freq p * kinetic p = _
    rw [Real.cosh_eq,Real.sinh_eq]
    unfold r
    ring
  rw [hf]
  have h₁ := mul_le_mul_of_nonneg_left (h y) (show 0≤1+r by positivity)
  have h₂ := mul_le_mul_of_nonneg_left (h (-y)) (sub_nonneg.mpr hb)
  change exp x ≤ _
  linear_combination (norm := ring) h₁ / 2 + h₂ / 2 - (exp x) * he
  exact le_rfl

def slotLog (T : ℝ) := 2*(Real.log (closing p T) - kinetic p*T)

theorem log_bounds {T : ℝ} (hT : 0≤T) :
    0 ≤ slotLog p T ∧ slotLog p T ≤ 2*T*‖mixing p‖ := by
  have hd := zero_lt_one.trans_le (closing_pos p hT).1
  have h := Real.log_le_log (exp_pos _) (closing_lower p T)
  have h' := Real.log_le_log hd (closing_le p hT)
  rw [Real.log_exp] at h h'
  unfold slotLog
  constructor
  · linarith
  · nlinarith [mul_le_mul_of_nonneg_right (frequency_gap p).2 hT]

theorem slot_weight {T : ℝ} (hT : 0≤T) :
    exp (slotLog p T) = (closing p T / exp (kinetic p*T))^2 := by
  rw [slotLog,two_mul,exp_add,exp_sub,exp_log (zero_lt_one.trans_le (closing_pos p hT).1),sq]

end UV.FixedShell

end

/-! The actual four-slot hole compression and its normalized determinant. The reciprocal product converges by a summable logarithm at every real pair coupling. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff RealInnerProductSpace
namespace UV.FixedShell
open UV.SectorPlane UV.FurtherOptical Real

set_option maxHeartbeats 1600000

open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate


def otherAxis : Spin := euclideanGamma 1

theorem other_square : otherAxis * otherAxis = 1 := by
  simpa [otherAxis,diracSlash_single] using
    diracSlash_sq (EuclideanSpace.single 1 (1:ℝ))

theorem exchange_slots : otherAxis * particle = hole * otherAxis ∧
    otherAxis * hole = particle * otherAxis := by
  have h : beta*otherAxis + otherAxis*beta = 0 := by
    rw [beta,massAxis,diracSlash_single,otherAxis,euclideanGamma_clifford,if_neg (by decide)]
  have he := eq_neg_of_add_eq_zero_right h
  rw [particle_expr,hole_expr]
  simp only [mul_smul_comm,smul_mul_assoc,mul_add,add_mul,mul_neg,neg_mul,
    mul_one,one_mul,he,sub_eq_add_neg,neg_neg]
  exact ⟨trivial,trivial⟩

theorem slot_det_square (z : ℂ) :
    Matrix.det (particle + z • hole)^2 = z^4 := by
  let A := particle + z • hole
  let B := hole + z • particle
  have h : otherAxis*A*otherAxis = B := by
    have he := exchange_slots
    unfold A B
    rw [mul_add,he.1,mul_smul_comm,he.2,add_mul,smul_mul_assoc,
      mul_assoc,mul_assoc particle,other_square,mul_one,mul_one]
  have hd : A.det=B.det := by
    rw [←h,Matrix.det_mul,Matrix.det_mul,mul_comm otherAxis.det, mul_assoc,←Matrix.det_mul,
      other_square,Matrix.det_one,mul_one]
  have ha : A*B=z • (1:Spin) := by
    simp only [A,B,add_mul,mul_add,smul_mul_assoc,mul_smul_comm,hole_particle,
      particle_hole,hole_sq,particle_sq,smul_zero,zero_add,add_zero,←smul_add,add_comm hole particle,spin_pair]
  change A.det^2=_
  rw [sq]
  calc
    _ = A.det * B.det := congrArg (A.det * ·) hd
    _ = _ := by rw [←Matrix.det_mul,ha,Matrix.det_smul,Matrix.det_one,mul_one,Fintype.card_fin]

theorem determinant_two (z : ℝ) (hz : 0≤z) :
    Matrix.det (particle + (z:ℂ) • hole) = (z:ℂ)^2 := by
  let w : ℂ := (sqrt z:ℂ)
  have hw : w^2 = (z:ℂ) := by unfold w; rw [←Complex.ofReal_pow,sq_sqrt hz]
  have he : particle + (z:ℂ) • hole =
      (particle + w • hole) * (particle + w • hole) := by
    rw [sq] at hw
    simp only [add_mul,mul_add,smul_mul_assoc,mul_smul_comm,hole_particle,particle_hole,
      particle_sq,hole_sq,smul_zero,zero_add,add_zero,smul_smul,hw]
  rw [he,Matrix.det_mul,←sq,slot_det_square,←hw]
  ring

def compressed (p : Fibre) (T : ℝ) := particle + hole * evol p T * hole

theorem det_compressed (p : Fibre) {T : ℝ} (hT : 0≤T) :
    Matrix.det (compressed p T) = (closing p T:ℂ)^2 := by
  have h : hole * evol p T * hole = (closing p T:ℂ) • hole :=
    (repair_slab_hole_endpoint p.hm p.ht.le hT p.g p.k).1
  rw [compressed,h,determinant_two _ (zero_le_one.trans (closing_pos p hT).1)]

structure Model where
  m : ℝ
  τ : ℝ
  g : ℝ
  δ : Fin 3 → ℝ
  hm : 0 < m
  ht : 0 < τ
  hd : ∀ i,0<δ i

def atSite (M : Model) (j : Site) : Fibre :=
  ⟨M.m,M.τ,M.g,orderedTorusMomentum M.δ j,M.hm,M.ht⟩

theorem mix_sum (M : Model) : Summable (fun j => ‖mixing (atSite M j)‖) := by
  obtain ⟨D,_,hf⟩ := translated_gaussian M.hd M.ht
  obtain ⟨B,_,hv⟩ := hop_derivatives M.ht M.g 0
  refine ((hf 0).1.mul_left B).of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => ?_)
  rw [mixing,alpha_norm]
  simpa only [norm_iteratedFDeriv_zero,add_zero,atSite] using hv (orderedTorusMomentum M.δ j)

theorem log_summable (M : Model) {T : ℝ} (hT : 0≤T) :
    Summable (fun j => slotLog (atSite M j) T) :=
  ((mix_sum M).mul_left (2*T)).of_nonneg_of_le
    (fun j => (log_bounds (atSite M j) hT).1) (fun j => (log_bounds (atSite M j) hT).2)

def zeroChargeVacuum (M : Model) (T : ℝ) := exp (∑' j, slotLog (atSite M j) T)

theorem vacuum_product (M : Model) {T : ℝ} (hT : 0≤T) :
    1 ≤ zeroChargeVacuum M T ∧
    HasProd (fun j => (closing (atSite M j) T / exp (kinetic (atSite M j)*T))^2)
      (zeroChargeVacuum M T) := by
  refine ⟨Real.one_le_exp_iff.mpr (tsum_nonneg fun j => (log_bounds _ hT).1),?_⟩
  have h := (Real.continuous_exp.tendsto _).comp (log_summable M hT).hasSum
  change Tendsto (fun s : Finset Site => exp (∑ j ∈ s,slotLog (atSite M j) T))
    atTop (𝓝 (zeroChargeVacuum M T)) at h
  simpa only [HasProd,Real.exp_sum,slot_weight _ hT] using h

end UV.FixedShell

end

/-! The free diagonal Green kernel is one-sided in each slot. This accounts for the empty, normal-ordered preparation in the relative determinant. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff RealInnerProductSpace
namespace UV.FixedShell
open UV.SectorPlane UV.FurtherOptical Real

set_option maxHeartbeats 1600000

open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate

variable (p : Fibre) (T : ℝ)

theorem emp_kinetic : kinetic (empty p) = kinetic p := rfl
theorem emp_freq : freq (empty p) = kinetic p := by
  rw [←generator_norm,unperturbed,norm_smul,beta_norm,mul_one,Complex.norm_real,
    Real.norm_of_nonneg (kinetic_pos p).le]

theorem emp_closing : closing (empty p) T = exp (kinetic p*T) := by
  rw [closing,emp_freq,emp_kinetic,div_mul_cancel₀ _ (kinetic_pos p).ne',Real.cosh_add_sinh]

theorem beta_hole : beta * hole = -hole ∧ hole * beta = -hole := by
  rw [hole_expr,mul_smul_comm,smul_mul_assoc,mul_sub,sub_mul,mul_one,one_mul,beta_sq]
  constructor <;> module

theorem beta_particle : beta * particle = particle ∧ particle * beta = particle := by
  rw [particle_expr,mul_smul_comm,smul_mul_assoc,mul_add,add_mul,mul_one,one_mul,beta_sq]
  constructor <;> module

theorem positive_slot (t : ℝ) :
    evol (empty p) t * particle = (exp (-(kinetic p*t)):ℂ) • particle ∧
    particle * evol (empty p) t = (exp (-(kinetic p*t)):ℂ) • particle := by
  rw [evol_formula,emp_freq,unperturbed,←Real.cosh_sub_sinh]
  simp only [sub_mul,mul_sub,smul_mul_assoc,mul_smul_comm,mul_one,one_mul,
    beta_particle.1,beta_particle.2,smul_smul,←Complex.ofReal_mul,
    div_mul_cancel₀ _ (kinetic_pos p).ne',Complex.ofReal_sub,sub_smul,and_self]

theorem negative_slot (t : ℝ) :
    evol (empty p) t * hole = (exp (kinetic p*t):ℂ) • hole ∧
    hole * evol (empty p) t = (exp (kinetic p*t):ℂ) • hole := by
  rw [evol_formula,emp_freq,unperturbed,←Real.cosh_add_sinh]
  simp only [sub_mul,mul_sub,smul_mul_assoc,mul_smul_comm,mul_one,one_mul,
    beta_hole.1,beta_hole.2,smul_smul,←Complex.ofReal_mul,
    div_mul_cancel₀ _ (kinetic_pos p).ne',Complex.ofReal_add,add_smul,smul_neg,sub_neg_eq_add,and_self]

theorem ret_free (t s : ℝ) :
    ret (empty p) T t s = (exp (-(kinetic p*(t-s))):ℂ) • particle := by
  rw [ret,emp_closing,(positive_slot p _).1,smul_mul_assoc,(positive_slot p _).2,
    smul_smul,smul_smul,←Complex.ofReal_inv,←Complex.ofReal_mul,←Complex.ofReal_mul,←exp_neg,
    ←exp_add,←exp_add]
  rw [show -(kinetic p*T)+ -(kinetic p*(t-T)) + -(kinetic p*(-s)) = -(kinetic p*(t-s)) by ring]

theorem adv_free (t s : ℝ) :
    adv (empty p) T t s = -((exp (kinetic p*(t-s)):ℂ) • hole) := by
  rw [adv,emp_closing,(negative_slot p _).1,smul_mul_assoc,(negative_slot p _).2,
    smul_smul,smul_smul,←Complex.ofReal_inv,←Complex.ofReal_mul,←Complex.ofReal_mul,←exp_neg,
    ←exp_add,←exp_add]
  rw [show -(kinetic p*T)+kinetic p*t+kinetic p*(T-s)=kinetic p*(t-s) by ring]

theorem free_green (t s : ℝ) : green (empty p) T t s =
    if s≤t then (exp (-(kinetic p*(t-s))):ℂ) • particle
      else -((exp (kinetic p*(t-s)):ℂ) • hole) := by
  rw [green,ret_free,adv_free]

end UV.FixedShell

end

/-! Coordinate estimates in the same spin representation. Projecting the Green kernel to entries introduces no dependence on a carrier or a photon momentum. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff RealInnerProductSpace
namespace UV.FixedShell
open UV.SectorPlane UV.FurtherOptical Real

set_option maxHeartbeats 1600000

open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate

abbrev Slot := Fin 4

def readSpin (i j : Slot) : Spin →L[ℂ] ℂ :=
  LinearMap.toContinuousLinearMap
    ({ toFun := fun A => A i j
       map_add' := fun _ _ => rfl
       map_smul' := fun _ _ => rfl } : Spin →ₗ[ℂ] ℂ)

theorem spin_read (i j : Slot) (A : Spin) : readSpin i j A = A i j := rfl

theorem spin_bound (i j : Slot) (A : Spin) : ‖A i j‖ ≤ ‖A‖ := by
  let v : EuclideanSpace ℂ Slot := EuclideanSpace.single j 1
  have h : ‖v‖=1 := by simp [v]
  have he := A.l2_opNorm_mulVec v
  rw [h,mul_one] at he
  refine le_trans ?_ he
  refine le_trans ?_ (PiLp.norm_apply_le _ i)
  change ‖A i j‖ ≤ ‖(A.mulVec v) i‖
  simp [v,Matrix.mulVec,dotProduct,EuclideanSpace.single_apply]

theorem alpha_cont : Continuous alpha := by
  suffices Isometry alpha from this.continuous
  refine Isometry.of_dist_eq fun x y => ?_
  have hd : slabVector (x-y) = slabVector x - slabVector y := by
    ext i
    cases i using Fin.cases <;> simp [slabVector]
  have ha : alpha x-alpha y = alpha (x-y) := by rw [alpha,alpha,alpha,hd,slash_sub]
  rw [dist_eq_norm_sub,dist_eq_norm_sub,ha,alpha_norm]

theorem phase_spin (x : K) : beta * alpha x * beta = -alpha x := by
  rw [eq_neg_of_add_eq_zero_left (flip x),neg_mul,mul_assoc,beta_sq,mul_one]

theorem off_trace (x : K) : Matrix.trace (alpha x) = 0 := slash_trace_zero _

theorem odd_zero {A : Spin} (h : beta*A*beta = -A) : A.trace = 0 := by
  have he := congrArg Matrix.trace h
  rw [Matrix.trace_neg,Matrix.trace_mul_comm,←mul_assoc,beta_sq,one_mul] at he
  linear_combination he / 2

theorem mixed_zero (p : Fibre) (T t s : ℝ) (x : K) :
    Matrix.trace (green (empty p) T t s * alpha x) = 0 := by
  have hz : (beta*alpha x).trace = 0 := by
    have he := congrArg Matrix.trace (flip x)
    rw [Matrix.trace_add,Matrix.trace_mul_comm (alpha x),Matrix.trace_zero] at he
    linear_combination he / 2
  rw [free_green]
  split_ifs
  · rw [smul_mul_assoc,particle_expr,smul_mul_assoc,add_mul,one_mul,
      Matrix.trace_smul,Matrix.trace_smul,Matrix.trace_add,off_trace,hz]
    simp
  rw [neg_mul,smul_mul_assoc,hole_expr,smul_mul_assoc,sub_mul,one_mul,
    Matrix.trace_neg,Matrix.trace_smul,Matrix.trace_smul,Matrix.trace_sub,off_trace,hz]
  simp

end UV.FixedShell

end

/-! Pre-insertion values for the transfer determinant. At a marked time they differ from post-insertion values by exactly the identity. The jump cancels in the relative variation. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff RealInnerProductSpace
namespace UV.FixedShell
open UV.SectorPlane UV.FurtherOptical Real

set_option maxHeartbeats 1600000

open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate

variable (p : Fibre)

def before (T t s : ℝ) := if s<t then ret p T t s else adv p T t s

theorem before_bound {T t s : ℝ} (ht : t ∈ Icc 0 T) (hs : s ∈ Icc 0 T) :
    ‖before p T t s‖ ≤ 2 := by
  by_cases h : s<t
  · have hi := green_bound p ht hs
    rw [green,if_pos h.le] at hi
    rw [before,if_pos h]
    exact hi
  rw [before,if_neg h,adv,norm_neg]
  refine sandwich_bound p (ht.1.trans ht.2) ?_ hole_norm
  rw [abs_of_nonneg ht.1,abs_of_nonneg (sub_nonneg.mpr hs.2)]
  linarith

theorem before_meas (T : ℝ) :
    Measurable (fun z : ℝ × ℝ => before p T z.1 z.2) := by
  have hu : Continuous (evol p) := continuous_iff_continuousAt.mpr
    fun x => (evol_step p x).continuousAt
  have h₁ : Continuous (fun z : ℝ × ℝ => ret p T z.1 z.2) := by unfold ret; fun_prop
  have h₂ : Continuous (fun z : ℝ × ℝ => adv p T z.1 z.2) := by unfold adv; fun_prop
  exact Measurable.ite (measurableSet_lt measurable_snd measurable_fst)
    h₁.measurable h₂.measurable

theorem before_jump {T : ℝ} (ht : 0≤T) (t s : ℝ) :
    before p T t s = green p T t s - if s=t then 1 else 0 := by
  rcases lt_trichotomy s t with h|rfl|h
  · simp [before,green,h,h.le,h.ne]
  · rw [before,if_neg (lt_irrefl _),green,if_pos le_rfl,if_pos rfl]
    rw [←jump_diagonal p T ht s]
    abel
  · simp [before,green,h.not_gt,h.not_ge,h.ne']

theorem before_difference {T t s : ℝ} (ht : t∈Icc 0 T) (hs : s∈Icc 0 T) :
    before p T t s - before (empty p) T t s =
      -(∫ u in (0:ℝ)..T,green (empty p) T t u * mixing p * green p T u s) := by
  rw [before_jump _ (ht.1.trans ht.2),before_jump _ (ht.1.trans ht.2),
    sub_sub_sub_cancel_right,insert_hop p ht hs]

theorem before_off {T : ℝ} (ht : 0≤T) (t : ℝ) (x : K) :
    Matrix.trace (before (empty p) T t t * alpha x) = 0 := by
  rw [before_jump _ ht,if_pos rfl,sub_mul,one_mul,Matrix.trace_sub,mixed_zero,
    off_trace,sub_zero]

def endpointGreen (pre : Bool) (T t s : ℝ) :=
  if pre then before p T t s else green p T t s

theorem endpoint_bound (pre : Bool) {T t s : ℝ} (ht : t∈Icc 0 T) (hs : s∈Icc 0 T) :
    ‖endpointGreen p pre T t s‖ ≤ 2 := by
  unfold endpointGreen
  split
  · exact before_bound p ht hs
  · exact green_bound p ht hs

theorem endpoint_meas (pre : Bool) (T : ℝ) :
    Measurable (fun z : ℝ × ℝ => endpointGreen p pre T z.1 z.2) := by
  cases pre
  · exact green_meas p T
  · exact before_meas p T

end UV.FixedShell

end

/-! Identify the pulse-source matrices for arbitrary finite sets of reciprocal modes, times and spin slots. The bulk propagator is exactly the slab Green function with the pre-insertion value on the jump. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff RealInnerProductSpace
namespace UV.FixedShell
open UV.SectorPlane UV.FurtherOptical Real

set_option maxHeartbeats 1600000

open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate

open Matrix

variable {I J : Type} [DecidableEq J]

structure Grid (I J : Type) where
  mode : J → Fibre
  site : I → J
  slot : I → Slot
  time : I → ℝ

namespace Grid
variable (r : Grid I J) (T : ℝ)

def past : Sq I := Matrix.of fun i j =>
  if r.site i = r.site j ∧ r.time j < r.time i then
    evol (r.mode (r.site i)) (r.time i-r.time j) (r.slot i) (r.slot j) else 0

def kernel : Sq I := Matrix.of fun i j =>
  if r.site i = r.site j then
    before (r.mode (r.site i)) T (r.time i) (r.time j) (r.slot i) (r.slot j) else 0

def start : Matrix I (J × Slot) ℂ := Matrix.of fun i j =>
  if r.site i = j.1 then (evol (r.mode (r.site i)) (r.time i) * hole) (r.slot i) j.2 else 0

def back : Matrix (J × Slot) I ℂ := Matrix.of fun i j =>
  if r.site j = i.1 then ((closing (r.mode i.1) T:ℂ)⁻¹ •
    (hole * evol (r.mode i.1) (T-r.time j))) i.2 (r.slot j) else 0

def finish : Matrix (J × Slot) I ℂ := Matrix.of fun i j =>
  if r.site j = i.1 then (hole * evol (r.mode i.1) (T-r.time j)) i.2 (r.slot j) else 0

def base : Sq (J × Slot) := Matrix.of fun i j =>
  if i.1 = j.1 then compressed (r.mode i.1) T i.2 j.2 else 0

theorem past_retarded : Retarded r.time r.past := by
  intro i j h
  rw [past,Matrix.of_apply,if_neg (fun e => not_lt.mpr h e.2)]

variable [Fintype J]

theorem return_entry (i j : I) :
    (r.start*r.back T) i j =
      if r.site i = r.site j then -adv (r.mode (r.site i)) T
        (r.time i) (r.time j) (r.slot i) (r.slot j) else 0 := by
  rw [Matrix.mul_apply,Fintype.sum_prod_type]
  rw [Finset.sum_eq_single (r.site i)]
  · by_cases he : r.site i = r.site j
    · rw [if_pos he,adv,Matrix.neg_apply,neg_neg]
      have hm (p : Fibre) : evol p (r.time i) * hole *
          ((closing p T:ℂ)⁻¹ • (hole * evol p (T-r.time j))) =
          (closing p T:ℂ)⁻¹ • (evol p (r.time i) * hole * evol p (T-r.time j)) := by
        rw [mul_smul_comm,←mul_assoc,mul_assoc _ hole hole,hole_sq]
      rw [←hm,Matrix.mul_apply]
      exact Finset.sum_congr rfl fun k _ => by simp only [start,back,of_apply,if_pos rfl,if_pos he.symm]
    simp [start,back,he,Ne.symm he]
  · intro k _ hk
    simp [start,Ne.symm hk]
  · simp

theorem kernel_eq (ht : 0≤T) : r.past - r.start*r.back T = r.kernel T := by
  ext i j
  rw [Matrix.sub_apply,return_entry,past,kernel,of_apply,of_apply]
  by_cases he : r.site i=r.site j
  · rw [if_pos he,if_pos he,sub_neg_eq_add]
    by_cases hu : r.time j < r.time i
    · rw [if_pos ⟨he,hu⟩,before,if_pos hu,←jumps _ T ht,Matrix.sub_apply,sub_add_cancel]
    rw [if_neg (fun h => hu h.2),zero_add,before,if_neg hu]
  rw [if_neg (fun h => he h.1),if_neg he,if_neg he,sub_zero]

end Grid

end UV.FixedShell

end

/-! Exact Taylor germ of the normalized finite marked source. The small argument in the analytic proof is a variation about zero electric field. It places no restriction on the background hopping multiplier. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff RealInnerProductSpace
namespace UV.FixedShell
open UV.SectorPlane Real

set_option maxHeartbeats 1600000

open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate

open Matrix
variable {I : Type} [Fintype I] [DecidableEq I]

def loopSum (G V : Sq I) :=
  -(∑' n : ℕ, ((-(G*V))^(n+1)).trace / (n+1))

theorem det_variation (G V : Sq I) (h : ‖G*V‖<1) :
    (1+G*V).det = Complex.exp (loopSum G V) := by
  have hu := twoBand_contractive_det_series (-(G*V)) (by rwa [norm_neg])
  rwa [sub_neg_eq_add] at hu

theorem relative_source (D S : Sq I) {V C : ℝ → Sq I}
    (hv : ContinuousAt V 0) (hc : ContinuousAt C 0) (hv0 : V 0 = 0) (hc0 : C 0 = 0) :
    ∀ᶠ e in 𝓝 (0:ℝ),
      (1+D*V e).det/(1+S*C e).det = Complex.exp (loopSum D (V e)-loopSum S (C e)) := by
  have hD' : ContinuousAt (fun e => ‖D*V e‖) 0 := (continuousAt_const.mul hv).norm
  have hS' : ContinuousAt (fun e => ‖S*C e‖) 0 := (continuousAt_const.mul hc).norm
  have hD := hD'.eventually
    (gt_mem_nhds (show ‖D*V 0‖ < 1 by rw [hv0,mul_zero,norm_zero]; exact zero_lt_one))
  have hS := hS'.eventually
    (gt_mem_nhds (show ‖S*C 0‖ < 1 by rw [hc0,mul_zero,norm_zero]; exact zero_lt_one))
  filter_upwards [hD,hS] with e he hf
  rw [det_variation _ _ he,det_variation _ _ hf,Complex.exp_sub]

theorem open_variation (D V : Sq I) (hv : ‖D*V‖<1) :
    HasSum (fun n : ℕ => (-(D*V))^n * D) (Ring.inverse (1+D*V) * D) := by
  have h : ‖-(D*V)‖<1 := by rwa [norm_neg]
  have hg : HasSum (fun n : ℕ => (-(D*V))^n) (Ring.inverse (1-(-(D*V)))) := by
    rw [NormedRing.inverse_one_sub _ h]
    exact (summable_geometric_of_norm_lt_one h).hasSum
  rw [sub_neg_eq_add] at hg
  exact hg.mul_right D

end UV.FixedShell

end

/-! The hole boundary signal is the genuine evolved signal. Its determinant is the background determinant times the full finite-source determinant, for every real background hopping. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff RealInnerProductSpace
namespace UV.FixedShell
open UV.SectorPlane UV.FurtherOptical Real

set_option maxHeartbeats 1600000

open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate

open Matrix

theorem compress_back (p : Fibre) {T : ℝ} (hT : 0≤T) (s : ℝ) :
    compressed p T * ((closing p T:ℂ)⁻¹ • (hole * evol p (T-s))) =
      hole * evol p (T-s) := by
  have hh : hole * evol p T * hole = (closing p T:ℂ) • hole :=
    (repair_slab_hole_endpoint p.hm p.ht.le hT p.g p.k).1
  have hn : (closing p T:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
    (zero_lt_one.trans_le (closing_pos p hT).1).ne'
  rw [compressed,hh,mul_smul_comm,←mul_assoc,add_mul,particle_hole,zero_add,
    smul_mul_assoc,hole_sq,smul_mul_assoc,inv_smul_smul₀ hn]

namespace Grid
variable {I J : Type} [DecidableEq J] [Fintype J] (r : Grid I J) {T : ℝ}

theorem finish_eq (ht : 0≤T) : r.base T * r.back T = r.finish T := by
  ext i j
  rw [Matrix.mul_apply,Fintype.sum_prod_type]
  rw [Finset.sum_eq_single i.1]
  · by_cases he : r.site j = i.1
    · rw [finish,Matrix.of_apply,if_pos he,←compress_back _ ht,Matrix.mul_apply]
      exact Finset.sum_congr rfl fun k _ => by simp [base,back,he]
    simp [base,back,finish,he]
  · intro k _ hk
    simp [base,Ne.symm hk]
  · simp

variable [Fintype I] [DecidableEq I]

theorem transfer_det (ht : 0≤T) {V : Sq I} (hv : LocalTime r.time V) :
    (boundaryMatrix (r.base T) r.past V r.start (r.finish T)).det =
      (r.base T).det * (1+r.kernel T*V).det := by
  rw [←r.finish_eq ht,pulse_determinant r.past_retarded hv,r.kernel_eq ht]

end Grid

end UV.FixedShell

end

