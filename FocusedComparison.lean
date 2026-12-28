import UV.MovingSeamTrace
import UV.ContinueTwoBandFourierCycles

/-! The two angular carrier variables of a bounded time kernel. Time runs over the physical interval with no periodic identification. Each external angular frequency runs over ℝ. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff RealInnerProductSpace
namespace UV.FixedShell
open UV.SectorPlane Real

set_option maxHeartbeats 1600000

open UV.MovingChargedDepth SlabKernel
open scoped ComplexConjugate ENNReal

abbrev Edge := SlabKernel.Bounded ℝ
abbrev spanTime (T : ℝ) := (volume : Measure ℝ).restrict (Ioc 0 T)

theorem time_mass {T : ℝ} (hT : 0≤T) : (spanTime T).real univ = T := by
  simp [spanTime,Measure.real,Real.volume_Ioc,ENNReal.toReal_ofReal hT]

def headWave (T : ℝ) (A : Edge) (u y : ℝ) :=
  ∫ x,A.val x y * openingFourierWave u x ∂spanTime T
def tailWave (T : ℝ) (A : Edge) (v x : ℝ) :=
  ∫ y,A.val x y * openingFourierWave (-v) y ∂spanTime T
def port (T : ℝ) (A : Edge) (u v : ℝ) :=
  ∫ y,headWave T A u y * openingFourierWave (-v) y ∂spanTime T

theorem wave_meas : Measurable (fun z : ℝ × ℝ => openingFourierWave z.1 z.2) := by
  unfold openingFourierWave
  fun_prop

theorem head_meas (T : ℝ) (A : Edge) :
    Measurable (fun z : ℝ × ℝ => headWave T A z.1 z.2) :=
  ((A.measurable.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst))).mul
    (wave_meas.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))).stronglyMeasurable.integral_prod_right'.measurable

theorem tail_meas (T : ℝ) (A : Edge) :
    Measurable (fun z : ℝ × ℝ => tailWave T A z.1 z.2) :=
  ((A.measurable.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)).mul
    (wave_meas.comp ((measurable_fst.comp measurable_fst).neg.prodMk measurable_snd))).stronglyMeasurable.integral_prod_right'.measurable

theorem port_meas (T : ℝ) (A : Edge) :
    Measurable (fun z : ℝ × ℝ => port T A z.1 z.2) :=
  (((head_meas T A).comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).mul
    (wave_meas.comp ((measurable_snd.comp measurable_fst).neg.prodMk measurable_snd))).stronglyMeasurable.integral_prod_right'.measurable

theorem head_bound {T : ℝ} (hT : 0≤T) (A : Edge) (u y : ℝ) :
    ‖headWave T A u y‖ ≤ A.bound*T := by
  conv_rhs => rw [←time_mass hT]
  apply norm_integral_le_of_norm_le_const
  exact ae_of_all _ fun x => by rw [norm_mul,opening_fourier_wave_norm,mul_one]; exact A.bounded _ _

theorem tail_bound {T : ℝ} (hT : 0≤T) (A : Edge) (v x : ℝ) :
    ‖tailWave T A v x‖ ≤ A.bound*T := by
  conv_rhs => rw [←time_mass hT]
  apply norm_integral_le_of_norm_le_const
  exact ae_of_all _ fun y => by rw [norm_mul,opening_fourier_wave_norm,mul_one]; exact A.bounded _ _

theorem port_swap (T : ℝ) (A : Edge) (u v : ℝ) :
    port T A u v = ∫ x,tailWave T A v x * openingFourierWave u x ∂spanTime T := by
  let μ := spanTime T
  have hi : Integrable (fun z : ℝ × ℝ =>
      A.val z.2 z.1 * openingFourierWave u z.2 * openingFourierWave (-v) z.1) (μ.prod μ) := by
    refine Integrable.of_bound ?_ A.bound (ae_of_all _ fun z => ?_)
    · exact (((A.measurable.comp measurable_swap).mul
        ((opening_fourier_wave_continuous u).measurable.comp measurable_snd)).mul
        ((opening_fourier_wave_continuous (-v)).measurable.comp measurable_fst)).aestronglyMeasurable
    · simp only [norm_mul,opening_fourier_wave_norm,mul_one]
      exact A.bounded _ _
  simp only [port,headWave,tailWave,←integral_mul_const]
  rw [integral_integral_swap hi]
  simp only [mul_right_comm (A.val _ _) (openingFourierWave u _)]

end UV.FixedShell

end

/-! One-dimensional angular Parseval in both orientations. The Fourier normalization is 2π per real carrier integral. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff RealInnerProductSpace
namespace UV.FixedShell
open UV.SectorPlane Real

set_option maxHeartbeats 1600000

open UV.MovingChargedDepth SlabKernel
open scoped ComplexConjugate ENNReal

def angular (T : ℝ) (f : ℝ → ℂ) (u : ℝ) :=
  ∫ x,f x * openingFourierWave u x ∂spanTime T

theorem angular_eq {T : ℝ} (ht : 0≤T) (f : ℝ → ℂ) :
    angular T f = intervalAmplitude 0 T f := by
  funext u
  rw [intervalAmplitude,intervalIntegral.integral_of_le ht]
  rfl

theorem angular_conj (T : ℝ) (f : ℝ → ℂ) (u : ℝ) :
    conj (angular T (fun t => conj (f t)) u) = angular T f (-u) := by
  rw [angular,angular,←integral_conj]
  simp only [map_mul,RCLike.conj_conj,opening_fourier_wave_conj]

theorem angular_square {T : ℝ} (ht : 0≤T) (f : ℝ → ℂ) (hf : Measurable f)
    (C : ℝ) (h : ∀ t, ‖f t‖ ≤ C) :
    Integrable (fun u => ‖angular T f u‖^2) ∧
      (∫ u, ‖angular T f u‖^2) = 2*π*(∫ t, ‖f t‖^2 ∂spanTime T) := by
  simpa only [angular_eq ht,spanTime,uIoc_of_le ht] using
    directed_interval_parseval 0 T f hf C h

theorem angular_reverse {T : ℝ} (ht : 0≤T) (f : ℝ → ℂ) (hf : Measurable f)
    (C : ℝ) (h : ∀ t, ‖f t‖ ≤ C) :
    Integrable (fun u => ‖angular T f (-u)‖^2) ∧
      (∫ u, ‖angular T f (-u)‖^2) = 2*π*(∫ t, ‖f t‖^2 ∂spanTime T) := by
  have hi := angular_square ht (fun t => conj (f t)) (Complex.continuous_conj.measurable.comp hf)
    C (fun t => by rw [RCLike.norm_conj]; exact h t)
  simp only [←angular_conj,RCLike.norm_conj]
  simpa only [RCLike.norm_conj] using hi

theorem wave_product {T : ℝ} (ht : 0<T) (f g : ℝ → ℂ)
    (hf : Measurable f) (hg : Measurable g)
    (C D : ℝ) (hc : ∀ t, ‖f t‖ ≤ C) (hd : ∀ t, ‖g t‖ ≤ D) :
    Integrable (fun u => angular T f (-u)*angular T g u) ∧
      (∫ u,angular T f (-u)*angular T g u) =
      ((2*π:ℝ):ℂ)*(∫ x,f x*g x ∂spanTime T) := by
  have h := charged_seam_trace ht f g hf hg C D hc hd
  rw [angular_eq ht.le,angular_eq ht.le]
  exact ⟨h.1,h.2.1⟩

theorem port_sq (T : ℝ) (hT : 0≤T) (A : Edge) (v : ℝ) :
    Integrable (fun u => ‖port T A u v‖^2) ∧
      (∫ u,‖port T A u v‖^2) = 2*π * (∫ x,‖tailWave T A v x‖^2 ∂spanTime T) := by
  simp_rw [port_swap]
  exact angular_square hT (tailWave T A v)
    ((tail_meas T A).comp (measurable_const.prodMk measurable_id)) _ (tail_bound hT A v)

theorem port_reverse (T : ℝ) (hT : 0≤T) (A : Edge) (u : ℝ) :
    Integrable (fun v => ‖port T A u v‖^2) ∧
      (∫ v,‖port T A u v‖^2) = 2*π * (∫ y,‖headWave T A u y‖^2 ∂spanTime T) :=
  angular_reverse hT (headWave T A u)
    ((head_meas T A).comp (measurable_const.prodMk measurable_id)) _ (head_bound hT A u)

end UV.FixedShell

end

/-! Pass the two consecutive one-variable Parseval identities through their full product measures. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff RealInnerProductSpace
namespace UV.FixedShell
open UV.SectorPlane Real

set_option maxHeartbeats 1600000

open UV.MovingChargedDepth SlabKernel
open scoped ComplexConjugate ENNReal

theorem row_fubini {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [SFinite μ] [SFinite ν] (f : X → Y → ℝ) (g : X → ℝ)
    (hf : Measurable (fun z : X × Y => f z.1 z.2))
    (hn : ∀ x y,0≤f x y) (hg : Integrable g μ)
    (he : ∀ x, Integrable (f x) ν ∧ (∫ y,f x y ∂ν) = g x) :
    Integrable (fun z : X × Y => f z.1 z.2) (μ.prod ν) ∧
      (∫ z : X × Y,f z.1 z.2 ∂μ.prod ν) = ∫ x,g x ∂μ := by
  have hi : Integrable (fun z : X × Y => f z.1 z.2) (μ.prod ν) := by
    apply (integrable_prod_iff hf.aestronglyMeasurable).mpr
    refine ⟨ae_of_all _ fun x => (he x).1,?_⟩
    simp only [Real.norm_of_nonneg (hn _ _),fun x => (he x).2]
    exact hg
  refine ⟨hi,?_⟩
  rw [integral_prod _ hi]
  simp only [fun x => (he x).2]

def costTime (T : ℝ) (A : Edge) (x : ℝ) := ∫ y,‖A.val x y‖^2 ∂spanTime T

theorem time_sq {T : ℝ} (hT : 0≤T) (A : Edge) :
    Integrable (costTime T A) (spanTime T) ∧
    (∫ x,costTime T A x ∂spanTime T) ≤ (A.bound*T)^2 := by
  have hf : Integrable (fun z : ℝ × ℝ => ‖A.val z.1 z.2‖^2)
      ((spanTime T).prod (spanTime T)) :=
    Integrable.of_bound (A.measurable.norm.pow_const 2).aestronglyMeasurable
      (A.bound^2) (ae_of_all _ fun z => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) (A.bounded _ _) 2)
  refine ⟨hf.integral_prod_left,?_⟩
  unfold costTime
  rw [←integral_prod _ hf]
  have h := integral_mono hf (integrable_const (A.bound^2))
    (fun z => pow_le_pow_left₀ (norm_nonneg _) (A.bounded z.1 z.2) 2)
  refine h.trans_eq ?_
  rw [integral_prod _ (integrable_const _)]
  simp only [integral_const,time_mass hT,smul_eq_mul]
  ring

theorem head_hs {T : ℝ} (hT : 0≤T) (A : Edge) :
    Integrable (fun z : ℝ × ℝ => ‖tailWave T A z.2 z.1‖^2)
      ((spanTime T).prod volume) ∧
    (∫ z : ℝ × ℝ,‖tailWave T A z.2 z.1‖^2 ∂(spanTime T).prod volume) =
      2*π * (∫ x,costTime T A x ∂spanTime T) := by
  have h := row_fubini (spanTime T) volume (fun x v => ‖tailWave T A v x‖^2)
    (fun x => 2*π*costTime T A x) (((tail_meas T A).comp measurable_swap).norm.pow_const 2)
    (fun _ _ => sq_nonneg _) ((time_sq hT A).1.const_mul _)
    (fun x => angular_reverse hT (A.val x)
      (A.measurable.comp (measurable_const.prodMk measurable_id)) A.bound (A.bounded x))
  rw [integral_const_mul] at h
  exact h

end UV.FixedShell

end

/-! The Fourier edge is Hilbert–Schmidt. Its rows and columns have finite square mass at every frequency, with an integrable total on the continuous plane. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff RealInnerProductSpace
namespace UV.FixedShell
open UV.SectorPlane Real

set_option maxHeartbeats 1600000

open UV.MovingChargedDepth SlabKernel
open scoped ComplexConjugate ENNReal

def portCost (T : ℝ) (A : Edge) := 2*π*(A.bound*T)

theorem portCost_nonneg {T : ℝ} (ht : 0≤T) (A : Edge) : 0 ≤ portCost T A := by
  have h := A.nonneg
  unfold portCost
  positivity

theorem port_hs {T : ℝ} (ht : 0≤T) (A : Edge) :
    Integrable (fun z : ℝ × ℝ => ‖port T A z.1 z.2‖^2) (volume.prod volume) ∧
    (∫ z : ℝ × ℝ, ‖port T A z.1 z.2‖^2 ∂volume.prod volume) ≤ portCost T A ^ 2 := by
  obtain ⟨hi,he⟩ := head_hs ht A
  have hg := hi.integral_prod_right.const_mul (2*π)
  have hb := row_fubini volume volume (fun v u => ‖port T A u v‖^2)
    (fun v => 2*π * (∫ x, ‖tailWave T A v x‖^2 ∂spanTime T))
    (((port_meas T A).comp measurable_swap).norm.pow_const 2)
    (fun _ _ => sq_nonneg _) hg (port_sq T ht A)
  refine ⟨hb.1.swap,?_⟩
  rw [←integral_prod_swap]
  refine hb.2.le.trans ?_
  dsimp only
  rw [integral_const_mul]
  have eq := (integral_prod_symm _ hi).symm.trans he
  refine (mul_le_mul_of_nonneg_left eq.le (show 0≤2*π by positivity)).trans ?_
  have hp : 0 ≤ 2*π := by positivity
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (time_sq ht A).2 hp) hp).trans_eq ?_
  unfold portCost
  ring

def rowSize (T : ℝ) (A : Edge) (u : ℝ) := sqrt (∫ v, ‖port T A u v‖^2)
def colSize (T : ℝ) (A : Edge) (v : ℝ) := sqrt (∫ u, ‖port T A u v‖^2)

theorem row_meas (T : ℝ) (A : Edge) : Measurable (rowSize T A) :=
  ((port_meas T A).norm.pow_const 2).stronglyMeasurable.integral_prod_right'.measurable.sqrt

theorem col_meas (T : ℝ) (A : Edge) : Measurable (colSize T A) :=
  (((port_meas T A).comp measurable_swap).norm.pow_const 2).stronglyMeasurable.integral_prod_right'.measurable.sqrt

def Paid (f : ℝ → ℝ) (B : ℝ) := Measurable f ∧ (∀ x,0≤f x) ∧
  Integrable (fun x => f x^2) ∧ sqrt (∫ x, f x^2) ≤ B

theorem row_paid {T : ℝ} (ht : 0≤T) (A : Edge) : Paid (rowSize T A) (portCost T A) := by
  obtain ⟨hi,he⟩ := port_hs ht A
  refine ⟨row_meas T A,fun _ => sqrt_nonneg _,?_⟩
  have hu (u) : rowSize T A u ^2 = ∫ v, ‖port T A u v‖^2 :=
    Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)
  simp_rw [hu]
  rw [←integral_prod _ hi]
  exact ⟨hi.integral_prod_left,sqrt_le_iff.mpr ⟨portCost_nonneg ht _,he⟩⟩

theorem col_paid {T : ℝ} (ht : 0≤T) (A : Edge) : Paid (colSize T A) (portCost T A) := by
  obtain ⟨hi,he⟩ := port_hs ht A
  refine ⟨col_meas T A,fun _ => sqrt_nonneg _,?_⟩
  have hu (v) : colSize T A v ^2 = ∫ u, ‖port T A u v‖^2 :=
    Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)
  simp_rw [hu]
  rw [←integral_prod_symm _ hi]
  exact ⟨hi.integral_prod_right,sqrt_le_iff.mpr ⟨portCost_nonneg ht _,he⟩⟩

end UV.FixedShell

end

/-! Cauchy–Schwarz for a real carrier seam. The exposed end of a chain remains square-integrable after each subsequent seam. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff RealInnerProductSpace
namespace UV.FixedShell
open UV.SectorPlane Real

set_option maxHeartbeats 1600000

open UV.MovingChargedDepth SlabKernel
open scoped ComplexConjugate ENNReal

theorem paid_square {f : ℝ → ℝ} {B : ℝ} (h : Paid f B) :
    MemLp f 2 volume := by
  refine (memLp_two_iff_integrable_sq_norm h.1.aestronglyMeasurable).mpr ?_
  simpa only [Real.norm_of_nonneg (h.2.1 _)] using h.2.2.1

theorem paid_mul {f g : ℝ → ℝ} {B C : ℝ} (hf : Paid f B) (hg : Paid g C) :
    Integrable (fun x => f x*g x) ∧ (∫ x,f x*g x) ≤ B*C := by
  have h₁ := paid_square hf
  have h₂ := paid_square hg
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (ae_of_all volume hf.2.1) (ae_of_all volume hg.2.1)
    (by simpa using h₁) (by simpa using h₂)
  simp only [rpow_two,←sqrt_eq_rpow] at h
  exact ⟨h₁.integrable_mul h₂,h.trans (mul_le_mul hf.2.2.2 hg.2.2.2
    (sqrt_nonneg _) ((sqrt_nonneg _).trans hf.2.2.2))⟩

theorem paid_row {T : ℝ} (ht : 0≤T) (A : Edge) (u : ℝ) :
    Paid (fun v => ‖port T A u v‖) (rowSize T A u) :=
  ⟨((port_meas T A).comp (measurable_const.prodMk measurable_id)).norm,
    fun _ => norm_nonneg _,(port_reverse T ht A u).1,le_rfl⟩

theorem paid_col {T : ℝ} (ht : 0≤T) (A : Edge) (v : ℝ) :
    Paid (fun u => ‖port T A u v‖) (colSize T A v) :=
  ⟨((port_meas T A).comp (measurable_id.prodMk measurable_const)).norm,
    fun _ => norm_nonneg _,(port_sq T ht A v).1,le_rfl⟩

theorem row_col {T : ℝ} (ht : 0≤T) (A B : Edge) (u v : ℝ) :
    Integrable (fun w => port T A u w * port T B w v) ∧
    (∫ w, ‖port T A u w * port T B w v‖) ≤ rowSize T A u * colSize T B v := by
  obtain ⟨hi,h⟩ := paid_mul (paid_row ht A u) (paid_col ht B v)
  refine ⟨?_,by simpa only [norm_mul] using h⟩
  refine hi.mono' ?_ (ae_of_all _ fun w => (norm_mul _ _).le)
  exact (((port_meas T A).comp (measurable_const.prodMk measurable_id)).mul
    ((port_meas T B).comp (measurable_id.prodMk measurable_const))).aestronglyMeasurable

end UV.FixedShell

end

/-! A path of n + 1 time edges has n independent interior frequencies. The exterior frequencies remain free until the last trace. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff RealInnerProductSpace
namespace UV.FixedShell
open UV.SectorPlane Real

set_option maxHeartbeats 1600000

open UV.MovingChargedDepth SlabKernel
open scoped ComplexConjugate ENNReal

abbrev Wires (n : ℕ) := Fin n → ℝ
abbrev Circuit := ℕ → Edge
def rest (A : Circuit) : Circuit := fun i => A (i+1)

def cutWires (n : ℕ) : Wires (n+1) ≃ᵐ ℝ × Wires n :=
  MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0

theorem wire_law (n : ℕ) : MeasurePreserving (cutWires n) :=
  volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0

theorem empty_mass : (volume : Measure (Wires 0)) univ = 1 :=
  Measure.pi_empty_univ (fun _ : Fin 0 => (volume : Measure ℝ))

def chain (T : ℝ) : (n : ℕ) → Circuit → ℝ → ℝ → Wires n → ℂ
  | 0,A,u,v,_ => port T (A 0) u v
  | n+1,A,u,v,w =>
    port T (A 0) u (cutWires n w).1 * chain T n (rest A) (cutWires n w).1 v (cutWires n w).2

theorem chain_meas (T : ℝ) {X : Type*} [MeasurableSpace X]
    (n : ℕ) (A : Circuit) (u v : X → ℝ) (w : X → Wires n)
    (hu : Measurable u) (hv : Measurable v) (hw : Measurable w) :
    Measurable (fun x => chain T n A (u x) (v x) (w x)) := by
  induction n generalizing u A with
  | zero =>
    have he := (port_meas T (A 0)).comp (hu.prodMk hv)
    simpa only [chain,Function.comp_def] using he
  | succ n ih =>
    have h := (cutWires n).measurable.comp hw
    have hq := (port_meas T (A 0)).comp (hu.prodMk h.fst)
    have he := ih (rest A) _ _ h.fst h.snd
    simpa only [chain,Function.comp_def] using hq.mul he

def interior (T : ℝ) : ℕ → Circuit → ℝ
  | 0,_ => 1
  | n+1,A => portCost T (A 1) * interior T n (rest A)

theorem interior_nonneg {T : ℝ} (ht : 0≤T) (n : ℕ) (A : Circuit) : 0 ≤ interior T n A := by
  induction n generalizing A with
  | zero => exact zero_le_one
  | succ n ih => exact mul_nonneg (portCost_nonneg ht _) (ih _)

def chainMass (T : ℝ) (n : ℕ) (A : Circuit) (u v : ℝ) :=
  ∫ w, ‖chain T n A u v w‖

theorem next_cost (T : ℝ) (n : ℕ) (A : Circuit) (u v : ℝ) :
    chainMass T (n+1) A u v =
      ∫ z : ℝ × Wires n, ‖port T (A 0) u z.1 * chain T n (rest A) z.1 v z.2‖ :=
  (wire_law n).integral_comp' (fun z => ‖port T (A 0) u z.1 * chain T n (rest A) z.1 v z.2‖)

theorem norm_step (T : ℝ) (n : ℕ) (A : Circuit) (u v : ℝ)
    (hi : ∀ x, Integrable (chain T n (rest A) x v))
    (B : ℝ) (hB : Integrable
      (fun x => ‖port T (A 0) u x‖ * chainMass T n (rest A) x v))
    (hb : (∫ x, ‖port T (A 0) u x‖ * chainMass T n (rest A) x v) ≤ B) :
    Integrable (chain T (n+1) A u v) ∧ chainMass T (n+1) A u v ≤ B := by
  let f := fun z : ℝ × Wires n => port T (A 0) u z.1 * chain T n (rest A) z.1 v z.2
  have hm : Measurable f :=
    ((port_meas T (A 0)).comp (measurable_const.prodMk measurable_fst)).mul
      (chain_meas T n (rest A) _ _ _ measurable_fst measurable_const measurable_snd)
  have he (x : ℝ) : (∫ w : Wires n,‖f (x,w)‖) =
      ‖port T (A 0) u x‖ * chainMass T n (rest A) x v := by
    simp only [f,norm_mul,integral_const_mul,chainMass]
  have hf : Integrable f (volume.prod volume) := by
    apply (integrable_prod_iff hm.aestronglyMeasurable).mpr
    refine ⟨ae_of_all _ fun x => (hi x).const_mul (port T (A 0) u x),?_⟩
    simp_rw [he]
    exact hB
  refine ⟨(wire_law n).integrable_comp_of_integrable hf,?_⟩
  rw [next_cost]
  change (∫ z, ‖f z‖ ∂volume.prod volume) ≤ B
  rw [integral_prod _ hf.norm]
  change (∫ x,∫ w : Wires n,‖f (x,w)‖) ≤ B
  simp_rw [he]
  exact hb

end UV.FixedShell

end

/-! The full cyclic Cauchy–Schwarz bound for every length at least two. Each edge retains both its incoming and outgoing angular frequency. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff RealInnerProductSpace
namespace UV.FixedShell
open UV.SectorPlane Real

set_option maxHeartbeats 1600000

open UV.MovingChargedDepth SlabKernel
open scoped ComplexConjugate ENNReal

variable {T : ℝ} (ht : 0≤T)

theorem mass_meas (T : ℝ) (n : ℕ) (A : Circuit) {X : Type*} [MeasurableSpace X]
    (u v : X → ℝ) (hu : Measurable u) (hv : Measurable v) :
    Measurable (fun x => chainMass T n A (u x) (v x)) :=
  (chain_meas T n A _ _ _ (hu.comp measurable_fst) (hv.comp measurable_fst)
    measurable_snd).norm.stronglyMeasurable.integral_prod_right'.measurable

include ht
theorem chain_estimate (n : ℕ) (A : Circuit) (u v : ℝ) :
    Integrable (chain T (n+1) A u v) ∧
    chainMass T (n+1) A u v ≤ rowSize T (A 0) u * (interior T n A * colSize T (A (n+1)) v) := by
  induction n generalizing A u with
  | zero =>
    haveI : IsProbabilityMeasure (volume : Measure (Wires 0)) := ⟨empty_mass⟩
    have h := paid_mul (paid_row ht (A 0) u) (paid_col ht (A 1) v)
    refine norm_step T 0 A u v (fun _ => integrable_const _) _ ?_ ?_
    · simpa only [chainMass,chain,rest,integral_const,measureReal_def,empty_mass,ENNReal.toReal_one,one_smul] using h.1
    · simpa only [chainMass,chain,rest,integral_const,measureReal_def,empty_mass,ENNReal.toReal_one,one_smul,
        interior,one_mul] using h.2
  | succ n ih =>
    let D := interior T n (rest A)*colSize T (A (n+1+1)) v
    have hd : 0≤D := mul_nonneg (interior_nonneg ht _ _) (sqrt_nonneg _)
    have h := paid_mul (paid_row ht (A 0) u) (row_paid ht (A 1))
    have hm := h.1.mul_const D
    have hb (x : ℝ) : ‖port T (A 0) u x‖ * chainMass T (n+1) (rest A) x v ≤
        ‖port T (A 0) u x‖ * rowSize T (A 1) x * D := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (ih (rest A) x).2 (norm_nonneg _)
    have hi : Integrable (fun x => ‖port T (A 0) u x‖ * chainMass T (n+1) (rest A) x v) := by
      refine hm.mono' ?_ (ae_of_all _ fun x => ?_)
      · exact ((((port_meas T (A 0)).comp (measurable_const.prodMk measurable_id)).norm).mul
          (mass_meas T _ _ id (fun _ => v) measurable_id measurable_const)).aestronglyMeasurable
      · rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _)
          (show 0 ≤ chainMass T _ _ _ _ from integral_nonneg fun _ => norm_nonneg _))]
        exact hb x
    refine norm_step T _ A u v (fun x => (ih (rest A) x).1) _ hi
      ((integral_mono hi hm hb).trans ?_)
    rw [integral_mul_const]
    refine (mul_le_mul_of_nonneg_right h.2 hd).trans_eq ?_
    rw [interior]
    unfold D
    ring

def loopCost (T : ℝ) (n : ℕ) (A : Circuit) :=
  portCost T (A 0) * (interior T n A * portCost T (A (n+1)))

def loopPort (T : ℝ) (n : ℕ) (A : Circuit) (z : ℝ × Wires (n+1)) :=
  chain T (n+1) A z.1 z.1 z.2

theorem cycle_estimate (n : ℕ) (A : Circuit) :
    Integrable (loopPort T n A) ∧ (∫ z, ‖loopPort T n A z‖) ≤ loopCost T n A := by
  have h := paid_mul (row_paid ht (A 0)) (col_paid ht (A (n+1)))
  have hd := interior_nonneg ht n A
  have hf := h.1.mul_const (interior T n A)
  have hb (x : ℝ) : chainMass T (n+1) A x x ≤
      rowSize T (A 0) x * colSize T (A (n+1)) x * interior T n A := by
    exact (chain_estimate ht n A x x).2.trans_eq (by ring)
  have hi : Integrable (fun x => chainMass T (n+1) A x x) := by
    refine hf.mono' (mass_meas T _ _ id id measurable_id measurable_id).aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (show 0 ≤ chainMass T _ _ _ _ from integral_nonneg fun _ => norm_nonneg _)]
    exact hb x
  have hm : Measurable (loopPort T n A) :=
    chain_meas T _ A _ _ _ measurable_fst measurable_fst measurable_snd
  have hj : Integrable (loopPort T n A) :=
    (integrable_prod_iff hm.aestronglyMeasurable).mpr
      ⟨ae_of_all _ fun x => (chain_estimate ht n A x x).1,hi⟩
  refine ⟨hj,?_⟩
  change (∫ z,‖loopPort T n A z‖ ∂volume.prod volume) ≤ _
  rw [integral_prod _ hj.norm]
  refine (integral_mono hi hf hb).trans ?_
  rw [integral_mul_const]
  refine (mul_le_mul_of_nonneg_right h.2 hd).trans_eq ?_
  unfold loopCost
  ring

end UV.FixedShell

end

/-! Match composition in real carrier frequency with sewing the actual slab kernels over the physical time interval. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff RealInnerProductSpace
namespace UV.FixedShell
open UV.SectorPlane Real

set_option maxHeartbeats 1600000

open UV.MovingChargedDepth SlabKernel
open scoped ComplexConjugate ENNReal

variable (T : ℝ) (A B : Edge)

def combine := SlabKernel.sew (spanTime T) A B

theorem time_swap {f : ℝ → ℝ → ℂ}
    (hm : Measurable (fun z : ℝ × ℝ => f z.1 z.2))
    (C : ℝ) (hb : ∀ x y,‖f x y‖ ≤ C) :
    (∫ x,∫ y,f x y ∂spanTime T ∂spanTime T) =
    ∫ y,∫ x,f x y ∂spanTime T ∂spanTime T :=
  integral_integral_swap (Integrable.of_bound hm.aestronglyMeasurable C
    (ae_of_all _ fun z => hb z.1 z.2))

theorem head_combine (u y : ℝ) :
    headWave T (combine T A B) u y =
      ∫ z,headWave T A u z * B.val z y ∂spanTime T := by
  have h := time_swap T
    (f := fun x z => A.val x z * B.val z y * openingFourierWave u x)
    ((A.measurable.mul
      (B.measurable.comp (measurable_snd.prodMk measurable_const))).mul
      ((opening_fourier_wave_continuous u).measurable.comp measurable_fst))
    (A.bound*B.bound) (fun x z => by
      rw [norm_mul,opening_fourier_wave_norm,mul_one,norm_mul]
      exact mul_le_mul (A.bounded _ _) (B.bounded _ _) (norm_nonneg _) A.nonneg)
  simp only [headWave,combine,sew,←integral_mul_const]
  rw [h]
  simp only [mul_right_comm (A.val _ _) (B.val _ _)]

theorem sew_port (ht : 0≤T) (u v : ℝ) :
    port T (combine T A B) u v =
      ∫ z,headWave T A u z * tailWave T B v z ∂spanTime T := by
  have h := time_swap T
    (f := fun y z => headWave T A u z * B.val z y * openingFourierWave (-v) y)
    ((((head_meas T A).comp (measurable_const.prodMk measurable_snd)).mul
      (B.measurable.comp measurable_swap)).mul
      ((opening_fourier_wave_continuous (-v)).measurable.comp measurable_fst))
    (A.bound*T*B.bound) (fun y z => by
      rw [norm_mul,opening_fourier_wave_norm,mul_one,norm_mul]
      exact mul_le_mul (head_bound ht A _ _) (B.bounded _ _) (norm_nonneg _) (mul_nonneg A.nonneg ht))
  simp only [port,head_combine,tailWave,←integral_mul_const,←integral_const_mul]
  rw [h]
  simp only [mul_assoc]

theorem port_seam (ht : 0<T) (u v : ℝ) :
    (∫ w, port T A u w * port T B w v) = ((2*π:ℝ):ℂ)*port T (combine T A B) u v := by
  rw [sew_port T A B ht.le]
  have he (w) : port T B w v=angular T (tailWave T B v) w := port_swap ..
  simp_rw [he]
  exact (wave_product ht (headWave T A u) (tailWave T B v)
    ((head_meas T A).comp (measurable_const.prodMk measurable_id))
    ((tail_meas T B).comp (measurable_const.prodMk measurable_id))
    _ _ (head_bound ht.le A u) (tail_bound ht.le B v)).2

end UV.FixedShell

end

/-! Trace identity with Lebesgue angular frequency. Two Hilbert–Schmidt time kernels suffice, even when the position kernels have jumps along the time diagonal. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff RealInnerProductSpace
namespace UV.FixedShell
open UV.SectorPlane Real

set_option maxHeartbeats 1600000

open UV.MovingChargedDepth SlabKernel
open scoped ComplexConjugate ENNReal

variable {T : ℝ} (A B : Edge)

theorem head_tail (T u x : ℝ) :
    headWave T A u x = conj (tailWave T (transposeConj A) u x) := by
  rw [headWave,tailWave,←integral_conj]
  simp only [transposeConj,map_mul,RCLike.conj_conj,opening_fourier_wave_conj,neg_neg]

theorem tail_L2 (ht : 0≤T) :
    MemLp (fun z : ℝ × ℝ => tailWave T A z.2 z.1) 2 ((spanTime T).prod volume) :=
  (memLp_two_iff_integrable_sq_norm
    ((tail_meas T A).comp measurable_swap).aestronglyMeasurable).mpr (head_hs ht A).1

theorem head_L2 (ht : 0≤T) :
    MemLp (fun z : ℝ × ℝ => headWave T A z.2 z.1) 2 ((spanTime T).prod volume) := by
  refine (memLp_two_iff_integrable_sq_norm
    ((head_meas T A).comp measurable_swap).aestronglyMeasurable).mpr ?_
  change Integrable (fun z : ℝ × ℝ => ‖headWave T A z.2 z.1‖^2) _
  simp only [head_tail,RCLike.norm_conj]
  exact (head_hs ht (transposeConj A)).1

theorem time_product (ht : 0<T) (x : ℝ) :
    (∫ u,headWave T A u x * tailWave T B u x) =
    ((2*π:ℝ):ℂ) * (combine T B A).val x x := by
  simp_rw [mul_comm (headWave T A _ x)]
  exact (wave_product ht (B.val x) (fun y => A.val y x)
    (B.measurable.comp (measurable_const.prodMk measurable_id))
    (A.measurable.comp (measurable_id.prodMk measurable_const))
    _ _ (B.bounded x) (fun y => A.bounded y x)).2

def diag (T : ℝ) (C : Edge) := ∫ x,C.val x x ∂spanTime T

theorem cyclic_two (T : ℝ) :
    diag T (combine T B A) = diag T (combine T A B) := by
  unfold diag combine
  simp only [sew]
  rw [time_swap T (f := fun x y => B.val x y * A.val y x)
    (B.measurable.mul (A.measurable.comp measurable_swap)) (B.bound*A.bound)
    (fun x y => (norm_mul_le _ _).trans
      (mul_le_mul (B.bounded x y) (A.bounded y x) (norm_nonneg _) B.nonneg))]
  simp only [mul_comm (B.val _ _)]

theorem port_trace (ht : 0<T) :
    (∫ u,port T (combine T A B) u u) = ((2*π:ℝ):ℂ) * diag T (combine T A B) := by
  have h := (head_L2 A ht.le).integrable_mul (tail_L2 B ht.le)
  simp_rw [sew_port T A B ht.le]
  rw [integral_integral_swap (f := fun u x => headWave T A u x * tailWave T B u x) h.swap]
  simp_rw [time_product A B ht]
  rw [integral_const_mul,←cyclic_two A B]
  rfl

end UV.FixedShell

end

/-! The absolutely integrable multi-frequency expression gives the physical closed operator trace after inserting one factor (2π)⁻¹ per independent angular frequency. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff RealInnerProductSpace
namespace UV.FixedShell
open UV.SectorPlane Real

set_option maxHeartbeats 1600000

open UV.MovingChargedDepth SlabKernel
open scoped ComplexConjugate ENNReal

def sewAll (T : ℝ) : ℕ → Circuit → Edge
  | 0,A => A 0
  | n+1,A => combine T (A 0) (sewAll T n (rest A))

variable {T : ℝ}

theorem fold_carrier (ht : 0≤T) (n : ℕ) (A : Circuit) (u v : ℝ) :
    (∫ w,chain T (n+1) A u v w) =
    ∫ x,port T (A 0) u x * (∫ w,chain T n (rest A) x v w) := by
  let f : ℝ × Wires n → ℂ := fun z =>
    port T (A 0) u z.1 * chain T n (rest A) z.1 v z.2
  have h : Integrable f (volume.prod volume) :=
    ((wire_law n).integrable_comp_emb (cutWires n).measurableEmbedding).mp
      (chain_estimate ht n A u v).1
  change (∫ z,f (cutWires n z))=_
  rw [(wire_law n).integral_comp' _]
  change (∫ z,f z ∂volume.prod volume) = _
  rw [integral_prod _ h]
  simp only [f,integral_const_mul]

theorem carrier_path (ht : 0<T) (n : ℕ) (A : Circuit) (u v : ℝ) :
    (∫ w,chain T n A u v w) =
      ((2*π:ℝ):ℂ)^n * port T (sewAll T n A) u v := by
  induction n generalizing A u with
  | zero =>
    simp only [chain,integral_const,measureReal_def,empty_mass,ENNReal.toReal_one,
      one_smul,pow_zero,one_mul,sewAll]
  | succ n ih =>
    rw [fold_carrier ht.le]
    simp_rw [ih,mul_left_comm (port T (A 0) _ _) (((2*π:ℝ):ℂ)^n)]
    rw [integral_const_mul,port_seam T _ _ ht,pow_succ,sewAll,mul_assoc]

theorem carrier_closed (ht : 0<T) (n : ℕ) (A : Circuit) :
    (∫ z,loopPort T n A z) =
      ((2*π:ℝ):ℂ)^(n+2) * diag T (sewAll T (n+1) A) := by
  change (∫ z,loopPort T n A z ∂volume.prod volume) = _
  rw [integral_prod _ (cycle_estimate ht.le n A).1]
  change (∫ u,∫ w,chain T (n+1) A u u w) = _
  simp_rw [carrier_path ht,sewAll]
  rw [integral_const_mul,port_trace _ _ ht,pow_succ _ (n+1),mul_assoc]

theorem trace_sewn (T : ℝ) (n : ℕ) (A : Circuit) {ι : Type*} [Countable ι]
    (b : HilbertBasis ι ℂ (Lp ℂ 2 (spanTime T))) :
    HasSum (fun i => inner ℂ (b i) (SlabKernel.operator (spanTime T)
        (sewAll T (n+1) A) (b i))) (diag T (sewAll T (n+1) A)) := by
  rw [sewAll,←cyclic_two]
  have h := SlabKernel.trace_pair (spanTime T) b (A 0) (sewAll T n (rest A))
  simp only [combine,sew_operator]
  exact h

end UV.FixedShell

end

