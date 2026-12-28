import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import UV.NeutralTipCellCoulombForm
import UV.NeutralTipHeatIncrement
import UV.NeutralTipContinuousPath
import UV.ContinueSeamClockLimit
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import UV.MovingIntervalFourier
import UV.ContinueOrderedTorusPhoton
import UV.ContinueOrderedTorusGaussian
import UV.OpticalVolumeFull
import UV.ContinueRepairResultKinetic
import UV.GaussianSymbol
import UV.ContinueOrderedTorusShell
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import UV.ContinueOrderedTorusMarks
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Summable

/-! Independent photon variables. All the rearrangements here are Tonelli statements, including the intermediate steps before any integrated estimate has been proved. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open Real

set_option maxHeartbeats 1600000

namespace Product

open MeasureTheory.Measure

variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] {n : ℕ}

abbrev tuples (μ : Measure X) (n : ℕ) := Measure.pi (fun _ : Fin n=>μ)

theorem factors_m (f : Fin n→X→ℝ≥0∞) (h : ∀ i,Measurable (f i)) :
    Measurable (fun z : Fin n→X=>∏ i,f i (z i)) :=
  Finset.measurable_prod _ fun i _=>(h i).comp (measurable_pi_apply i)

theorem independent (μ : Measure X) [SigmaFinite μ] (f : Fin n→X→ℝ≥0∞)
    (h : ∀ i,Measurable (f i)) :
    (∫⁻ z,∏ i,f i (z i) ∂tuples μ n) = ∏ i,∫⁻ x,f i x ∂μ := by
  induction n with
  | zero => simp [tuples,Measure.pi_empty_univ]
  | succ n ih =>
    let g (i : Fin n) := f i.succ
    have m:=factors_m g (fun i=>h i.succ)
    have a := (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1)=>μ) 0).symm
    calc
      _ = ∫⁻ u,f 0 u.1*(∏ i,g i (u.2 i)) ∂μ.prod (tuples μ n) := by
        unfold tuples
        rw [←a.map_eq,lintegral_map (factors_m f h) a.measurable]
        apply lintegral_congr
        intro z
        simp_rw [MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv,
          Fin.prod_univ_succ,Fin.insertNth_zero,Equiv.coe_fn_mk,Fin.cons_succ,
          Fin.cons_zero]
        rfl
      _ = _ := by
        rw [lintegral_prod_mul (h 0).aemeasurable m.aemeasurable,ih g (fun i=>h _),Fin.prod_univ_succ]

theorem square_control {a b c : ℝ≥0∞} (h : a^2 ≤ b*c) : a ≤ b+c := by
  rcases le_total b c with p|p
  · have j : a ≤ c := by
      apply (ENNReal.pow_le_pow_left_iff (by decide : 2≠0)).mp
      rw [sq c]
      exact h.trans (mul_le_mul' p le_rfl)
    exact j.trans (le_add_of_nonneg_left (by simp))
  · have j : a ≤ b := by
      apply (ENNReal.pow_le_pow_left_iff (by decide : 2≠0)).mp
      rw [sq b]
      exact h.trans (mul_le_mul' le_rfl p)
    exact j.trans (le_add_of_nonneg_right (by simp))

end Product

end UV.OpticalMoment

end

/-! Two-sided bounds before integrating a shared parameter. The elementary polarization estimate works without any preliminary finiteness assumptions. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open Real

set_option maxHeartbeats 1600000

namespace Product

variable {X : Type} {n : ℕ}

theorem pair_payment {u v a b c d : ℝ≥0∞} (h : u^2≤a*b) (k : v^2≤c*d) :
    u*v≤a*d+b*c := by
  apply square_control
  rw [mul_pow]
  exact (mul_le_mul' h k).trans_eq (by ac_rfl)

theorem integrated_pair [MeasurableSpace X] (μ : Measure X) [SFinite μ] {u a b : X→ℝ≥0∞}
    (m : Measurable u) (p : Measurable a) (q : Measurable b) (h : ∀ x,u x^2≤a x*b x) :
    (∫⁻ x,u x ∂μ)^2 ≤ 2*((∫⁻ x,a x ∂μ)*(∫⁻ x,b x ∂μ)) := by
  rw [sq,←lintegral_prod_mul m.aemeasurable m.aemeasurable]
  calc
    _ ≤ ∫⁻ z,a z.1*b z.2+b z.1*a z.2 ∂μ.prod μ :=
      lintegral_mono fun z=>pair_payment (h z.1) (h z.2)
    _ = _ := by
      have e : Measurable (fun z : X×X=>a z.1*b z.2) := (p.comp measurable_fst).mul (q.comp measurable_snd)
      rw [lintegral_add_left e,
        lintegral_prod_mul p.aemeasurable q.aemeasurable,
        lintegral_prod_mul q.aemeasurable p.aemeasurable,two_mul,mul_comm (∫⁻ x,b x ∂μ)]

abbrev Modes (X : Type) (n : ℕ) := Fin n → X

def factors (l : List (Fin n)) (d : Fin n→X→ℝ≥0∞) (z : Modes X n) :=
  (l.map (fun i=>d i (z i))).prod

def exactList (l : List (Fin n)) : Prop := l.Perm (List.ofFn id)

theorem factors_full {l : List (Fin n)} (h : exactList l) (d : Fin n→X→ℝ≥0∞)
    (z : Modes X n) : factors l d z=∏ i,d i (z i) := by
  rw [factors,(List.Perm.map _ h).prod_eq,List.map_ofFn,List.prod_ofFn]
  rfl

theorem factors_append (l k : List (Fin n)) (d : Fin n→X→ℝ≥0∞) (z : Modes X n) :
    factors (l++k) d z=factors l d z*factors k d z := by simp [factors]

theorem factors_agree (l : List (Fin n)) {d e : Fin n→X→ℝ≥0∞}
    (h : ∀ i∈l,d i=e i) (z : Modes X n) : factors l d z=factors l e z := by
  unfold factors
  congr 1
  exact List.map_congr_left fun i hi=>by rw [h i hi]

end Product

end UV.OpticalMoment

end

/-! Mixtures of products of one endpoint per line on one side of the Fourier estimate. A common variable may carry arbitrarily many marks. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open Real

set_option maxHeartbeats 1600000

namespace Product

variable {X : Type} [MeasurableSpace X] {μ : Measure X} {n : ℕ}

structure Mix (X : Type) [MeasurableSpace X] (n : ℕ) where
  sample : Type
  [ms : MeasurableSpace sample]
  ρ : Measure sample
  [sf : SFinite ρ]
  w : sample → ℝ≥0∞
  u : sample → Modes X n → ℝ≥0∞
  wm : Measurable w
  um : Measurable (Function.uncurry u)

attribute [instance] Mix.ms Mix.sf

namespace Mix

def eval (A : Mix X n) (z : Modes X n) := ∫⁻ x,A.u x z ∂A.ρ

theorem eval_m (A : Mix X n) : Measurable A.eval := A.um.lintegral_prod_left'

def certified (A : Mix X n) (μ : Measure X) (R : ℝ≥0∞) (l : List (Fin n)) (K : ℝ≥0∞) :=
  (∫⁻ x,A.w x ∂A.ρ) ≤ K ∧
  (∀ᵐ x ∂A.ρ,∃ d : Fin n→X→ℝ≥0∞,
    (∀ i∈l,Measurable (d i) ∧ (∫⁻ u,d i u ∂μ)≤R) ∧
    ∀ z,A.u x z=A.w x*factors l d z)

theorem combine {l k : List (Fin n)} (hj : (l++k).Nodup)
    {R : ℝ≥0∞} {d e : Fin n→X→ℝ≥0∞}
    (hd : ∀ i∈l,Measurable (d i) ∧ (∫⁻ u,d i u ∂μ)≤R)
    (he : ∀ i∈k,Measurable (e i) ∧ (∫⁻ u,e i u ∂μ)≤R) :
    ∃ f : Fin n→X→ℝ≥0∞, (∀ i∈l++k,Measurable (f i) ∧ (∫⁻ u,f i u ∂μ)≤R) ∧
      ∀ z,factors (l++k) f z=factors l d z*factors k e z := by
  let f (i : Fin n) := if i∈l then d i else e i
  have a (i) (hi : i∈l) : f i=d i := if_pos hi
  have b (i) (hi : i∈k) : f i=e i :=
    if_neg fun g=>(List.nodup_append.mp hj).2.2 i g i hi rfl
  refine ⟨f,?_,fun z=>?_⟩
  · intro i h
    rcases List.mem_append.mp h with p|p
    · rw [a _ p]
      exact hd _ p
    · rw [b _ p]
      exact he _ p
  · rw [factors_append,factors_agree _ a,factors_agree _ b]

def pair (A B : Mix X n) : Mix X n where
  sample := A.sample × B.sample
  ρ := A.ρ.prod B.ρ
  w x := A.w x.1*B.w x.2
  u x z := A.u x.1 z*B.u x.2 z
  wm := (A.wm.comp measurable_fst).mul (B.wm.comp measurable_snd)
  um := (A.um.comp (measurable_fst.fst.prodMk measurable_snd)).mul
    (B.um.comp (measurable_fst.snd.prodMk measurable_snd))

theorem eval_pair (A B : Mix X n) (z : Modes X n) :
    (A.pair B).eval z=A.eval z*B.eval z :=
  lintegral_prod_mul (A.um.comp (measurable_prodMk_right (y:=z))).aemeasurable
    (B.um.comp (measurable_prodMk_right (y:=z))).aemeasurable

variable {A B : Mix X n} {l k : List (Fin n)} {R K H : ℝ≥0∞}

theorem certified.pair (a : A.certified μ R l K) (b : B.certified μ R k H) (h : (l++k).Nodup) :
    (A.pair B).certified μ R (l++k) (K*H) := by
  refine ⟨(lintegral_prod_mul A.wm.aemeasurable B.wm.aemeasurable).trans_le
    (mul_le_mul' a.1 b.1),?_⟩
  change ∀ᵐ x ∂A.ρ.prod B.ρ, _
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae a.2,Measure.quasiMeasurePreserving_snd.ae b.2]
    with x hx hy
  obtain ⟨d,hd,ad⟩ := hx
  obtain ⟨e,he,be⟩ := hy
  obtain ⟨f,hf,u⟩ := combine h hd he
  refine ⟨f,hf,fun z=>?_⟩
  change A.u x.1 z*B.u x.2 z=A.w x.1*B.w x.2*_
  rw [ad,be,u,mul_mul_mul_comm]

theorem certified.finish [SigmaFinite μ] (a : A.certified μ R l K) (h : exactList l) :
    (∫⁻ z,A.eval z ∂tuples μ n)≤K*R^n := by
  change (∫⁻ z,∫⁻ x,Function.uncurry A.u (x,z) ∂A.ρ ∂tuples μ n)≤K*R^n
  rw [←lintegral_prod_symm _ A.um.aemeasurable,lintegral_prod _ A.um.aemeasurable]
  dsimp only [Function.uncurry]
  refine le_trans ?_ (mul_le_mul' a.1 (le_refl (R^n)))
  rw [←lintegral_mul_const _ A.wm]
  apply lintegral_mono_ae
  filter_upwards [a.2] with x hx
  obtain ⟨d,u,p⟩ := hx
  have c (i : Fin n) : i∈l := (List.Perm.mem_iff h).mpr (List.mem_ofFn.mpr ⟨i,rfl⟩)
  simp_rw [p,factors_full h]
  rw [lintegral_const_mul _ (factors_m d (fun i=>(u i (c i)).1)),
    independent μ d (fun i=>(u i (c i)).1)]
  apply mul_le_mul' le_rfl
  simpa using Finset.prod_le_prod' (s:=Finset.univ) (fun i _=>(u i (c i)).2)

end Mix

end Product

end UV.OpticalMoment

end

/-! At most one endpoint of each photon per side. Both sides of the estimate may involve the same independent variables, including a split time. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open Real

set_option maxHeartbeats 1600000

namespace Product

variable {X : Type} [MeasurableSpace X] {μ : Measure X} {n : ℕ}
  {R H K : ℝ≥0∞} {l r j k : List (Fin n)} {F G : Modes X n→ℝ≥0∞}

def Bound (μ : Measure X) (R : ℝ≥0∞) (l r : List (Fin n)) (K : ℝ≥0∞)
    (F : Modes X n→ℝ≥0∞) :=
  Measurable F ∧ (l.Nodup → r.Nodup → ∃ A B : Mix X n,
    A.certified μ R l K ∧ B.certified μ R r K ∧ ∀ z,F z^2≤A.eval z*B.eval z)

theorem Bound.mul (f : Bound μ R l r K F) (g : Bound μ R j k H G) :
    Bound μ R (l++j) (r++k) (K*H) (fun z=>F z*G z) := by
  refine ⟨f.1.mul g.1,fun hl hr=>?_⟩
  obtain ⟨A,B,a,b,h⟩ := f.2 (List.nodup_append.mp hl).1 (List.nodup_append.mp hr).1
  obtain ⟨C,D,c,d,u⟩ := g.2 (List.nodup_append.mp hl).2.1 (List.nodup_append.mp hr).2.1
  refine ⟨A.pair C,B.pair D,a.pair c hl,b.pair d hr,fun z=>?_⟩
  rw [mul_pow,Mix.eval_pair,Mix.eval_pair]
  exact (mul_le_mul' (h z) (u z)).trans_eq (by ac_rfl)

theorem Bound.mono (f : Bound μ R l r K F) (g : Measurable G) (u : ∀ z,G z≤F z) (h : K≤H) :
    Bound μ R l r H G := by
  refine ⟨g,fun hl hr=>?_⟩
  obtain ⟨A,B,a,b,c⟩ := f.2 hl hr
  exact ⟨A,B,⟨a.1.trans h,a.2⟩,⟨b.1.trans h,b.2⟩,
    fun z=>(ENNReal.pow_le_pow_left (u z)).trans (c z)⟩

theorem exactList.nd (h : exactList l) : l.Nodup :=
  (List.Perm.nodup_iff h).mpr (List.nodup_ofFn.mpr Function.injective_id)

theorem Bound.finish [SigmaFinite μ] (f : Bound μ R l r K F)
    (p : exactList l) (q : exactList r) :
    (∫⁻ z,F z ∂tuples μ n) ≤ 2*(K*R^n) := by
  obtain ⟨A,B,a,b,u⟩ := f.2 p.nd q.nd
  rw [two_mul]
  refine le_trans (b:=∫⁻ z,A.eval z+B.eval z ∂tuples μ n)
    (lintegral_mono (fun z=>square_control (u z))) ?_
  rw [lintegral_add_left A.eval_m]
  exact add_le_add (a.finish p) (b.finish q)

def bareMix (X : Type) [MeasurableSpace X] (n : ℕ) (K : ℝ≥0∞) : Mix X n where
  sample := Unit
  ρ := Measure.dirac ()
  w _ := K
  u _ _ := K
  wm := measurable_const
  um := measurable_const

theorem bare_certified (μ : Measure X) (R K : ℝ≥0∞) (n : ℕ) :
    (bareMix X n K).certified μ R [] K := by
  constructor
  · simp [bareMix]
  · exact ae_of_all _ fun _=>⟨fun _ _=>0,by simp,fun z=>by simp [bareMix,factors]⟩

theorem simple_bound (μ : Measure X) (R K : ℝ≥0∞) (n : ℕ) :
    Bound μ R ([]:List (Fin n)) [] K (fun _=>K) := by
  have c:=bare_certified μ R K n
  refine ⟨measurable_const,fun _ _=>⟨_,_,c,c,fun z=>?_⟩⟩
  simp [Mix.eval,bareMix,sq]

end Product

end UV.OpticalMoment

end

/-! An unsplit visit shares its time between both sides of the photon bound. A cut visit is allowed two independent times only after Fourier integration. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open Real

set_option maxHeartbeats 1600000

namespace Product

variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] {n : ℕ}
  {μ : Measure X} {ν : Measure Y} [SFinite ν] {R K : ℝ≥0∞}

def root (u : ℝ≥0∞) := u^((↑(2:ℕ):ℝ)⁻¹)
theorem root_sq (u : ℝ≥0∞) : root u^2=u :=
  ENNReal.rpow_inv_natCast_pow (by decide : 2≠0) u

theorem root_le {x y : ℝ≥0∞} (h : x^2≤y) : x≤root y := by
  apply (ENNReal.pow_le_pow_left_iff (by decide : 2≠0)).mp
  rw [root_sq]
  exact h

theorem root_m : Measurable root := measurable_id.pow_const _

structure Side (X Y : Type) [MeasurableSpace X] [MeasurableSpace Y] (n : ℕ) where
  labels : List (Fin n)
  d : Y→Fin n→X→ℝ≥0∞
  meas : ∀ i,Measurable (fun p : Y × X=>d p.1 i p.2)

namespace Side
variable (A : Side X Y n)

def small (μ : Measure X) (ν : Measure Y) (R : ℝ≥0∞) :=
  ∀ᵐ y ∂ν, ∀ i∈A.labels,(∫⁻ z,A.d y i z ∂μ)≤R

def pay (y : Y) := factors A.labels (A.d y)

theorem joint : Measurable (Function.uncurry A.pay) := by
  suffices h : ∀ l : List (Fin n), Measurable (fun v : Y×Modes X n=>factors l (A.d v.1) v.2)
    from h A.labels
  intro l
  induction l with
  | nil =>
    simp only [factors,List.map_nil,List.prod_nil]
    exact measurable_const
  | cons i l ih =>
    exact ((A.meas i).comp (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))).mul ih

def mix (ν : Measure Y) [SFinite ν] (w : Y→ℝ≥0∞) (m : Measurable w) : Mix X n where
  sample := Y
  ρ := ν
  w := w
  u y z := w y*A.pay y z
  wm := m
  um := (m.comp measurable_fst).mul A.joint

theorem valid {w : Y→ℝ≥0∞} (m : Measurable w) (h : (∫⁻ y,w y ∂ν)≤K)
    (a : A.small μ ν R) : (A.mix ν w m).certified μ R A.labels K := by
  refine ⟨h,?_⟩
  change ∀ᵐ y ∂ν,_
  filter_upwards [a] with y b
  exact ⟨A.d y,fun i hi=>⟨(A.meas i).comp (measurable_prodMk_left (x:=y)),b i hi⟩,fun _=>rfl⟩

def total (ν : Measure Y) (w : Y→ℝ≥0∞) (z : Modes X n) := ∫⁻ y,w y*A.pay y z ∂ν

theorem total_m {w : Y→ℝ≥0∞} (m : Measurable w) : Measurable (A.total ν w) :=
  (A.mix ν w m).eval_m

end Side

variable (A B : Side X Y n)
def separated (ν : Measure Y) (w : Y→ℝ≥0∞) (z : Modes X n) :=
  root (A.total ν w z*B.total ν w z)

theorem separated_bound {w : Y→ℝ≥0∞} (m : Measurable w) (h : (∫⁻ y,w y ∂ν)≤K)
    (a : A.small μ ν R) (b : B.small μ ν R) :
    Bound μ R A.labels B.labels K (separated A B ν w) :=
  ⟨root_m.comp ((A.total_m m).mul (B.total_m m)),fun _ _=>
    ⟨_,_,A.valid m h a,B.valid m h b,fun _=>le_of_eq (root_sq _)⟩⟩

def together (w : Y→ℝ≥0∞) (y : Y) (z : Modes X n) := w y*root (A.pay y z*B.pay y z)

theorem shared_visit {w : Y→ℝ≥0∞} (m : Measurable w) (z : Modes X n) :
    (∫⁻ y,together A B w y z ∂ν) ≤ 2*separated A B ν w z := by
  have p : Measurable (fun y=>A.pay y z) := A.joint.comp (measurable_prodMk_right (y:=z))
  have q : Measurable (fun y=>B.pay y z) := B.joint.comp (measurable_prodMk_right (y:=z))
  have u : Measurable (fun y=>together A B w y z) := m.mul (root_m.comp (p.mul q))
  have a:=integrated_pair ν u (m.mul p) (m.mul q) (fun y=>by
    dsimp only [together]
    rw [mul_pow,root_sq,sq]
    exact le_of_eq (by ac_rfl))
  apply (ENNReal.pow_le_pow_left_iff (by decide : 2≠0)).mp
  rw [mul_pow,separated,root_sq]
  exact a.trans (mul_le_mul' (by norm_num : (2:ℝ≥0∞)≤2^2) le_rfl)

end Product

end UV.OpticalMoment

end

/-! Any finite number of unsplit visits on one path. Each time or chord parameter is integrated once, even for a vertex with many photons. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open Real

set_option maxHeartbeats 1600000

namespace Product

variable {X Y Z : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
  {μ : Measure X} {ν : Measure Y} {ρ : Measure Z} [SFinite ν] [SFinite ρ] {n : ℕ}
  {R K H : ℝ≥0∞} {l r j k : List (Fin n)}

def Word (μ : Measure X) (R : ℝ≥0∞) (l r : List (Fin n)) (K : ℝ≥0∞) (ν : Measure Y)
    (F : Y→Modes X n→ℝ≥0∞) :=
  Measurable (Function.uncurry F) ∧ Bound μ R l r K (fun z=>∫⁻ y,F y z ∂ν)

variable {F : Y→Modes X n→ℝ≥0∞} {G : Z→Modes X n→ℝ≥0∞}

theorem Word.join (f : Word μ R l r K ν F) (g : Word μ R j k H ρ G) :
    Word μ R (l++j) (r++k) (K*H) (ν.prod ρ)
      (fun a z=>F a.1 z*G a.2 z) := by
  have m : Measurable (fun a : (Y×Z)×Modes X n=>F a.1.1 a.2*G a.1.2 a.2) :=
    (f.1.comp (measurable_fst.fst.prodMk measurable_snd)).mul
      (g.1.comp (measurable_fst.snd.prodMk measurable_snd))
  refine ⟨m,(f.2.mul g.2).mono m.lintegral_prod_left' (fun z=>?_) le_rfl⟩
  exact le_of_eq (lintegral_prod_mul (f.1.comp (measurable_prodMk_right (y:=z))).aemeasurable
    (g.1.comp (measurable_prodMk_right (y:=z))).aemeasurable)

theorem paid_visit (A B : Side X Y n) {w : Y→ℝ≥0∞} (m : Measurable w)
    (cap : (∫⁻ y,w y ∂ν)≤K) (a : A.small μ ν R) (b : B.small μ ν R) :
    Word μ R A.labels B.labels (2*K) ν (together A B w) := by
  have u : Measurable (Function.uncurry (together A B w)) :=
    (m.comp measurable_fst).mul (root_m.comp (A.joint.mul B.joint))
  have h := (simple_bound μ R 2 n).mul (separated_bound A B m cap a b)
  exact ⟨u,h.mono u.lintegral_prod_left' (shared_visit A B m) le_rfl⟩

theorem empty_word (μ : Measure X) (R : ℝ≥0∞) (n : ℕ) :
    Word μ R ([]:List (Fin n)) [] 1 (Measure.dirac ()) (fun _ _=>1) := by
  refine ⟨measurable_const,(simple_bound μ R 1 n).mono measurable_const ?_ le_rfl⟩
  simp

theorem Word.fixed (f : Word μ R l r K ν F) (C : ℝ≥0∞) :
    Word μ R l r (C*K) ν (fun y z=>C*F y z) := by
  have m : Measurable (fun a : Y × Modes X n => C*F a.1 a.2) := measurable_const.mul f.1
  refine ⟨m,((simple_bound μ R C n).mul f.2).mono m.lintegral_prod_left' (fun z=>?_) le_rfl⟩
  exact le_of_eq (lintegral_const_mul C (f.1.comp (measurable_prodMk_right (y:=z))))

end Product

end UV.OpticalMoment

end

/-! The heat step pays for the full form energy of its output, including the inverse spectrum at zero. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open private UV.SeamResummed.heat_diff UV.SeamResummed.slope_cont from UV.NeutralTipSlabVariation

abbrev Operator := RadialL2 →L[ℂ] RadialL2
def slope (t : ℝ) := dslope (inverseHeat t) 0
def generatorStep (t : ℝ) : Operator := cfc (slope t) complexNeutralGreen

theorem slope_continuous (t : ℝ) : Continuous (slope t) :=
  UV.SeamResummed.slope_cont (UV.SeamResummed.heat_diff t) 0

theorem step_identity (t x : ℝ) : x*slope t x=inverseHeat t x := by
  simpa only [sub_zero,inverseHeat,zero_div,expNegInvGlue.zero,smul_eq_mul,slope] using
    sub_smul_dslope (inverseHeat t) 0 x

def budget (t x : ℝ) :=
  inverseHeat t x*inverseHeat t x+2*t*(slope t x*inverseHeat t x)

theorem budget_one {t x : ℝ} (ht : 0<t) (hx : 0≤x) : ‖budget t x‖≤1 := by
  rcases hx.eq_or_lt with rfl|p
  · simp [budget,inverseHeat,expNegInvGlue.zero]
  let a := t/x
  have ha : 0<a := div_pos ht p
  have e : budget t x=(2*a+1)*exp (-(2*a)) := by
    have h : slope t x=inverseHeat t x/x := (eq_div_iff p.ne').mpr
      ((mul_comm ..).trans (step_identity _ _))
    rw [budget,h,inverseHeat_positive_energy p ht,neg_div,show -(2*a)= -a + -a by ring,exp_add]
    dsimp only [a]
    ring
  rw [e,Real.norm_of_nonneg (by positivity),exp_neg,←div_eq_mul_inv,div_le_one (exp_pos _)]
  exact Real.add_one_le_exp _

def heatBudget (t : ℝ) : Operator :=
  neutralFriedrichsHeat t * neutralFriedrichsHeat t +
    (2*t) • (generatorStep t * neutralFriedrichsHeat t)

theorem budget_norm {t : ℝ} (ht : 0<t) : ‖heatBudget t‖≤1 := by
  let G := complexNeutralGreen
  let v := inverseHeat t
  let w := slope t
  have a : Continuous v := (UV.SeamResummed.heat_diff t).continuous
  have b : Continuous w := slope_continuous t
  have h : cfc (budget t) G=heatBudget t := by
    unfold budget
    rw [cfc_add G (fun x => v x*v x) (fun x => 2*t*(w x*v x)) (a.mul a).continuousOn
      (continuous_const.mul (b.mul a)).continuousOn,
      cfc_const_mul (2*t) (fun x => w x*v x) G (b.mul a).continuousOn,
      cfc_mul v v G a.continuousOn a.continuousOn,
      cfc_mul w v G b.continuousOn a.continuousOn]
    rfl
  rw [←h]
  apply norm_cfc_le zero_le_one
  intro x hx
  exact budget_one ht (spectrum_nonneg_of_nonneg
    ((ContinuousLinearMap.nonneg_iff_isPositive _).mpr complex_neutral_green_isPositive) hx)

end UV.OpticalMoment

end

/-! Half-density energy coordinate for the exact killed neutral transfer in the quartic normal variable. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open private UV.OpticalPairVolume.heat_factor from UV.NeutralTipHeatKernel
def energyVec (t : ℝ) (f : RadialL2) : RadialL2 :=
  complexNeutralVolterra.adjoint (generatorStep t f)

theorem recover (t : ℝ) (f : RadialL2) :
    complexNeutralVolterra (energyVec t f)=neutralFriedrichsHeat t f := by
  rw [UV.OpticalPairVolume.heat_factor]
  rfl

theorem step_tip (t : ℝ) (f : RadialL2) :
    ∀ᵐ r ∂radialMeasure,‖neutralFriedrichsHeat t f r‖≤2*sqrt r*‖energyVec t f‖ := by
  rw [←recover]
  exact complex_neutral_volterra_tip_bound _

theorem adjoint_pair (P : Operator) (hP : IsSelfAdjoint P) (f g : RadialL2) :
    ⟪f,P g⟫=⟪P f,g⟫ := by
  rw [←ContinuousLinearMap.adjoint_inner_left,←ContinuousLinearMap.star_eq_adjoint,hP.star_eq]

theorem scalar_energy (t : ℝ) (f : RadialL2) :
    ⟪f,generatorStep t (neutralFriedrichsHeat t f)⟫=⟪energyVec t f,energyVec t f⟫ := by
  have h : IsSelfAdjoint (generatorStep t) := cfc_predicate _ _
  rw [adjoint_pair _ h,←recover,←ContinuousLinearMap.adjoint_inner_left]
  rfl

theorem energy_law {t : ℝ} (ht : 0<t) (f : RadialL2) :
    ‖neutralFriedrichsHeat t f‖^2+2*t*‖energyVec t f‖^2 ≤ ‖f‖^2 := by
  have h : (⟪f,heatBudget t f⟫).re=‖neutralFriedrichsHeat t f‖^2+2*t*‖energyVec t f‖^2 := by
    change (⟪f,neutralFriedrichsHeat t (neutralFriedrichsHeat t f)+
      ((2*t:ℝ):ℂ) • generatorStep t (neutralFriedrichsHeat t f)⟫).re=_
    rw [inner_add_right,inner_smul_right,scalar_energy,
      adjoint_pair _ (neutral_friedrichs_heat_selfAdjoint t),Complex.add_re,Complex.re_ofReal_mul]
    simp only [←RCLike.re_eq_complex_re,←norm_sq_eq_re_inner]
  have b := (heatBudget t).le_of_opNorm_le (budget_norm ht) f
  rw [←h,sq]
  exact (Complex.re_le_norm _).trans ((norm_inner_le_norm ..).trans
    (mul_le_mul_of_nonneg_left (by simpa using b) (norm_nonneg _)))

end UV.OpticalMoment

end

/-! A general nonnegative radial potential. Integrability against r dr makes its tip contribution arbitrarily small in the energy norm. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

structure Cost where
  V : ℝ→ℝ
  measurable : Measurable V
  nn : ∀ r,0≤V r
  cont : ContinuousOn V (Ioi 0)
  small : Integrable (fun r => r*V r) radialMeasure

variable (P : Cost)

def tail (K r : ℝ) := r*max (P.V r-K) 0
theorem radial_in : ∀ᵐ r ∂radialMeasure,r∈Ioo (0:ℝ) 1 :=
  radial_measure_eq_open ▸ ae_restrict_mem measurableSet_Ioo

theorem tail_int {K : ℝ} (p : 0≤K) : Integrable (tail P K) radialMeasure := by
  refine P.small.mono' ((measurable_id.mul
    ((P.measurable.sub measurable_const).max measurable_const)).aestronglyMeasurable) ?_
  filter_upwards [radial_in] with r hr
  rw [tail,Real.norm_of_nonneg (mul_nonneg hr.1.le (le_max_right _ _))]
  exact mul_le_mul_of_nonneg_left (max_le (sub_le_self _ p) (P.nn _)) hr.1.le

theorem cut_tail : ∃ K : ℝ,0≤K ∧ 4*exp 1*(∫ r,tail P K r ∂radialMeasure) ≤ 1 := by
  have h : Tendsto (fun n : ℕ => ∫ r,tail P n r ∂radialMeasure) atTop
      (𝓝 (∫ _ : ℝ,(0:ℝ) ∂radialMeasure)) := by
    apply tendsto_integral_of_dominated_convergence (fun r => r*P.V r)
    · exact fun n => (tail_int P (Nat.cast_nonneg n)).aestronglyMeasurable
    · exact P.small
    · intro n
      filter_upwards [radial_in] with r hr
      rw [tail,Real.norm_of_nonneg (mul_nonneg hr.1.le (le_max_right _ _))]
      exact mul_le_mul_of_nonneg_left (max_le (sub_le_self _ (Nat.cast_nonneg _)) (P.nn _)) hr.1.le
    · apply ae_of_all
      intro r
      apply tendsto_const_nhds.congr'
      filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (P.V r))] with n hn
      rw [tail,max_eq_right (sub_nonpos.mpr hn),mul_zero]
  rw [integral_zero] at h
  obtain ⟨n,hn⟩ := ((h.const_mul (4*exp 1)).eventually
    (gt_mem_nhds (show 4*exp 1*0<1 by simp))).exists
  exact ⟨n,Nat.cast_nonneg _,le_of_lt hn⟩

def clipped (N : ℕ) (r : ℝ) := min (P.V r) (N:ℝ)
theorem clip_m (N : ℕ) : Measurable (clipped P N) := P.measurable.min measurable_const
theorem clip_nn (N : ℕ) (r : ℝ) : 0≤clipped P N r := le_min (P.nn _) (by positivity)

theorem exp_step {t x : ℝ} (ht : 0<t) (px : 0≤x) (h : 2*t*x≤1) :
    exp (t*x)^2 ≤ 1+2*t*x*exp 1 := by
  let y := 2*t*x
  have p : 0≤y := by unfold y; positivity
  have e : exp (-y)*exp y=1 := by rw [←exp_add,neg_add_cancel,exp_zero]
  have a := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-y)) (exp_pos y).le
  have b := mul_le_mul_of_nonneg_left (exp_le_exp.mpr h) p
  rw [sq,←exp_add,show t*x+t*x=y by unfold y;ring]
  change exp y ≤ 1+y*exp 1
  change y*exp y≤_ at b
  linarith only [a,e,b]

end UV.OpticalMoment

end

/-! The clipped left-endpoint tilt has an operator norm bound uniform in the clipping level once the time step is fine enough. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

variable {t K : ℝ} (P : Cost) {N : ℕ}
def squareWeight (t : ℝ) (N : ℕ) (f : RadialL2) (r : ℝ) :=
  exp (t*clipped P N r)^2 * ‖neutralFriedrichsHeat t f r‖^2

theorem step_dom (ht : 0<t) (h : 2*t*N≤1) (f : RadialL2) :
    ∀ᵐ r ∂radialMeasure,squareWeight P t N f r ≤
      (1+2*t*exp 1*K)*‖neutralFriedrichsHeat t f r‖^2 +
      8*t*exp 1*‖energyVec t f‖^2 * tail P K r := by
  filter_upwards [step_tip t f,radial_in] with r hr p
  let a := max (P.V r-K) 0
  have b : 0≤a := le_max_right _ _
  have c : clipped P N r ≤ K+a := (min_le_left _ _).trans (by
    have hq : P.V r-K≤a := le_max_left _ _
    linarith only [hq])
  let z := ‖neutralFriedrichsHeat t f r‖^2
  have z0 : 0≤z := sq_nonneg _
  have u : z ≤ 4*r*‖energyVec t f‖^2 := by
    refine (pow_le_pow_left₀ (norm_nonneg _) hr 2).trans_eq ?_
    rw [mul_pow,mul_pow,sq_sqrt p.1.le]
    ring
  have v := exp_step ht (clip_nn P N r)
    ((mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)).trans h)
  calc
    _ ≤ (1+2*t*exp 1*(K+a))*z := mul_le_mul_of_nonneg_right (v.trans
      (by nlinarith only [mul_le_mul_of_nonneg_left c (show 0≤2*t*exp 1 by positivity)])) z0
    _ = (1+2*t*exp 1*K)*z+2*t*exp 1*a*z := by ring
    _ ≤ _ := add_le_add le_rfl ((mul_le_mul_of_nonneg_left u
      (show 0≤2*t*exp 1*a by positivity)).trans_eq (by dsimp [tail,a];ring))

theorem half_norm (f : RadialL2) :
    (∫ r,‖f r‖^2 ∂radialMeasure)=‖f‖^2 := by
  have hi := L2.integrable_inner (𝕜:=ℂ) f f
  have e := congrArg RCLike.re (L2.inner_def (𝕜:=ℂ) f f)
  rw [←integral_re hi] at e
  simpa only [←norm_sq_eq_re_inner] using e.symm

theorem pay_step (hK : 0≤K) (cut : 4*exp 1*(∫ r,tail P K r ∂radialMeasure) ≤ 1)
    (ht : 0<t) (h : 2*t*N≤1) (f : RadialL2) :
    (∫ r,squareWeight P t N f r ∂radialMeasure) ≤ exp (t*(exp 1*K))^2*‖f‖^2 := by
  have i := (memLp_two_iff_integrable_sq_norm
    (Lp.stronglyMeasurable (neutralFriedrichsHeat t f)).aestronglyMeasurable).mp (Lp.memLp _)
  let A := 1+2*t*exp 1*K
  let B := 8*t*exp 1*‖energyVec t f‖^2
  refine (integral_mono_of_nonneg (ae_of_all _ fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))
    ((i.const_mul A).add ((tail_int P hK).const_mul B)) (step_dom P ht h f)).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add (i.const_mul A) ((tail_int P hK).const_mul B),
    integral_const_mul,integral_const_mul,half_norm]
  have a : 1≤A := le_add_of_nonneg_right (by positivity)
  have b : A≤exp (t*(exp 1*K))^2 := by
    rw [sq,←exp_add]
    apply le_trans _ (Real.add_one_le_exp _)
    exact le_of_eq (by unfold A;ring)
  have c : B*(∫ r,tail P K r ∂radialMeasure) ≤ A*(2*t*‖energyVec t f‖^2) := by
    have p := mul_le_mul_of_nonneg_right (cut.trans a)
      (show 0≤2*t*‖energyVec t f‖^2 by positivity)
    dsimp only [B]
    linarith only [p]
  exact (add_le_add le_rfl c).trans ((le_of_eq (mul_add ..).symm).trans
    (mul_le_mul b (energy_law ht f) (by positivity) (by positivity)))

end UV.OpticalMoment

end

/-! Ground conjugation of arbitrary bounded nonnegative endpoint observables. The wave lives in dr and its squared norm is the prepared L² cost. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.NeutralTipCharge UV.OpticalCurrentCone
open private UV.OpticalPairVolume.prepared_weight_measure UV.OpticalPairVolume.prepared_weight_measurable
  UV.OpticalPairVolume.preparedWeight from UV.NeutralTipGroundKernel

abbrev law := quarticRadiusLaw neutralChargeDensity
local instance lawProb : IsProbabilityMeasure law := neutral_density_data.1
def baseScale := sqrt (∫ y,y^4*regularProfile y^2 ∂interior)
abbrev mode := neutralEigenfunction neutralFrequency
abbrev energy := neutralFrequency^2
def unitWave (r : ℝ) := r^2*neutralProfile r

theorem wave_read {r : ℝ} (hr : r∈Ioo (0:ℝ) 1) :
    unitWave r=mode r/baseScale := by
  unfold unitWave neutralProfile baseScale regularProfile mode
  rw [←mul_div_assoc,←mul_div_assoc,mul_div_cancel_left₀ _ (pow_ne_zero 2 hr.1.ne')]

theorem wave_m : Measurable unitWave :=
  (measurable_id.pow_const _).mul neutral_profile_normalized.1

theorem wave_integral (f : ℝ→ℝ) :
    (∫ r,f r ∂law)=∫ r,unitWave r^2*f r ∂radialMeasure := by
  unfold law
  rw [UV.OpticalPairVolume.prepared_weight_measure,integral_withDensity_eq_integral_toReal_smul
    UV.OpticalPairVolume.prepared_weight_measurable (.of_forall fun _=>ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  exact ae_of_all _ fun r => by
    change (ENNReal.ofReal (r^4*neutralProfile r^2)).toReal*f r=(r^2*neutralProfile r)^2*f r
    rw [ENNReal.toReal_ofReal (by positivity)]
    ring

structure Test where
  f : ℝ→ℝ
  m : Measurable f
  nn : ∀ r,0≤f r
  bound : ∃ C : ℝ,∀ r,f r≤C

def wave (F : Test) (r : ℝ) : ℂ := ((unitWave r*F.f r:ℝ):ℂ)

theorem wave_mem (F : Test) : MemLp (wave F) 2 radialMeasure := by
  obtain ⟨C,h⟩ := F.bound
  apply ((Lp.memLp neutralPreparedMode).norm.const_mul C).mono'
    (Complex.measurable_ofReal.comp (wave_m.mul F.m)).aestronglyMeasurable
  filter_upwards [neutral_prepared_mode_coe] with r hr
  change ‖wave F r‖ ≤ C*‖neutralPreparedMode r‖
  rw [wave,Complex.norm_real,norm_mul,Real.norm_of_nonneg (F.nn r),hr,
    Complex.norm_real,mul_comm]
  exact mul_le_mul_of_nonneg_right (h r) (norm_nonneg (unitWave r))

def vec (F : Test) := (wave_mem F).toLp (wave F)
theorem vec_coe (F : Test) : (vec F:ℝ→ℂ) =ᵐ[radialMeasure] wave F :=
  (wave_mem F).coeFn_toLp

theorem vec_sq (F : Test) : ‖vec F‖^2=∫ r,F.f r^2 ∂law := by
  rw [←half_norm,wave_integral]
  apply integral_congr_ae
  filter_upwards [vec_coe F] with r h
  rw [h,wave,Complex.norm_real,Real.norm_eq_abs,sq_abs,mul_pow]

end UV.OpticalMoment

end

/-! Relate the bounded Markov iteration to the actual half-density semigroup, retaining the free ground energy. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open ProbabilityTheory
open private UV.OpticalPairVolume.heat_kernel_integrable_mul
  UV.OpticalPairVolume.density_row UV.OpticalPairVolume.measurable_density_row
  UV.OpticalPairVolume.transition_density_ae from UV.NeutralTipGroundKernel
variable {t : ℝ}

def evolve (t : ℝ) (F : Test) (r : ℝ) := ∫ s,F.f s ∂neutralGroundKernel t r

theorem test_integrable (F : Test) (μ : Measure ℝ) [IsFiniteMeasure μ] : Integrable F.f μ := by
  obtain ⟨C,h⟩ := F.bound
  apply Integrable.of_bound F.m.aestronglyMeasurable C
  exact ae_of_all _ fun x => (Real.norm_of_nonneg (F.nn x)).trans_le (h x)

theorem evolve_meas (t : ℝ) (F : Test) : Measurable (evolve t F) := by
  have a : evolve t F=fun r =>
      (∫⁻ s,ENNReal.ofReal (F.f s) ∂neutralGroundKernel t r).toReal := by
    funext r
    exact integral_eq_lintegral_of_nonneg_ae (.of_forall F.nn) F.m.aestronglyMeasurable
  rw [a]
  exact F.m.ennreal_ofReal.lintegral_kernel.ennreal_toReal

theorem evolve_pos (t : ℝ) (F : Test) (r : ℝ) : 0≤evolve t F r := integral_nonneg F.nn
theorem evolve_bound (ht : 0<t) (F : Test) {C : ℝ} (b : ∀ r,F.f r≤C) (r : ℝ) :
    evolve t F r ≤ C := by
  letI := neutral_ground_kernel_markov ht
  letI := (neutral_ground_kernel_markov ht).isProbabilityMeasure r
  exact (integral_mono (test_integrable F (neutralGroundKernel t r)) (integrable_const C) b).trans_eq
    (by simp)

theorem heat_read (ht : 0<t) (F : Test) :
    ∀ᵐ r ∂radialMeasure,
      (neutralFriedrichsHeat t (vec F) r).re =
        ∫ s,(neutralFriedrichsKernel t r s).re*(unitWave s*F.f s) ∂radialMeasure := by
  filter_upwards [neutral_friedrichs_kernel_action ht (vec F)] with r hr
  rw [hr,←RCLike.re_eq_complex_re,
    ←integral_re (UV.OpticalPairVolume.heat_kernel_integrable_mul t r (vec F))]
  apply integral_congr_ae
  filter_upwards [vec_coe F] with s hv
  rw [hv,wave,RCLike.re_eq_complex_re,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]

theorem heat_conjugate (ht : 0<t) (F : Test) :
    ∀ᵐ r ∂radialMeasure,unitWave r*evolve t F r =
      exp (t*energy)*(neutralFriedrichsHeat t (vec F) r).re := by
  filter_upwards [radial_in,heat_read ht F] with r hr h
  rw [h,evolve,UV.OpticalPairVolume.density_row t hr,
    integral_withDensity_eq_integral_toReal_smul (UV.OpticalPairVolume.measurable_density_row t r)
      ((UV.OpticalPairVolume.transition_density_ae t hr).mono fun s hs=>hs ▸ ENNReal.ofReal_lt_top) _,
    ←integral_const_mul,←integral_const_mul]
  apply integral_congr_ae
  filter_upwards [UV.OpticalPairVolume.transition_density_ae t hr,radial_in] with s hw hs
  rw [hw,ENNReal.toReal_ofReal (neutral_ground_transition_nonnegative ht hr hs),smul_eq_mul,
    wave_read hr,wave_read hs]
  have p : 0<mode r := neutral_first_regular_mode.2.2.2.1 r hr
  change (mode r/baseScale)*(exp (t*energy)*(neutralFriedrichsKernel t r s).re*
    mode s/mode r*F.f s)=exp (t*energy)*((neutralFriedrichsKernel t r s).re*(mode s/baseScale*F.f s))
  by_cases e : baseScale=0
  · simp [e]
  field_simp

end UV.OpticalMoment

end

/-! One clipped multiplication followed by one Markov transition. The rate depends on the radial potential alone. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

variable {t K : ℝ} (P : Cost) {N : ℕ}

def node (N : ℕ) (t r : ℝ) := exp (t*clipped P N r)

def tilted (N : ℕ) (ht : 0<t) (F : Test) : Test where
  f r := node P N t r * evolve t F r
  m := ((measurable_const.mul (clip_m P N)).exp).mul (evolve_meas t F)
  nn r := mul_nonneg (exp_nonneg _) (evolve_pos ..)
  bound := by
    obtain ⟨C,b⟩ := F.bound
    refine ⟨exp (t*N)*C,fun r => ?_⟩
    exact mul_le_mul (exp_le_exp.mpr (mul_le_mul_of_nonneg_left (min_le_right ..) ht.le))
      (evolve_bound ht F b r) (evolve_pos ..) (exp_nonneg _)

theorem square_int (F : Test) : Integrable (fun r => unitWave r^2 * F.f r^2) radialMeasure := by
  have i := (memLp_two_iff_integrable_sq_norm
    (Lp.stronglyMeasurable (vec F)).aestronglyMeasurable).mp (Lp.memLp _)
  apply i.congr
  filter_upwards [vec_coe F] with r hr
  rw [hr,wave,Complex.norm_real,Real.norm_eq_abs,sq_abs,mul_pow]

theorem compare_step (ht : 0<t) (N : ℕ) (F : Test) :
    ‖vec (tilted P N ht F)‖^2 ≤
      exp (t*energy)^2*(∫ r,squareWeight P t N (vec F) r ∂radialMeasure) := by
  have m : Measurable (squareWeight P t N (vec F)) :=
    (((measurable_const.mul (clip_m P N)).exp).pow_const 2).mul
      ((Lp.stronglyMeasurable _).measurable.norm.pow_const _)
  have i : Integrable (squareWeight P t N (vec F)) radialMeasure := by
    have j := (memLp_two_iff_integrable_sq_norm
      (Lp.stronglyMeasurable (neutralFriedrichsHeat t (vec F))).aestronglyMeasurable).mp (Lp.memLp _)
    apply (j.const_mul (exp (t*N)^2)).mono' m.aestronglyMeasurable
    exact ae_of_all _ fun r => by
      rw [squareWeight,Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (exp_nonneg _)
        (exp_le_exp.mpr (mul_le_mul_of_nonneg_left (min_le_right ..) ht.le)) _) (sq_nonneg _)
  rw [vec_sq,wave_integral,←integral_const_mul]
  apply integral_mono_ae (square_int _) (i.const_mul _)
  filter_upwards [heat_conjugate ht F] with r h
  let z := neutralFriedrichsHeat t (vec F) r
  have k : z.re^2≤‖z‖^2 := by
    rw [←sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) _
  change unitWave r^2 * (node P N t r * evolve t F r)^2 ≤
    exp (t*energy)^2 * (node P N t r ^ 2 * ‖z‖^2)
  calc
    _ = node P N t r ^ 2 * (unitWave r*evolve t F r)^2 := by ring
    _ = exp (t*energy)^2 * (node P N t r^2 * z.re^2) := by rw [h];dsimp [z];ring
    _ ≤ _ := by gcongr

def rate (K : ℝ) := energy+exp 1*K

theorem tilted_norm (hK : 0≤K) (cut : 4*exp 1*(∫ r,tail P K r ∂radialMeasure) ≤ 1)
    (ht : 0<t) (h : 2*t*N≤1) (F : Test) :
    ‖vec (tilted P N ht F)‖ ≤ exp (t*rate K)*‖vec F‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  apply (compare_step P ht N F).trans
  refine (mul_le_mul_of_nonneg_left (pay_step P hK cut ht h _) (sq_nonneg _)).trans_eq ?_
  rw [rate,mul_add,exp_add,mul_pow,mul_pow,mul_assoc]

end UV.OpticalMoment

end

/-! Exact endpoint recursion for the newest-first Markov grid, with one earlier-endpoint cost per increment. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open ProbabilityTheory UV.NeutralTipCharge
open private UV.OpticalPairVolume.step UV.OpticalPairVolume.start UV.OpticalPairVolume.push
  UV.OpticalPairVolume.step_integral UV.OpticalPairVolume.mstart from UV.NeutralTipRadialGrid
open private UV.OpticalPairVolume.real_pair_read from UV.NeutralTipHeatIncrement

variable {t K : ℝ} (P : Cost) {N : ℕ}

def chain (N : ℕ) (ht : 0<t) : Test → ℕ → Test
  | F, 0 => F
  | F, n+1 => chain N ht (tilted P N ht F) n

theorem chain_norm (hK : 0≤K) (cut : 4*exp 1*(∫ r,tail P K r ∂radialMeasure) ≤ 1)
    (ht : 0<t) (h : 2*t*N≤1) (F : Test) (n : ℕ) :
    ‖vec (chain P N ht F n)‖ ≤ exp (n*t*rate K)*‖vec F‖ := by
  induction n generalizing F with
  | zero => simp [chain]
  | succ n ih =>
    rw [chain]
    refine (ih _).trans ((mul_le_mul_of_nonneg_left (tilted_norm P hK cut ht h F)
      (exp_nonneg _)).trans_eq ?_)
    rw [←mul_assoc,←exp_add]
    push_cast
    ring_nf

def pairTerm (G F : Test) (x : ℝ) := ENNReal.ofReal (G.f x*F.f x)

theorem pair_le (G F : Test) :
    (∫⁻ x,pairTerm G F x ∂law) ≤ ENNReal.ofReal (‖vec G‖*‖vec F‖) := by
  letI : IsProbabilityMeasure law := neutral_density_data.1
  have i : Integrable (fun x=>G.f x*F.f x) law := by
    obtain ⟨C,b⟩ := G.bound
    obtain ⟨D,d⟩ := F.bound
    apply Integrable.of_bound (G.m.mul F.m).aestronglyMeasurable (C*D)
    exact ae_of_all _ fun x => (Real.norm_of_nonneg (mul_nonneg (G.nn x) (F.nn x))).trans_le
      (mul_le_mul (b x) (d x) (F.nn x) ((G.nn x).trans (b x)))
  unfold pairTerm
  rw [←ofReal_integral_eq_lintegral_ofReal i (.of_forall fun x=>mul_nonneg (G.nn x) (F.nn x)),
    wave_integral]
  apply ENNReal.ofReal_le_ofReal
  refine le_trans ?_ ((Complex.re_le_norm _).trans (norm_inner_le_norm (𝕜:=ℂ) (vec G) (vec F)))
  rw [UV.OpticalPairVolume.real_pair_read (x:=vec G) (y:=vec F)
    (a:=fun r=>unitWave r*G.f r) (b:=fun r=>unitWave r*F.f r) (vec_coe G) (vec_coe F)]
  exact le_of_eq (integral_congr_ae (.of_forall fun _ => by ring))

def bill (N : ℕ) (t : ℝ) (p : NeutralGrid) (n : ℕ) :=
  ∑ i ∈ Finset.range n, t*clipped P N (p (i+1))

def gridPay (N : ℕ) (t : ℝ) (G F : Test) (n : ℕ) (p : NeutralGrid) :=
  ENNReal.ofReal (G.f (p n) * exp (bill P N t p n) * F.f (p 0))

theorem gridPay_meas (N : ℕ) (t : ℝ) (G F : Test) (n : ℕ) :
    Measurable (gridPay P N t G F n) := by
  have m : Measurable (fun p => bill P N t p n) :=
    Finset.measurable_fun_sum _ fun i _ => measurable_const.mul
      ((clip_m P N).comp (measurable_pi_apply _))
  exact (((G.m.comp (measurable_pi_apply n)).mul m.exp).mul
    (F.m.comp (measurable_pi_apply 0))).ennreal_ofReal

theorem bill_push (N : ℕ) (t : ℝ) (p : NeutralGrid) (x : ℝ) (n : ℕ) :
    bill P N t (UV.OpticalPairVolume.push (p,x)) (n+1)=
      t*clipped P N (p 0)+bill P N t p n := by
  rw [bill,Finset.sum_range_succ',add_comm]
  rfl

end UV.OpticalMoment

end

/-! Repeated integration against the ground transition, with every factor depending on the actual path. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open ProbabilityTheory
open private UV.OpticalPairVolume.step UV.OpticalPairVolume.start UV.OpticalPairVolume.push
  UV.OpticalPairVolume.step_integral UV.OpticalPairVolume.mstart from UV.NeutralTipRadialGrid
variable {t K : ℝ} (P : Cost) {N : ℕ}

theorem step_pay (N : ℕ) (ht : 0<t) (G F : Test) (n : ℕ) (p : NeutralGrid) :
    (∫⁻ q,gridPay P N t G F (n+1) q ∂UV.OpticalPairVolume.step t p) =
      gridPay P N t G (tilted P N ht F) n p := by
  rw [UV.OpticalPairVolume.step_integral ht p _ (gridPay_meas ..)]
  letI := (neutral_ground_kernel_markov ht).isProbabilityMeasure (p 0)
  let A := G.f (p n) * exp (bill P N t p n) * node P N t (p 0)
  have a : 0≤A := mul_nonneg (mul_nonneg (G.nn _) (exp_nonneg _)) (exp_nonneg _)
  calc
    _ = ∫⁻ x, ENNReal.ofReal (A*F.f x) ∂neutralGroundKernel t (p 0) := by
      apply lintegral_congr
      intro x
      rw [gridPay,bill_push,exp_add]
      change ENNReal.ofReal (G.f (p n)*(node P N t (p 0)*exp (bill P N t p n))*F.f x)=_
      congr 1
      unfold A
      ring
    _ = _ := by
      rw [←ofReal_integral_eq_lintegral_ofReal
        ((test_integrable F (neutralGroundKernel t (p 0))).const_mul A)
        (.of_forall fun x=>mul_nonneg a (F.nn x)),integral_const_mul]
      change ENNReal.ofReal (A*evolve t F (p 0)) =
        ENNReal.ofReal (G.f (p n)*exp (bill P N t p n)*(node P N t (p 0)*evolve t F (p 0)))
      rw [show A=G.f (p n)*exp (bill P N t p n)*node P N t (p 0) by rfl,mul_assoc]

theorem joint_grid (N : ℕ) (ht : 0<t) (G F : Test) (n : ℕ) :
    (∫⁻ p,gridPay P N t G F n p ∂neutralGridLaw t n)=
      ∫⁻ x,pairTerm G (chain P N ht F n) x ∂law := by
  induction n generalizing F with
  | zero =>
    rw [neutralGridLaw,lintegral_map (gridPay_meas ..) UV.OpticalPairVolume.mstart]
    apply lintegral_congr
    intro x
    simp [gridPay,bill,chain,pairTerm,UV.OpticalPairVolume.start]
  | succ n ih =>
    rw [chain,←ih,neutralGridLaw,Measure.lintegral_bind
      (UV.OpticalPairVolume.step t).aemeasurable (gridPay_meas P N t G F (n+1)).aemeasurable]
    exact lintegral_congr (step_pay P N ht G F n)

theorem paid_grid (hK : 0≤K) (cut : 4*exp 1*(∫ r,tail P K r ∂radialMeasure) ≤ 1)
    (ht : 0<t) (h : 2*t*N≤1) (G F : Test) (n : ℕ) :
    (∫⁻ p,gridPay P N t G F n p ∂neutralGridLaw t n) ≤
      ENNReal.ofReal (‖vec G‖*(exp (n*t*rate K)*‖vec F‖)) := by
  rw [joint_grid P N ht]
  exact (UV.OpticalMoment.pair_le G (chain P N ht F n)).trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_left (chain_norm P hK cut ht h F n) (norm_nonneg _)))

end UV.OpticalMoment

end

/-! Reverse grid and its two true endpoints. The mesh tends to zero on the same dyadic sequence. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open private UV.SeamAngular.mesh_zero UV.SeamAngular.node UV.SeamAngular.right_sum from UV.ContinueSeamClockLimit
variable {T : ℝ}
def tick (T : ℝ) (n : ℕ) := T/(2:ℝ)^n
def instant (T : ℝ) (n i : ℕ) := T-T*(i:ℝ)/(2:ℝ)^n

theorem tick_pos (ht : 0<T) (n : ℕ) : 0<tick T n := div_pos ht (by positivity)
theorem tick_zero (T : ℝ) : Tendsto (tick T) atTop (𝓝 0) := UV.SeamAngular.mesh_zero T

theorem edge (T : ℝ) (n : ℕ) :
    instant T n 0=T ∧ instant T n (2^n)=0 := by
  unfold instant
  push_cast
  constructor
  · simp
  · field_simp; ring

def evaluate (T : ℝ) (f : ℝ→ℝ) (n : ℕ) :=
  ∑ i ∈ Finset.range (2^n),tick T n * f (instant T n (i+1))

theorem rotate_sum (g : ℕ→ℝ) (n : ℕ) :
    (∑ i ∈ Finset.range n,g (i+1))= (∑ i ∈ Finset.range n,g i)+(g n-g 0) := by
  have h := (Finset.sum_range_succ g n).symm.trans (Finset.sum_range_succ' g n)
  linarith only [h]

theorem quad_limit (ht : 0<T) {f : ℝ→ℝ} (cf : ContinuousOn f (Icc 0 T)) :
    Tendsto (evaluate T f) atTop (𝓝 (∫ v in (0:ℝ)..T,f v)) := by
  have a := UV.SeamAngular.right_sum ht cf
  have b := (tick_zero T).mul_const (f 0 - f T)
  rw [zero_mul] at b
  have z := a.add b
  rw [add_zero] at z
  apply z.congr
  intro n
  have h := rotate_sum (fun i => tick T n * f (instant T n i)) (2^n)
  rw [(edge T n).1,(edge T n).2,←mul_sub] at h
  exact h.symm

end UV.OpticalMoment

end

/-! Put both endpoint vectors on the same finite radial grid. Equality of pushforwards suffices, including for the exponential functional. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.NeutralTipPair
variable {T : ℝ} (P : Cost)

theorem observe (v : ℝ) : Measurable (fun p : RadialHistory T => p.val v) :=
  ((continuous_eval_const _).comp continuous_subtype_val).measurable

def approxPay (N : ℕ) (G F : Test) (n : ℕ) (p : RadialHistory T) :=
  ENNReal.ofReal (G.f (p.val 0) * exp (evaluate T (fun t=>clipped P N (p.val t)) n) * F.f (p.val T))

theorem approx_meas (N : ℕ) (G F : Test) (n : ℕ) :
    Measurable (approxPay P N G F n (T:=T)) := by
  have m : Measurable (fun p : RadialHistory T =>
      evaluate T (fun t=>clipped P N (p.val t)) n) :=
    Finset.measurable_fun_sum _ fun i _ => measurable_const.mul ((clip_m P N).comp (observe _))
  exact (((G.m.comp (observe 0)).mul m.exp).mul (F.m.comp (observe T))).ennreal_ofReal

theorem sample_grid (ht : 0<T) (N : ℕ) (G F : Test) (n : ℕ) :
    (∫⁻ p,approxPay P N G F n p ∂neutralContinuousRadialLaw ht) =
    ∫⁻ p,gridPay P N (tick T n) G F (2^n) p ∂neutralDyadicGrid T n := by
  let d := (2:ℕ)^n
  let Ψ (x : Fin (d+1)→ℝ) :=
    ENNReal.ofReal (G.f (x (Fin.last d)) * exp (∑ i : Fin d,tick T n * clipped P N (x i.succ)) *
      F.f (x 0))
  have mΨ : Measurable Ψ := by
    have m : Measurable (fun x : Fin (d+1)→ℝ =>
        ∑ i : Fin d,tick T n * clipped P N (x i.succ)) :=
      Finset.measurable_fun_sum _ fun i _ => measurable_const.mul
        ((clip_m P N).comp (measurable_pi_apply _))
    exact (((G.m.comp (measurable_pi_apply _)).mul m.exp).mul
      (F.m.comp (measurable_pi_apply _))).ennreal_ofReal
  let sample (p : NeutralGrid) (i : Fin (d+1)) := p i.val
  let read (p : RadialHistory T) (i : Fin (d+1)) := p.val (instant T n i.val)
  have mr : Measurable read := measurable_pi_lambda _ fun _=>observe _
  have ms : Measurable sample := measurable_pi_lambda _ fun _=>measurable_pi_apply _
  have u : (neutralContinuousRadialLaw ht).map read=(neutralDyadicGrid T n).map sample :=
    neutral_continuous_radial_grid ht n
  have e := congrArg (fun μ=>∫⁻ x,Ψ x ∂μ) u
  dsimp only at e
  rw [lintegral_map mΨ mr,lintegral_map mΨ ms] at e
  have h (p : ℕ→ℝ) := Fin.sum_univ_eq_sum_range (fun i=>tick T n * clipped P N (p (i+1))) d
  have l (p : RadialHistory T) : Ψ (read p)=approxPay P N G F n p := by
    change ENNReal.ofReal (G.f (p.val (instant T n (2^n))) * exp (∑ i:Fin d,tick T n *
      clipped P N (p.val (instant T n (i.val+1)))) * F.f (p.val (instant T n 0)))=_
    rw [(edge T n).1,(edge T n).2]
    exact congrArg (fun a=>ENNReal.ofReal (G.f (p.val 0)*exp a*F.f (p.val T)))
      (h (fun i=>p.val (instant T n i)))
  have r (p : NeutralGrid) : Ψ (sample p)=gridPay P N (tick T n) G F (2^n) p :=
    congrArg (fun a=>ENNReal.ofReal (G.f (p d)*exp a*F.f (p 0))) (h p)
  simpa only [l,r] using e

end UV.OpticalMoment

end

/-! Pass from clipped, separated slices to a single exponential on the whole path with both endpoint observables. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.NeutralTipPair
open private UV.OpticalPairVolume.path_occupation_measurable from UV.NeutralTipCellCoulombForm
variable {T K : ℝ} (P : Cost)

def volumeTerm (V g f : ℝ→ℝ) (p : RadialHistory T) :=
  ENNReal.ofReal (g (p.val 0) * exp (neutralRadialOccupation V p) * f (p.val T))

theorem volumeTerm_meas (ht : 0<T) {V g f : ℝ→ℝ}
    (m : Measurable V) (mg : Measurable g) (mf : Measurable f) :
    Measurable (@volumeTerm T V g f) :=
  (((mg.comp (observe 0)).mul (UV.OpticalPairVolume.path_occupation_measurable ht.le m).exp).mul
    (mf.comp (observe T))).ennreal_ofReal

theorem fatou_cap {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    {f : Ω→ℝ≥0∞} {g : ℕ→Ω→ℝ≥0∞} {C : ℝ≥0∞}
    (m : ∀ n,Measurable (g n)) (h : ∀ p,Tendsto (fun n=>g n p) atTop (𝓝 (f p)))
    (b : ∀ᶠ n in atTop,(∫⁻ p,g n p ∂μ)≤C) : (∫⁻ p,f p ∂μ) ≤ C := by
  calc
    _ = ∫⁻ p,liminf (fun n=>g n p) atTop ∂μ := lintegral_congr fun p=>(h p).liminf_eq.symm
    _ ≤ _ := lintegral_liminf_le m
    _ ≤ liminf (fun _ : ℕ=>C) atTop := liminf_le_liminf b
    _ = C := tendsto_const_nhds.liminf_eq

theorem clipped_path (ht : 0<T) (hK : 0≤K) (cut : 4*exp 1*(∫ r,tail P K r ∂radialMeasure) ≤ 1)
    (N : ℕ) (G F : Test) :
    (∫⁻ p,volumeTerm (clipped P N) G.f F.f p ∂neutralContinuousRadialLaw ht) ≤
      ENNReal.ofReal (‖vec G‖*(exp (T*rate K)*‖vec F‖)) := by
  apply fatou_cap _ (approx_meas P N G F)
  · intro p
    have c : ContinuousOn (fun v=>clipped P N (p.val v)) (Icc (0:ℝ) T) :=
      (P.cont.comp p.val.continuous.continuousOn p.property).inf continuousOn_const
    have h := Real.continuous_exp.continuousAt.tendsto.comp (quad_limit ht c)
    have a := (h.const_mul (G.f (p.val 0))).mul_const (F.f (p.val T))
    exact ENNReal.tendsto_ofReal a
  have e := ((tick_zero T).const_mul 2).mul_const (N:ℝ)
  rw [mul_zero,zero_mul] at e
  filter_upwards [e.eventually_lt_const zero_lt_one] with n hn
  rw [sample_grid P ht]
  have j := paid_grid P hK cut (tick_pos ht n) hn.le G F (2^n)
  have d : ((2^n:ℕ):ℝ)*tick T n=T := by
    unfold tick
    push_cast
    field_simp
  rw [d] at j
  exact j

theorem uncapped (ht : 0<T) (p : RadialHistory T) :
    ∀ᶠ N : ℕ in atTop,neutralRadialOccupation (clipped P N) p=neutralRadialOccupation P.V p := by
  have c : ContinuousOn (fun v=>P.V (p.val v)) (Icc (0:ℝ) T) :=
    P.cont.comp p.val.continuous.continuousOn p.property
  obtain ⟨B,b⟩ := isCompact_Icc.exists_bound_of_continuousOn c
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop B)] with N hN
  unfold neutralRadialOccupation
  apply intervalIntegral.integral_congr
  intro x hx
  rw [uIcc_of_le ht.le] at hx
  exact min_eq_left ((le_abs_self _).trans ((b _ hx).trans hN))

end UV.OpticalMoment

end

/-! Bilinear estimate for arbitrary square-integrable endpoint ratios. Both endpoint functions and the full potential are uncapped in one Fatou step. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.NeutralTipPair
open private UV.OpticalPairVolume.path_occupation_measurable from UV.NeutralTipCellCoulombForm
variable {T : ℝ} (P : Cost)

structure Boundary where
  f : ℝ→ℝ
  m : Measurable f
  nn : ∀ r,0≤f r
  sq : Integrable (fun r=>f r ^2) law

def size (G : Boundary) := sqrt (∫ r,G.f r ^2 ∂law)
def capTest (G : Boundary) (N : ℕ) : Test where
  f r := min (G.f r) (N:ℝ)
  m := G.m.min measurable_const
  nn r := le_min (G.nn _) (by positivity)
  bound := ⟨N,fun r => min_le_right _ _⟩

theorem capped_norm (G : Boundary) (N : ℕ) : ‖vec (capTest G N)‖ ≤ size G := by
  apply le_sqrt_of_sq_le
  rw [vec_sq]
  exact integral_mono_of_nonneg (.of_forall fun _=>sq_nonneg _) G.sq
    (.of_forall fun r=>pow_le_pow_left₀ ((capTest G N).nn r) (min_le_left _ _) _)

theorem all_endpoints (ht : 0<T) :
    ∃ C>0,∀ G F : Boundary,
      (∫⁻ p,volumeTerm P.V G.f F.f p ∂neutralContinuousRadialLaw ht) ≤
        ENNReal.ofReal (size G*(C*size F)) := by
  obtain ⟨K,hK,k⟩ := cut_tail P
  refine ⟨exp (T*rate K),exp_pos _,fun G F=>?_⟩
  let f (N : ℕ) := @volumeTerm T (clipped P N) (capTest G N).f (capTest F N).f
  have m (N) : Measurable (f N) :=
    volumeTerm_meas ht (clip_m P N) (capTest G N).m (capTest F N).m
  apply fatou_cap _ m
  · intro p
    apply tendsto_const_nhds.congr'
    filter_upwards [uncapped P ht p,
      tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (G.f (p.val 0))),
      tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (F.f (p.val T)))] with N u g a
    simp only [f,volumeTerm,capTest,min_eq_left g,min_eq_left a,u]
  exact .of_forall fun N => (clipped_path P ht hK k N _ _).trans
    (ENNReal.ofReal_le_ofReal (mul_le_mul (capped_norm G N)
      (mul_le_mul_of_nonneg_left (capped_norm F N) (exp_nonneg _))
      (by positivity) (Real.sqrt_nonneg _)))

theorem boundary_finite (ht : 0<T) (G F : Boundary) :
    Integrable (fun p : RadialHistory T=>G.f (p.val 0) * exp (neutralRadialOccupation P.V p) *
      F.f (p.val T)) (neutralContinuousRadialLaw ht) := by
  obtain ⟨_,_,h⟩ := all_endpoints P ht
  have m := ((G.m.comp (observe 0)).mul
    (UV.OpticalPairVolume.path_occupation_measurable ht.le P.measurable).exp).mul (F.m.comp (observe T))
  refine ⟨m.aestronglyMeasurable,?_⟩
  rw [hasFiniteIntegral_iff_enorm]
  simp_rw [←ofReal_norm_eq_enorm,Real.norm_of_nonneg
    (mul_nonneg (mul_nonneg (G.nn _) (exp_nonneg _)) (F.nn _))]
  exact (h G F).trans_lt ENNReal.ofReal_lt_top

end UV.OpticalMoment

end

/-! The ground-state change of density is exact for every radial L² vector, even unbounded vectors and either singular endpoint. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.NeutralTipPair UV.NeutralTipCharge UV.OpticalCurrentCone
open private UV.OpticalPairVolume.prepared_weight_measure UV.OpticalPairVolume.prepared_weight_measurable
  UV.OpticalPairVolume.preparedWeight from UV.NeutralTipGroundKernel

def ratio (v : RadialL2) (r : ℝ) := ‖v r‖/|unitWave r|

theorem wave_pos {r : ℝ} (hr : r∈Ioo (0:ℝ) 1) : 0<unitWave r :=
  mul_pos (sq_pos_of_pos hr.1) (neutral_profile_normalized.2.1 _ hr)

theorem scaled_square (v : RadialL2) {r : ℝ} (hr : r∈Ioo (0:ℝ) 1) :
    unitWave r^2*ratio v r^2=‖v r‖^2 := by
  rw [ratio,div_pow,sq_abs,←mul_div_assoc,mul_div_cancel_left₀ _ (pow_ne_zero 2 (wave_pos hr).ne')]

def endpoint (v : RadialL2) : Boundary where
  f := ratio v
  nn r := div_nonneg (norm_nonneg _) (abs_nonneg _)
  m := (Lp.stronglyMeasurable v).measurable.norm.div wave_m.abs
  sq := by
    unfold law
    rw [UV.OpticalPairVolume.prepared_weight_measure,integrable_withDensity_iff_integrable_smul'
      UV.OpticalPairVolume.prepared_weight_measurable (.of_forall fun _=>ENNReal.ofReal_lt_top)]
    have i := (memLp_two_iff_integrable_sq_norm
      (Lp.stronglyMeasurable v).aestronglyMeasurable).mp (Lp.memLp _)
    apply i.congr
    filter_upwards [radial_in] with r hr
    change ‖v r‖^2=(ENNReal.ofReal (r^4*neutralProfile r^2)).toReal*ratio v r^2
    rw [ENNReal.toReal_ofReal (by positivity),←scaled_square v hr,unitWave]
    ring

theorem endpoint_norm (v : RadialL2) : size (endpoint v) = ‖v‖ := by
  have h : (∫ r,(endpoint v).f r^2 ∂law)=‖v‖^2 := by
    rw [wave_integral,←half_norm]
    exact integral_congr_ae (radial_in.mono fun _ hr => scaled_square v hr)
  rw [size,h,sqrt_sq (norm_nonneg _)]

def markedPath (P : Cost) {T : ℝ} (v w : RadialL2) (p : RadialHistory T) :=
  ratio v (p.val 0)*exp (neutralRadialOccupation P.V p)*ratio w (p.val T)

theorem positive_moment (P : Cost) {T : ℝ} (ht : 0<T) :
    ∃ C>0,∀ v w : RadialL2,
      Integrable (markedPath P v w) (neutralContinuousRadialLaw ht) ∧
      (∫ p,markedPath P v w p ∂neutralContinuousRadialLaw ht) ≤ ‖v‖*(C*‖w‖) := by
  obtain ⟨C,c,b⟩ := all_endpoints P ht
  refine ⟨C,c,fun v w=>?_⟩
  have i : Integrable (markedPath P v w) (neutralContinuousRadialLaw ht) :=
    boundary_finite P ht (endpoint v) (endpoint w)
  have a := b (endpoint v) (endpoint w)
  rw [endpoint_norm,endpoint_norm] at a
  refine ⟨i,?_⟩
  apply (ENNReal.ofReal_le_ofReal_iff (by positivity : 0≤‖v‖*(C*‖w‖))).mp
  rw [ofReal_integral_eq_lintegral_ofReal i (.of_forall fun p=>
    mul_nonneg (mul_nonneg ((endpoint v).nn _) (exp_nonneg _)) ((endpoint w).nn _))]
  exact a

end UV.OpticalMoment

end

/-! Below the inverse-square endpoint the occupied potential is infinitesimal in form norm, without restricting its coupling constant. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.NeutralTipPair
def inverse (s r : ℝ) := |r|^(-s)
theorem inverse_nn (s r : ℝ) : 0 ≤ inverse s r := Real.rpow_nonneg (abs_nonneg _) _
theorem inverse_ct (s : ℝ) : ContinuousOn (inverse s) (Ioi 0) := by
  apply continuous_abs.continuousOn.rpow_const
  exact fun r hr => Or.inl (abs_ne_zero.mpr (show 0<r from hr).ne')

def power {s : ℝ} (hs : s<2) : Cost where
  V := inverse s
  nn := inverse_nn _
  measurable := continuous_abs.measurable.pow_const _
  cont := inverse_ct s
  small := by
    have i : IntegrableOn (fun r:ℝ=>r^(-s+1)) (Ioc 0 1) := by
      rw [integrableOn_Ioc_iff_integrableOn_Ioo,intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one]
      linarith
    apply Integrable.congr i
    filter_upwards [radial_in] with r hr
    rw [inverse,abs_of_pos hr.1,Real.rpow_add_one hr.1.ne',mul_comm]

def scale (P : Cost) {c : ℝ} (hc : 0≤c) : Cost where
  V r := c*P.V r
  nn r := mul_nonneg hc (P.nn _)
  measurable := measurable_const.mul P.measurable
  cont := continuousOn_const.mul P.cont
  small := (P.small.const_mul c).congr (.of_forall fun _=>by ring)

def plus (P Q : Cost) : Cost where
  V r := P.V r+Q.V r
  nn r := add_nonneg (P.nn _) (Q.nn _)
  measurable := P.measurable.add Q.measurable
  cont := P.cont.add Q.cont
  small := (P.small.add Q.small).congr (.of_forall fun r=>by simp [mul_add])

def occupy (P : Cost) {T : ℝ} (p : RadialHistory T) := neutralRadialOccupation P.V p

theorem sampled_cont (P : Cost) {T : ℝ} (p : RadialHistory T) :
    ContinuousOn (fun t=>P.V (p.val t)) (Icc 0 T) :=
  P.cont.comp p.val.continuous.continuousOn p.property

theorem occupy_nonneg (P : Cost) {T : ℝ} (ht : 0<T) (p : RadialHistory T) :
    0≤occupy P p := intervalIntegral.integral_nonneg ht.le fun _ _ => P.nn _

theorem occupy_scale (P : Cost) {T c : ℝ} (hc : 0≤c) (p : RadialHistory T) :
    occupy (scale P hc) p=c*occupy P p :=
  intervalIntegral.integral_const_mul c _

theorem occupy_add (P Q : Cost) {T : ℝ} (ht : 0<T) (p : RadialHistory T) :
    occupy (plus P Q) p=occupy P p+occupy Q p :=
  intervalIntegral.integral_add ((sampled_cont P p).intervalIntegrable_of_Icc ht.le)
    ((sampled_cont Q p).intervalIntegrable_of_Icc ht.le)

end UV.OpticalMoment

end

/-! The four optical occupation terms. The determinant exponent controls the anchor, the split and ordinary hop times under both scalar and spinor hypotheses. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.NeutralTipPair

structure Exponents where
  b : ℕ
  slots : b=0 ∨ b=1
  α : ℝ
  γ : ℝ
  ha : 0<α
  hg : 0<γ
  close : γ ≤ α/2
  sub : (3+2*(b:ℝ))*α/2<2

namespace Exponents

variable (E : Exponents)

def detPower := (3+2*(E.b:ℝ))*E.α/2
def plain := (E.b:ℝ)*E.α/2
def anchor := (3+(E.b:ℝ))*E.α/2

theorem powers :
    E.γ<2 ∧ (E.b:ℝ)*E.α<2 ∧ E.anchor≤E.detPower ∧ E.plain≤E.detPower ∧
    0≤E.plain ∧ 0≤E.detPower := by
  have hp : 0≤(E.b:ℝ)*E.α := mul_nonneg (by positivity) E.ha.le
  unfold anchor plain detPower
  have z:=E.sub
  have a:=E.ha
  have g:=E.close
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> linarith

def cost := plus (plus (power (show (0:ℝ)<2 by norm_num)) (power E.sub))
  (plus (power E.powers.2.1) (power E.powers.1))

theorem formula {r : ℝ} (hr : 0<r) :
    E.cost.V r = 1+r^(-E.detPower)+r^(-((E.b:ℝ)*E.α))+r^(-E.γ) := by
  simp only [cost,plus,power,inverse,abs_of_pos hr,neg_zero,rpow_zero,detPower,add_assoc]

theorem dominates {r s : ℝ} (hr : 0<r) (hu : r≤1) (hs : s≤E.detPower) :
    1+r^(-s) ≤ E.cost.V r := by
  rw [formula E hr]
  have a := Real.rpow_le_rpow_of_exponent_ge hr hu (neg_le_neg hs)
  exact (add_le_add le_rfl a).trans
    ((le_add_of_nonneg_right (Real.rpow_nonneg hr.le _)).trans
      (le_add_of_nonneg_right (Real.rpow_nonneg hr.le _)))

theorem optical {r : ℝ} (hr : 0<r) (hu : r≤1) :
    r^(E.α/2)≤r^E.γ := rpow_le_rpow_of_exponent_ge hr hu E.close

def scalar : Exponents := ⟨0,.inl rfl,1,1/2,by norm_num,by norm_num,le_rfl,by norm_num⟩
def spinor : Exponents := ⟨1,.inr rfl,2/3,1/3,by norm_num,by norm_num,by norm_num,by norm_num⟩

end Exponents

end UV.OpticalMoment

end

/-! Uniform estimates for a polynomial times the vacuum exponential, integrated against the same two endpoint vectors as the graph. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.NeutralTipPair
open private UV.OpticalPairVolume.path_occupation_measurable from UV.NeutralTipCellCoulombForm

variable {T : ℝ} (P : Cost)

theorem occupy_m (ht : 0<T) : Measurable (occupy P (T:=T)) :=
  UV.OpticalPairVolume.path_occupation_measurable ht.le P.measurable

theorem poly_bound (n : ℕ) (c : ℝ) {x : ℝ} (hx : 0≤x) :
    (1+x)^n * exp (c*x) ≤ exp (((n:ℝ)+|c|)*x) := by
  have h : 1+x≤exp x := (add_comm 1 x).trans_le (Real.add_one_le_exp x)
  rw [add_mul,exp_add,exp_nat_mul]
  exact mul_le_mul (pow_le_pow_left₀ (by positivity) h n)
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_abs_self _) hx)) (by positivity) (by positivity)

def volumePay (n : ℕ) (c : ℝ) (v w : RadialL2) (p : RadialHistory T) :=
  ratio v (p.val 0) * ((1+occupy P p)^n * exp (c*occupy P p)) * ratio w (p.val T)

theorem ratio_m (v : RadialL2) : Measurable (ratio v) := (endpoint v).m
theorem ratio_nn (v : RadialL2) (r : ℝ) : 0 ≤ ratio v r := (endpoint v).nn _

theorem polynomial_moments (ht : 0<T) (n : ℕ) (c : ℝ) :
    ∃ C>0,∀ v w : RadialL2,
      Integrable (volumePay P n c v w) (neutralContinuousRadialLaw ht) ∧
      (∫ p,volumePay P n c v w p ∂neutralContinuousRadialLaw ht) ≤ ‖v‖*(C*‖w‖) := by
  have pp : 0≤(n:ℝ)+|c| := by positivity
  obtain ⟨C,h,b⟩ := positive_moment (scale P pp) ht
  refine ⟨C,h,fun v w=>?_⟩
  have dom (p : RadialHistory T) : volumePay P n c v w p ≤ markedPath (scale P pp) v w p := by
    unfold markedPath volumePay
    rw [show neutralRadialOccupation (scale P pp).V p=_ from occupy_scale P pp p]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (poly_bound n c (occupy_nonneg P ht p)) (ratio_nn ..)) (ratio_nn ..)
  have nn (p : RadialHistory T) : 0 ≤ volumePay P n c v w p := by
    have a := ratio_nn v (p.val 0)
    have d := ratio_nn w (p.val T)
    have u := occupy_nonneg P ht p
    unfold volumePay
    positivity
  have m : Measurable (volumePay P n c v w (T:=T)) :=
    (((ratio_m v).comp (observe 0)).mul (((measurable_const.add (occupy_m P ht)).pow_const n).mul
      (measurable_const.mul (occupy_m P ht)).exp)).mul ((ratio_m w).comp (observe T))
  obtain ⟨a,z⟩ := b v w
  have i := a.mono' m.aestronglyMeasurable (ae_of_all _ fun p =>
    (Real.norm_of_nonneg (nn p)).trans_le (dom p))
  exact ⟨i,(integral_mono i a dom).trans z⟩

end UV.OpticalMoment

end

/-! The model parameters and the actual path clock. One cubic box is a special case of three positive reciprocal spacings. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.SectorPlane UV.NeutralTipPair UV.MovingChargedDepth

abbrev Site := OrderedHopWinding
abbrev Photon := Site × ℝ
abbrev photonLaw : Measure Photon := Measure.count.prod volume

structure Model where
  E : Exponents
  m : ℝ
  g : ℝ
  T : ℝ
  κ : ℝ
  a : ℝ
  δ : Fin 3→ℝ
  d : ℝ
  hm : 0<m
  ht : 0<T
  hk : 0<κ
  ha : 0<a
  hd : 0<d
  gap : ∀ i,d≤δ i

namespace Model
variable (M : Model)

abbrev Path := RadialHistory M.T
abbrev law := neutralContinuousRadialLaw M.ht
abbrev slab := (volume : Measure ℝ).restrict (Ioc 0 M.T)
def momentum (k : Site) := orderedTorusMomentum M.δ k
def pulse (r : ℝ) := |r|^(M.E.α/2)
def width (r : ℝ) := M.a * |r|^M.E.γ
def aperture (p : M.Path) (t : ℝ) := M.width (p.val t)
def inside (p : M.Path) := ∀ t ∈ Icc (0:ℝ) M.T,p.val t≤1

def demand (p : M.Path) (t : ℝ) := M.E.cost.V (p.val t)
def B (p : M.Path) := occupy M.E.cost p
def size (p : M.Path) := 1+M.B p

theorem B_nonneg (p : M.Path) : 0≤M.B p := occupy_nonneg M.E.cost M.ht p
theorem size_one (p : M.Path) : 1≤M.size p := le_add_of_nonneg_right (M.B_nonneg p)
theorem good : ∀ᵐ p ∂M.law, M.inside p := neutral_continuous_radial_wall M.ht
theorem spacings (i : Fin 3) : 0<M.δ i := M.hd.trans_le (M.gap i)
theorem freq_pos {k : Site} (h : k≠0) : 0<‖M.momentum k‖ :=
  M.hd.trans_le (ordered_torus_gap M.hd M.gap h)

theorem pulse_pos {r : ℝ} (h : 0<r) : 0<M.pulse r :=
  rpow_pos_of_pos (abs_pos.mpr h.ne') _
theorem width_pos {r : ℝ} (h : 0<r) : 0<M.width r :=
  mul_pos M.ha (rpow_pos_of_pos (abs_pos.mpr h.ne') _)
theorem width_nn (r : ℝ) : 0≤M.width r := mul_nonneg M.ha.le (rpow_nonneg (abs_nonneg _) _)
theorem width_meas : Measurable M.width := measurable_const.mul (continuous_abs.measurable.pow_const _)
theorem aperture_m (p : M.Path) : Measurable (M.aperture p) :=
  M.width_meas.comp p.val.continuous.measurable

theorem comparison {r : ℝ} (h : r∈Ioc (0:ℝ) 1) :
    M.a*M.pulse r≤M.width r ∧ M.width r≤M.a ∧ M.pulse r≤1 := by
  unfold width pulse
  rw [abs_of_pos h.1]
  exact ⟨mul_le_mul_of_nonneg_left (M.E.optical h.1 h.2) M.ha.le,
    mul_le_of_le_one_right M.ha.le (rpow_le_one h.1.le h.2 M.E.hg.le),
    rpow_le_one h.1.le h.2 (half_pos M.E.ha).le⟩

theorem demand_int (p : M.Path) : Integrable (M.demand p) M.slab :=
  ((sampled_cont M.E.cost p).integrableOn_Icc).mono_set Ioc_subset_Icc_self
theorem demand_m (p : M.Path) : Measurable (M.demand p) :=
  M.E.cost.measurable.comp p.val.continuous.measurable

theorem demand_total (p : M.Path) :
    (∫⁻ t, ENNReal.ofReal (M.demand p t) ∂M.slab) = ENNReal.ofReal (M.B p) := by
  rw [←ofReal_integral_eq_lintegral_ofReal (M.demand_int p)
    (ae_of_all _ fun _=>M.E.cost.nn _),B,occupy,neutralRadialOccupation,intervalIntegral.integral_of_le M.ht.le]
  rfl

theorem inverse_width {r : ℝ} (p : 0<r) :
    (M.width r)⁻¹≤M.a⁻¹*M.E.cost.V r := by
  rw [width,abs_of_pos p,mul_inv_rev,mul_comm _ (M.a⁻¹),M.E.formula p,rpow_neg p.le M.E.γ]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left
    (add_nonneg (add_nonneg zero_le_one (rpow_nonneg p.le _)) (rpow_nonneg p.le _)))
      (inv_nonneg.mpr M.ha.le)

end Model

end UV.OpticalMoment

end

/-! One common slab budget pays an unsewn vertex, the square at a Fourier end, and the spatial trace at an independent retained hop. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.SectorPlane UV.NeutralTipPair UV.MovingChargedDepth

namespace Model

variable (M : Model)

def loss (r : ℝ) := (M.pulse r)⁻¹^M.E.b
def heat (r : ℝ) (x : Spatial) := exp (-(M.κ/2*M.pulse r^2)*‖x‖^2)
def envelope (r : ℝ) (x : Spatial) := M.loss r*M.heat r x
def symbol (r : ℝ) (x : Spatial) := M.g * ‖x‖^M.E.b * exp (-(M.κ*M.pulse r^2)*‖x‖^2)

theorem pulse_cont : Continuous M.pulse :=
  continuous_abs.rpow_const (p:=M.E.α/2) fun _ => Or.inr (half_pos M.E.ha).le

theorem cost_one {r : ℝ} (h : 0<r) : 1≤M.E.cost.V r := by
  rw [M.E.formula h]
  exact ((le_add_of_nonneg_right (rpow_nonneg h.le _)).trans
    (le_add_of_nonneg_right (rpow_nonneg h.le _))).trans
    (le_add_of_nonneg_right (rpow_nonneg h.le _))

theorem loss_nn (r : ℝ) : 0≤M.loss r :=
  pow_nonneg (inv_nonneg.mpr (rpow_nonneg (abs_nonneg _) _)) _
theorem heat_one (r : ℝ) (x : Spatial) : M.heat r x≤1 :=
  exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (mul_nonneg (half_pos M.hk).le (sq_nonneg _))) (sq_nonneg _))
theorem envelope_nn (r : ℝ) (x : Spatial) : 0≤M.envelope r x :=
  mul_nonneg (M.loss_nn _) (exp_nonneg _)
theorem local_bound (r : ℝ) (x : Spatial) : M.envelope r x≤M.loss r :=
  mul_le_of_le_one_right (M.loss_nn _) (M.heat_one r x)

theorem price_power {r : ℝ} (hr : r∈Ioc (0:ℝ) 1) (n : ℕ)
    (hn : (n:ℝ)*M.E.α/2≤M.E.detPower) :
    (M.pulse r)⁻¹^n≤M.E.cost.V r := by
  have e : (M.pulse r)⁻¹^n=r^(-((n:ℝ)*M.E.α/2)) := by
    rw [pulse,abs_of_pos hr.1,←rpow_neg hr.1.le,←rpow_mul_natCast hr.1.le]
    congr 1
    ring
  rw [e]
  exact (le_add_of_nonneg_left zero_le_one).trans (M.E.dominates hr.1 hr.2 hn)

theorem loss_le {r : ℝ} (hr : r∈Ioc (0:ℝ) 1) : M.loss r≤M.E.cost.V r :=
  M.price_power hr _ M.E.powers.2.2.2.1

theorem loss_square {r : ℝ} (hr : r∈Ioc (0:ℝ) 1) : M.loss r^2≤M.E.cost.V r := by
  rw [loss,←pow_mul]
  apply M.price_power hr
  unfold Exponents.detPower
  push_cast
  linarith [M.E.ha]

theorem loss_trace {r : ℝ} (hr : r∈Ioc (0:ℝ) 1) :
    M.loss r*(M.pulse r)⁻¹^3≤M.E.cost.V r := by
  rw [loss,←pow_add]
  apply M.price_power hr
  push_cast
  rw [add_comm]
  exact M.E.powers.2.2.1

theorem trace_price :
    ∃ C : ℝ,0≤C ∧ ∀ r∈Ioc (0:ℝ) 1,∀ y : Spatial,
      Summable (fun k=>M.envelope r (M.momentum k+y)) ∧
      (∑' k,M.envelope r (M.momentum k+y)) ≤ C*M.E.cost.V r := by
  obtain ⟨C,h,b⟩:=ordered_torus_gaussian_shift M.spacings (half_pos M.hk)
  refine ⟨C,h,?_⟩
  intro r hr y
  have u:=M.pulse_pos hr.1
  obtain ⟨s,p⟩:=b (M.pulse r^2) (sq_pos_of_pos u)
    (pow_le_one₀ u.le (M.comparison hr).2.2) y
  rw [sqrt_sq u.le] at p
  refine ⟨s.mul_left _,?_⟩
  unfold envelope
  rw [tsum_mul_left]
  refine (mul_le_mul_of_nonneg_left p (M.loss_nn r)).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (M.loss_trace hr) h

end Model

end UV.OpticalMoment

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

/-! Exact optical scaling of every unit-direction Wilson derivative. Differentiate at the translated physical momentum before averaging over chord parameters. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.SectorPlane UV.NeutralTipPair UV.MovingChargedDepth

namespace Model
variable (M : Model)
open UV.FixedShell
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def zoomSymbol (F : Spatial→E) (r : ℝ) (x : Spatial) : E :=
  M.loss r • F (M.pulse r • x)

theorem zoom_mark (F : Spatial→E) (h : ContDiff ℝ ∞ F) (r : ℝ) {n : ℕ}
    (u : Directions n) (x : Spatial) :
    mark (M.zoomSymbol F r) u x =
      (M.loss r*M.pulse r^n) • mark F u (M.pulse r • x) := by
  let A := M.pulse r • ContinuousLinearMap.id ℝ Spatial
  have f : ContDiff ℝ n F := h.of_le (by exact_mod_cast le_top)
  have g : ContDiff ℝ n (F ∘ A) := f.comp A.contDiff
  unfold mark
  change iteratedFDeriv ℝ n (M.loss r • (F ∘ A)) x _ = _
  rw [iteratedFDeriv_const_smul_apply g.contDiffAt,ContinuousMultilinearMap.smul_apply,
    A.iteratedFDeriv_comp_right f x le_rfl]
  change M.loss r • (iteratedFDeriv ℝ n F (M.pulse r • x))
    (fun i=>M.pulse r • (u i).val) = _
  rw [ContinuousMultilinearMap.map_smul_univ]
  simp [smul_smul]

theorem zoom_bound (F : Spatial→E) (h : ContDiff ℝ ∞ F) {n : ℕ} {D : ℝ}
    (price : ∀ (u : Directions n) (x : Spatial),‖mark F u x‖ ≤ D*exp (-(M.κ/2*‖x‖^2)))
    (r : ℝ) (u : Directions n) (x : Spatial) :
    ‖mark (M.zoomSymbol F r) u x‖ ≤ D*M.envelope r x*M.pulse r^n := by
  have a : 0≤M.pulse r:=rpow_nonneg (abs_nonneg _) _
  have b:=mul_nonneg (M.loss_nn r) (pow_nonneg a n)
  rw [M.zoom_mark F h,norm_smul,Real.norm_of_nonneg b]
  refine (mul_le_mul_of_nonneg_left (price u (M.pulse r • x)) b).trans_eq ?_
  rw [norm_smul,Real.norm_of_nonneg a,mul_pow,envelope,heat,
    show -(M.κ/2*(M.pulse r^2*‖x‖^2))= -(M.κ/2*M.pulse r^2)*‖x‖^2 by ring]
  ring

def scalarSeed := twoBandSpatialHop M.g (sqrt M.κ)
def spinSeed := vhop M.g M.κ

theorem zero_symbol (hb : M.E.b=0) (r : ℝ) (x : Spatial) :
    M.zoomSymbol M.scalarSeed r x=M.symbol r x := by
  have e : 0≤M.pulse r:=rpow_nonneg (abs_nonneg _) _
  simp only [zoomSymbol,loss,scalarSeed,symbol,hb,pow_zero,one_smul,mul_one,
    twoBandSpatialHop,sq_sqrt M.hk.le,norm_smul,Real.norm_of_nonneg e]
  congr 2
  ring

theorem vector_symbol (hb : M.E.b=1) {r : ℝ} (hr : 0<r) (x : Spatial) :
    M.zoomSymbol M.spinSeed r x =
      (M.g * exp (-(M.κ*M.pulse r^2)*‖x‖^2)) • x := by
  have e:=M.pulse_pos hr
  simp only [zoomSymbol,loss,spinSeed,hb,pow_one,vhop,twoBandSpatialHop,
    sq_sqrt M.hk.le,norm_smul,Real.norm_of_nonneg e.le,smul_smul]
  rw [show -(M.κ*(M.pulse r*‖x‖)^2)= -(M.κ*M.pulse r^2)*‖x‖^2 by ring]
  rw [mul_comm (M.g * exp (-(M.κ*M.pulse r^2)*‖x‖^2)) (M.pulse r),inv_mul_cancel_left₀ e.ne']

theorem scalar_mark (n : ℕ) :
    ∃ D : ℝ,0≤D ∧ ∀ r (u : Directions n) x,
      ‖mark (M.zoomSymbol M.scalarSeed r) u x‖≤D*M.envelope r x*M.pulse r^n := by
  obtain ⟨D,hD,w⟩:=twoBand_gaussian_mark_envelope M.g (sqrt_pos.mpr M.hk) n
  rw [sq_sqrt M.hk.le] at w
  exact ⟨D,hD,M.zoom_bound _ (twoBand_gaussian_hop_smooth _ _) w⟩

theorem spin_mark (n : ℕ) :
    ∃ D : ℝ,0≤D ∧ ∀ r (u : Directions n) x,
      ‖mark (M.zoomSymbol M.spinSeed r) u x‖≤D*M.envelope r x*M.pulse r^n := by
  obtain ⟨D,hD,w⟩:=hop_derivatives M.hk M.g n
  exact ⟨D,hD,M.zoom_bound _ (vhop_smooth _ _)
    (fun u x=>(mark_norm _ u x).trans (w x))⟩

end Model

end UV.OpticalMoment

end

/-! Time-dependent off-diagonal hopping on one polarized pair. Construct the incoming column by a convergent ordered expansion without assuming small hopping. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open Real

set_option maxHeartbeats 1600000

namespace Flow

abbrev Pair := ℂ × ℂ

def drive (m : ℝ) (w : ℂ) : Pair →ₗ[ℂ] Pair where
  toFun z := (-m*z.1+w*z.2,conj w*z.1+m*z.2)
  map_add' x y := by apply Prod.ext <;> simp [mul_add] <;> ring
  map_smul' c x := by
    apply Prod.ext <;> simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul,RingHom.id_apply]; all_goals ring

theorem velocity (m : ℝ) (w : ℂ) (z : Pair) :
    ‖drive m w z‖ ≤ (|m|+‖w‖)*‖z‖ := by
  have a := norm_fst_le z
  have b := norm_snd_le z
  rw [add_mul,Prod.norm_def]
  apply max_le
  · refine (norm_add_le (-((m:ℂ))*z.1) (w*z.2)).trans ?_
    rw [norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs,norm_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left a (abs_nonneg _))
      (mul_le_mul_of_nonneg_left b (norm_nonneg _))
  · refine (norm_add_le (conj w*z.1) ((m:ℂ)*z.2)).trans ?_
    rw [norm_mul,RCLike.norm_conj,norm_mul,Complex.norm_real,Real.norm_eq_abs,add_comm]
    exact add_le_add (mul_le_mul_of_nonneg_left b (abs_nonneg _))
      (mul_le_mul_of_nonneg_left a (norm_nonneg _))

theorem driven {V : ℝ→ℂ} {Z : ℝ→Pair} (m : ℝ) (v : Continuous V) (z : Continuous Z) :
    Continuous (fun s=>drive m (V s) (Z s)) :=
  ((continuous_const.mul z.fst).add (v.mul z.snd)).prodMk
    (((continuous_star.comp v).mul z.fst).add (continuous_const.mul z.snd))

variable (m : ℝ) (V : ℝ→ℂ)

def iter : ℕ→ℝ→Pair
  | 0, _ => (0,1)
  | n+1,t => ∫ s in (0:ℝ)..t,drive m (V s) (iter n s)

theorem iter_ct (v : Continuous V) (n : ℕ) : Continuous (iter m V n) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih =>
    exact intervalIntegral.continuous_primitive (fun a b => (driven m v ih).intervalIntegrable a b) 0

def lump (C : ℝ) (n : ℕ) (t : ℝ) := (C*t)^n/(n.factorial:ℝ)

theorem next_lump (C : ℝ) (n : ℕ) (t : ℝ) :
    (∫ s in (0:ℝ)..t,C*lump C n s)=lump C (n+1) t := by
  simp only [lump,mul_pow]
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_div,
    intervalIntegral.integral_const_mul,integral_pow,zero_pow (Nat.succ_ne_zero n),sub_zero,
    Nat.factorial_succ]
  push_cast
  rw [div_mul_eq_div_div]
  ring

end Flow

end UV.OpticalMoment

end

/-! Factorial control on every bounded time interval, also for the reversed and complex-phase hopping. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open Real

set_option maxHeartbeats 1600000

namespace Flow

variable {m C R t : ℝ} {V : ℝ→ℂ}

theorem majorant_step {F : ℝ→Pair} {n : ℕ}
    (bound : ∀ s, |s|≤R → ‖F s‖≤C*lump C n |s|) (ht : |t|≤R) :
    ‖∫ s in (0:ℝ)..t,F s‖ ≤ lump C (n+1) |t| := by
  rw [←next_lump]
  have i : IntervalIntegrable (fun s=>C*lump C n s) volume 0 |t| :=
    (show Continuous (fun s=>C*lump C n s) from by unfold lump; fun_prop).intervalIntegrable _ _
  rcases le_total 0 t with p|p
  · rw [abs_of_nonneg p] at i ht ⊢
    refine intervalIntegral.norm_integral_le_of_norm_le p ?_ i
    exact ae_of_all _ fun s hs=>by
      have h := abs_of_pos hs.1
      simpa only [h] using bound s (h.trans_le (hs.2.trans ht))
  · have e : (∫ s in (0:ℝ)..t,F s) = -(∫ s in (0:ℝ)..|t|,F (-s)) := by
      rw [intervalIntegral.integral_comp_neg,abs_of_nonpos p,neg_neg,neg_zero,
        intervalIntegral.integral_symm]
    rw [e,norm_neg]
    refine intervalIntegral.norm_integral_le_of_norm_le (abs_nonneg _) ?_ i
    exact ae_of_all _ fun s hs=>by
      have h : |-s|=s := (abs_neg _).trans (abs_of_pos hs.1)
      simpa only [h] using bound (-s) (h.trans_le (hs.2.trans ht))

theorem iter_bound (hc : 0≤C) (b : ∀ s,|s|≤R → |m|+‖V s‖≤C) (n : ℕ) :
    ∀ t,|t|≤R → ‖iter m V n t‖ ≤ lump C n |t| := by
  induction n with
  | zero =>
    intro t _
    simp [iter,lump,Prod.norm_def]
  | succ n ih =>
    intro t ht
    rw [iter]
    refine majorant_step (fun s hs=>?_) ht
    exact (velocity ..).trans (mul_le_mul (b s hs) (ih s hs) (norm_nonneg _) hc)

theorem iter_disk (hc : 0≤C) (b : ∀ s,|s|≤R → |m|+‖V s‖≤C) (n : ℕ)
    (ht : |t|≤R) : ‖iter m V n t‖ ≤ lump C n R := by
  apply (iter_bound hc b n t ht).trans
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_left ht hc) _) (by positivity)

theorem disk_bound (m : ℝ) (v : Continuous V) (R : ℝ) :
    ∃ C : ℝ,0≤C ∧ ∀ s,|s|≤R → |m|+‖V s‖≤C := by
  obtain ⟨B,h⟩ := (isCompact_Icc (a:=-R) (b:=R)).exists_bound_of_continuousOn v.continuousOn
  exact ⟨|m|+|B|,by positivity,fun s hs =>
    add_le_add le_rfl ((h s (abs_le.mp hs)).trans (le_abs_self _))⟩

def series (m : ℝ) (V : ℝ→ℂ) (t : ℝ) := ∑' n,iter m V n t

theorem series_sum (m : ℝ) (v : Continuous V) (t : ℝ) :
    HasSum (fun n=>iter m V n t) (series m V t) := by
  obtain ⟨C,h,b⟩ := disk_bound m v |t|
  exact ((Real.summable_pow_div_factorial (C*|t|)).of_norm_bounded
    (fun n=>iter_disk h b n le_rfl)).hasSum

theorem series_ct (m : ℝ) (v : Continuous V) : Continuous (series m V) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  obtain ⟨C,h,b⟩ := disk_bound m v (|t|+1)
  have a : ContinuousOn (series m V) (Icc (-(|t|+1)) (|t|+1)) :=
    continuousOn_tsum (fun n=>(iter_ct m V v n).continuousOn)
      (Real.summable_pow_div_factorial (C*(|t|+1)))
      (fun n _ hs=>iter_disk h b n (abs_le.mpr hs))
  exact a.continuousAt (Icc_mem_nhds (by linarith [neg_abs_le t]) (by linarith [le_abs_self t]))

end Flow

end UV.OpticalMoment

end

/-! The incoming transfer solves the exact carrier equation with the occupied onsite initial condition. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open Real

set_option maxHeartbeats 1600000

namespace Flow

variable (m : ℝ) {V : ℝ→ℂ}

theorem series_fixed (v : Continuous V) (t : ℝ) :
    series m V t = ((0,1):Pair) + ∫ s in (0:ℝ)..t,drive m (V s) (series m V s) := by
  obtain ⟨C,h,b⟩ := disk_bound m v |t|
  have a : ∀ s∈uIoc 0 t,|s|≤|t| := by
    intro s hs
    rcases le_total 0 t with p|p
    · rw [uIoc_of_le p] at hs
      rw [abs_of_nonneg p,abs_of_pos hs.1]
      exact hs.2
    · rw [uIoc_of_ge p] at hs
      rw [abs_of_nonpos hs.2,abs_of_nonpos p]
      exact neg_le_neg hs.1.le
  let f (n : ℕ) (s : ℝ) := drive m (V s) (iter m V n s)
  have lim : HasSum (fun n => iter m V (n+1) t)
      (∫ s in (0:ℝ)..t,drive m (V s) (series m V s)) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence
      (F:=f) (f:=fun s=>drive m (V s) (series m V s))
      (fun n _=>C*lump C n |t|) (fun n=>(driven m v (iter_ct m V v n)).aestronglyMeasurable)
      (fun n=>ae_of_all _ fun s hs=>?_) (ae_of_all _ fun s _=>?_) intervalIntegrable_const
      (ae_of_all _ fun s _=>?_)
    · exact (velocity ..).trans (mul_le_mul (b s (a s hs)) (iter_disk h b n (a s hs)) (norm_nonneg _) h)
    · exact (Real.summable_pow_div_factorial (C*|t|)).mul_left C
    · exact (series_sum m v s).mapL (drive m (V s)).toContinuousLinearMap
  have hsum := (series_sum m v t).summable
  rw [series,hsum.tsum_eq_zero_add,lim.tsum_eq]
  rfl

theorem series_zero (v : Continuous V) : series m V 0=(0,1) := by
  rw [series_fixed m v,intervalIntegral.integral_same,add_zero]

theorem series_deriv (v : Continuous V) (t : ℝ) :
    HasDerivAt (series m V) (drive m (V t) (series m V t)) t := by
  have h := driven m v (series_ct m v)
  have g := intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable 0 t)
    h.stronglyMeasurable.stronglyMeasurableAtFilter h.continuousAt
  have e : series m V = fun u=> ((0,1):Pair) + ∫ s in (0:ℝ)..u,drive m (V s) (series m V s) :=
    funext (series_fixed m v)
  exact (g.const_add ((0,1):Pair)).congr_of_eventuallyEq (.of_forall fun s=>congrFun e s)

def x (V : ℝ→ℂ) (t : ℝ) := (series m V t).1
def y (V : ℝ→ℂ) (t : ℝ) := (series m V t).2

theorem x_zero (v : Continuous V) : x m V 0=0 := by rw [x,series_zero m v]
theorem y_zero (v : Continuous V) : y m V 0=1 := by rw [y,series_zero m v]

theorem dx (v : Continuous V) (t : ℝ) :
    HasDerivAt (x m V) (-m*x m V t+V t*y m V t) t :=
  (ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt t (series_deriv m v t)

theorem dy (v : Continuous V) (t : ℝ) :
    HasDerivAt (y m V) (conj (V t)*x m V t+m*y m V t) t :=
  (ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt t (series_deriv m v t)

end Flow

end UV.OpticalMoment

end

/-! The indefinite onsite flux is strictly positive along every incoming column, even with a varying angular character. Removing the free onsite exponential still leaves a positive lower bound. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open Real

set_option maxHeartbeats 1600000

namespace Flow

variable {m : ℝ} {V : ℝ→ℂ}

def flux (m : ℝ) (V : ℝ→ℂ) (t : ℝ) := ‖y m V t‖^2-‖x m V t‖^2
def mass (m : ℝ) (V : ℝ→ℂ) (t : ℝ) := ‖y m V t‖^2+‖x m V t‖^2
def off (m : ℝ) (V : ℝ→ℂ) (t : ℝ) := (V t*y m V t*conj (x m V t)).re

theorem sq_derivative {f : ℝ→ℂ} {z : ℂ} {t : ℝ} (h : HasDerivAt f z t) :
    HasDerivAt (fun s=>‖f s‖^2) (2*(z*conj (f t)).re) t := by
  have a := h.norm_sq
  change HasDerivAt _ (2*⟪f t,z⟫_ℝ) t at a
  exact a

theorem dx2 (m : ℝ) (v : Continuous V) (t : ℝ) :
    HasDerivAt (fun s=>‖x m V s‖^2)
      (2*(-m*‖x m V t‖^2 + off m V t)) t := by
  convert sq_derivative (dx m v t) using 1
  simp only [off,Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.add_im,Complex.mul_re,
    Complex.mul_im,Complex.neg_re,Complex.neg_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.conj_re,Complex.conj_im]
  ring

theorem dy2 (m : ℝ) (v : Continuous V) (t : ℝ) :
    HasDerivAt (fun s=>‖y m V s‖^2)
      (2*(m*‖y m V t‖^2 + off m V t)) t := by
  convert sq_derivative (dy m v t) using 1
  simp only [off,Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.add_im,Complex.mul_re,
    Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.conj_re,Complex.conj_im]
  ring

theorem dflux (m : ℝ) (v : Continuous V) (t : ℝ) :
    HasDerivAt (flux m V) (2*m*mass m V t) t := by
  convert (dy2 m v t).sub (dx2 m v t) using 1
  unfold mass
  ring

theorem dmass (m : ℝ) (v : Continuous V) (t : ℝ) :
    HasDerivAt (mass m V) (2*m*flux m V t+4*off m V t) t := by
  convert (dy2 m v t).add (dx2 m v t) using 1
  unfold flux
  ring

theorem flux_mono (hm : 0<m) (v : Continuous V) : Monotone (flux m V) :=
  monotone_of_hasDerivAt_nonneg (dflux m v) fun t =>
    mul_nonneg (by positivity) (add_nonneg (sq_nonneg _) (sq_nonneg _))

theorem flux_one (hm : 0<m) (v : Continuous V) {t : ℝ} (ht : 0≤t) :
    1≤flux m V t := by
  have a := flux_mono hm v ht
  simpa only [show flux m V 0=1 by simp [flux,x_zero m v,y_zero m v]] using a

theorem separation (hm : 0<m) (v : Continuous V) {t : ℝ} (ht : 0≤t) :
    ‖x m V t‖<‖y m V t‖ := by
  have a:=flux_one hm v ht
  unfold flux at a
  nlinarith only [a,norm_nonneg (x m V t),norm_nonneg (y m V t)]

theorem flux_grows (hm : 0<m) (v : Continuous V) :
    Monotone (fun t=>exp (-(2*m*t))*flux m V t) := by
  apply monotone_of_hasDerivAt_nonneg (fun t=>
    ((((hasDerivAt_id' t).const_mul (2*m)).neg).exp).mul (dflux m v t))
  intro t
  change 0 ≤ exp (-(2*m*t)) * (-(2*m*1)) * flux m V t +
    exp (-(2*m*t)) * (2*m*mass m V t)
  unfold flux mass
  nlinarith only [mul_nonneg (mul_nonneg (exp_nonneg (-(2*m*t))) hm.le) (sq_nonneg ‖x m V t‖)]

theorem normalized_lower (hm : 0<m) (v : Continuous V) {t : ℝ} (ht : 0≤t) :
    1 ≤ exp (-(m*t))*‖y m V t‖ := by
  have a := flux_grows hm v ht
  have e : flux m V 0=1 := by simp [flux,x_zero m v,y_zero m v]
  dsimp only at a
  rw [e,mul_zero,neg_zero,exp_zero,mul_one] at a
  have z : 1≤(exp (-(m*t))*‖y m V t‖)^2 := by
    rw [mul_pow,sq (exp _),←exp_add,show -(m*t)+ -(m*t)=-(2*m*t) by ring]
    exact a.trans (mul_le_mul_of_nonneg_left (sub_le_self _ (sq_nonneg _)) (exp_nonneg _))
  nlinarith only [z,mul_nonneg (exp_nonneg (-(m*t))) (norm_nonneg (y m V t))]

end Flow

end UV.OpticalMoment

end

/-! Control the cone aperture by the time integral of the squared hopping. In particular there is no path minimum in this estimate. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open Real

set_option maxHeartbeats 1600000

namespace Flow

variable {V : ℝ→ℂ} {m t : ℝ}

theorem flow_quant {f : ℝ→ℝ} (h : ∀ t,0≤t → ∃ a≤0,HasDerivAt f a t) :
    AntitoneOn f (Ici 0) := by
  have u (t : ℝ) (p : t∈Ici (0:ℝ)) : DifferentiableAt ℝ f t ∧ deriv f t ≤ 0 := by
    obtain ⟨a,ha,hd⟩ := h t p
    exact ⟨hd.differentiableAt,hd.deriv.trans_le ha⟩
  exact antitoneOn_of_deriv_nonpos (convex_Ici _) (fun t ht=>(u t ht).1.continuousAt.continuousWithinAt)
    (fun t ht=>(u t (interior_subset ht)).1.differentiableWithinAt)
    (fun t ht=>(u t (interior_subset ht)).2)

def accum (V : ℝ→ℂ) (t : ℝ) := ∫ s in (0:ℝ)..t,‖V s‖^2

theorem accum_d (v : Continuous V) (t : ℝ) : HasDerivAt (accum V) (‖V t‖^2) t :=
  intervalIntegral.integral_hasDerivAt_right ((v.norm.pow 2).intervalIntegrable 0 t)
    (v.norm.pow 2).stronglyMeasurable.stronglyMeasurableAtFilter (v.norm.pow 2).continuousAt

theorem accum_mono (v : Continuous V) : Monotone (accum V) :=
  monotone_of_hasDerivAt_nonneg (accum_d v) fun _ => sq_nonneg _

theorem accum_nn (V : ℝ→ℂ) (ht : 0≤t) : 0≤accum V t :=
  intervalIntegral.integral_nonneg ht fun _ _ => sq_nonneg _

theorem off_le (m : ℝ) (V : ℝ→ℂ) (t : ℝ) :
    off m V t ≤ ‖V t‖*‖y m V t‖*‖x m V t‖ := by
  unfold off
  exact (Complex.re_le_norm _).trans_eq (by rw [norm_mul,norm_mul,Complex.norm_conj])

theorem quotient_slope {a b u c j : ℝ} (hm : 0<m) (hj : 0<j) (e : j=b^2-a^2)
    (hc : c≤u*b*a) :
    4*m * ((2*(-m*a^2+c)*j - a^2*(2*m*(b^2+a^2)))/j^2) - u^2 ≤ 0 := by
  rw [sub_nonpos,←mul_div_assoc,div_le_iff₀ (sq_pos_of_pos hj)]
  have h := mul_le_mul_of_nonneg_right hc (show 0≤8*m*j by positivity)
  have k := sq_nonneg (4*m*a*b-u*j)
  nlinarith only [h,k,congrArg (fun z=>8*m^2*a^2*z) e]

theorem aperture (hm : 0<m) (v : Continuous V) (ht : 0≤t) :
    4*m*(‖x m V t‖^2/flux m V t) ≤ accum V t := by
  let f (s : ℝ) := 4*m*(‖x m V s‖^2/flux m V s)-accum V s
  have h : AntitoneOn f (Ici 0) := by
    apply flow_quant
    intro s hs
    have j := zero_lt_one.trans_le (flux_one hm v hs)
    refine ⟨_,?_,(((dx2 m v s).div (dflux m v s) j.ne').const_mul (4*m)).sub (accum_d v s)⟩
    exact quotient_slope hm j rfl (off_le ..)
  have a := h (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht) ht
  have z : f 0=0 := by simp [f,x_zero m v,accum]
  exact sub_nonpos.mp (a.trans_eq z)

def expense (m : ℝ) (V : ℝ→ℂ) (t : ℝ) := 1+accum V t/(4*m)

theorem expense_pos (hm : 0<m) (V : ℝ→ℂ) (ht : 0≤t) : 0<expense m V t := by
  have p:=accum_nn V ht
  unfold expense
  positivity

theorem y_budget (hm : 0<m) (v : Continuous V) (ht : 0≤t) :
    ‖y m V t‖^2≤expense m V t*flux m V t := by
  have p:=zero_lt_one.trans_le (flux_one hm v ht)
  have a:=aperture hm v ht
  rw [←mul_div_assoc,div_le_iff₀ p] at a
  rw [expense,add_mul,one_mul]
  have b : ‖y m V t‖^2=flux m V t+‖x m V t‖^2 := by simp [flux]
  rw [b,add_le_add_iff_left,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  exact (mul_comm ..).trans_le a

end Flow

end UV.OpticalMoment

end

/-! Backward column from the empty onsite boundary. The sewing determinant is constant, including at coincident visits. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open Real

set_option maxHeartbeats 1600000

namespace Flow

variable {m T t : ℝ} {V : ℝ→ℂ}

def turn (T : ℝ) (V : ℝ→ℂ) (s : ℝ) := conj (V (T-s))

theorem turn_ct (T : ℝ) (v : Continuous V) : Continuous (turn T V) :=
  continuous_star.comp (v.comp (continuous_const.sub continuous_id))

def a (m T : ℝ) (V : ℝ→ℂ) (s : ℝ) := x m (turn T V) (T-s)
def b (m T : ℝ) (V : ℝ→ℂ) (s : ℝ) := y m (turn T V) (T-s)

theorem da (m T : ℝ) (v : Continuous V) (s : ℝ) :
    HasDerivAt (a m T V) (m*a m T V s-conj (V s)*b m T V s) s := by
  have h := (dx m (turn_ct T v) (T-s)).scomp s ((hasDerivAt_id' s).const_sub T)
  change HasDerivAt (a m T V)
    ((-(1:ℝ)) • (-(m:ℂ)*a m T V s+turn T V (T-s)*b m T V s)) s at h
  have e : turn T V (T-s)=conj (V s) := by rw [turn,sub_sub_cancel]
  rw [e,neg_one_smul,neg_add,neg_mul,neg_neg,←sub_eq_add_neg] at h
  exact h

theorem db (m T : ℝ) (v : Continuous V) (s : ℝ) :
    HasDerivAt (b m T V) (-V s*a m T V s-m*b m T V s) s := by
  have h := (dy m (turn_ct T v) (T-s)).scomp s ((hasDerivAt_id' s).const_sub T)
  change HasDerivAt (b m T V)
    ((-(1:ℝ)) • (conj (turn T V (T-s))*a m T V s+(m:ℂ)*b m T V s)) s at h
  have e : conj (turn T V (T-s))=V s := by rw [turn,sub_sub_cancel,starRingEnd_self_apply]
  rw [e,neg_one_smul,neg_add,←neg_mul,←sub_eq_add_neg] at h
  exact h

def wronskian (m T : ℝ) (V : ℝ→ℂ) (s : ℝ) :=
  x m V s*a m T V s+y m V s*b m T V s

theorem dw (m T : ℝ) (v : Continuous V) (s : ℝ) :
    HasDerivAt (wronskian m T V) 0 s := by
  convert ((dx m v s).mul (da m T v s)).add ((dy m v s).mul (db m T v s)) using 1
  ring

theorem constant_w (m T : ℝ) (v : Continuous V) (s : ℝ) :
    wronskian m T V s=y m V T := by
  have e : wronskian m T V s=wronskian m T V T :=
    is_const_of_deriv_eq_zero (fun u=>(dw m T v u).differentiableAt)
      (fun u=>(dw m T v u).deriv) s T
  rw [e,wronskian,a,b,sub_self,x_zero _ (turn_ct T v),y_zero _ (turn_ct T v),
    mul_zero,mul_one,zero_add]

theorem W_ne (hm : 0<m) (v : Continuous V) (hT : 0≤T) :
    y m V T ≠ 0 := norm_pos_iff.mp ((norm_nonneg _).trans_lt (separation hm v hT))

theorem cost_turn (T : ℝ) (V : ℝ→ℂ) : accum (turn T V) T=accum V T := by
  simp only [accum,turn,Complex.norm_conj]
  rw [intervalIntegral.integral_comp_sub_left (fun s=>‖V s‖^2),sub_self,sub_zero]

end Flow

end UV.OpticalMoment

end

/-! The time-inverted and forward columns keep one incoming normalization. Their Wronskian pays for the product of the two fluxes at any ordered pair of times. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open Real

set_option maxHeartbeats 1600000

namespace Flow

variable {m T t s : ℝ} {V : ℝ→ℂ}

theorem cone_product {x y a b : ℂ} (h : ‖x‖≤‖y‖) (k : ‖a‖≤‖b‖) :
    (‖y‖^2-‖x‖^2)*(‖b‖^2-‖a‖^2) ≤ ‖x*a+y*b‖^2 := by
  have n:=sub_nonneg.mpr (mul_le_mul h k (norm_nonneg _) (norm_nonneg _))
  have p : ‖y‖*‖b‖-‖x‖*‖a‖ ≤ ‖x*a+y*b‖ := by
    have u:=norm_sub_norm_le (y*b) (-(x*a))
    rw [norm_neg,sub_neg_eq_add,norm_mul,norm_mul,add_comm] at u
    exact u
  refine le_trans ?_ (pow_le_pow_left₀ n p 2)
  nlinarith only [sq_nonneg (‖x‖*‖b‖-‖y‖*‖a‖)]

theorem separate_flux (hm : 0<m) (v : Continuous V) (hs : 0≤s) (hst : s≤t) (ht : t≤T) :
    flux m V s*flux m (turn T V) (T-t)≤‖y m V T‖^2 := by
  have w:=turn_ct T v
  have e:=flux_mono hm v hst
  have u:=zero_lt_one.trans_le (flux_one hm w (sub_nonneg.mpr ht))
  have h:=separation hm v (hs.trans hst)
  have k:=separation hm w (sub_nonneg.mpr ht)
  rw [←constant_w m T v t]
  exact (mul_le_mul_of_nonneg_right e u.le).trans (cone_product h.le k.le)

theorem incoming_cap (hm : 0<m) (v : Continuous V) (hs : 0≤s) (ht : s≤T) :
    ‖y m V s‖^2≤expense m V T*flux m V s :=
  (y_budget hm v hs).trans (mul_le_mul_of_nonneg_right
    (add_le_add le_rfl (div_le_div_of_nonneg_right (accum_mono v ht) (by positivity)))
    (zero_le_one.trans (flux_one hm v hs)))

theorem outgoing_cap (hm : 0<m) (v : Continuous V) (hs : 0≤s) (ht : s≤T) :
    ‖b m T V s‖^2≤expense m V T*flux m (turn T V) (T-s) := by
  have h := incoming_cap hm (turn_ct T v) (sub_nonneg.mpr ht) (sub_le_self T hs)
  rw [expense,cost_turn] at h
  exact h

theorem entry_limit (hm : 0<m) (v : Continuous V) (hs : 0≤s) (hst : s≤t) (ht : t≤T) :
    ‖y m V s‖ * ‖b m T V t‖ / ‖y m V T‖ ≤ expense m V T := by
  have hT := (hs.trans hst).trans ht
  have p := expense_pos hm V hT
  have h := incoming_cap hm v hs (hst.trans ht)
  have k := outgoing_cap hm v (hs.trans hst) ht
  rw [div_le_iff₀ (norm_pos_iff.mpr (W_ne hm v hT))]
  have a : (‖y m V s‖ * ‖b m T V t‖)^2 ≤ (expense m V T * ‖y m V T‖)^2 := by
    rw [mul_pow,mul_pow]
    refine (mul_le_mul h k (sq_nonneg _) ((sq_nonneg _).trans h)).trans ?_
    rw [mul_mul_mul_comm,←sq]
    exact mul_le_mul_of_nonneg_left (separate_flux hm v hs hst ht) (sq_nonneg _)
  exact le_of_sq_le_sq a (by positivity)

end Flow

end UV.OpticalMoment

end

/-! The two one-sided Green values implement the onsite reference, with the upper slot propagated from the left and the lower slot from the right. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open Real

set_option maxHeartbeats 1600000

namespace Flow

variable (m T : ℝ) (V : ℝ→ℂ)

def incoming (i : Bool) (s : ℝ) := if i then y m V s else x m V s
def outgoing (i : Bool) (s : ℝ) := if i then -a m T V s else b m T V s
def incomingDual (j : Bool) (s : ℝ) := if j then -x m V s else y m V s
def outgoingDual (j : Bool) (s : ℝ) := if j then b m T V s else a m T V s

def past (i j : Bool) (t s : ℝ) := -incoming m V i t * outgoingDual m T V j s / y m V T
def future (i j : Bool) (t s : ℝ) := outgoing m T V i t * incomingDual m V j s / y m V T

def green (i j : Bool) (t s : ℝ) :=
  if s≤t then future m T V i j t s else past m T V i j t s

variable {m T V} {s t : ℝ}

theorem jump (hm : 0<m) (v : Continuous V) (hT : 0≤T) (i j : Bool) (t : ℝ) :
    future m T V i j t t - past m T V i j t t = if i=j then 1 else 0 := by
  unfold future past
  rw [←sub_div,div_eq_iff (W_ne hm v hT)]
  have w := constant_w m T v t
  unfold wronskian at w
  cases i <;> cases j <;>
    simp [outgoing,incoming,outgoingDual,incomingDual,←w] <;> ring

theorem boundary (m T : ℝ) (v : Continuous V) (j : Bool) (s : ℝ) :
    past m T V false j 0 s=0 ∧ future m T V true j T s=0 := by
  simp [past,future,incoming,outgoing,a,x_zero _ v,x_zero _ (turn_ct T v)]

theorem point_bound (hm : 0<m) (v : Continuous V) (hs : s∈Icc (0:ℝ) T)
    (ht : t∈Icc (0:ℝ) T) (i j : Bool) :
    ‖green m T V i j t s‖≤expense m V T := by
  have in1 (z : ℝ) (p : 0≤z) : ‖incoming m V i z‖≤‖y m V z‖ := by
    cases i
    · exact (separation hm v p).le
    · exact le_rfl
  have in2 (z : ℝ) (p : 0≤z) : ‖incomingDual m V j z‖≤‖y m V z‖ := by
    cases j
    · exact le_rfl
    · simpa [incomingDual] using (separation hm v p).le
  have out1 (z : ℝ) (p : z≤T) : ‖outgoing m T V i z‖≤‖b m T V z‖ := by
    cases i
    · exact le_rfl
    · simpa [outgoing,a,b] using (separation hm (turn_ct T v) (sub_nonneg.mpr p)).le
  have out2 (z : ℝ) (p : z≤T) : ‖outgoingDual m T V j z‖≤‖b m T V z‖ := by
    cases j
    · exact (separation hm (turn_ct T v) (sub_nonneg.mpr p)).le
    · exact le_rfl
  unfold green
  split
  next h =>
    rw [future,norm_div,norm_mul,mul_comm]
    exact (div_le_div_of_nonneg_right
      (mul_le_mul (in2 _ hs.1) (out1 _ ht.2) (norm_nonneg _) (norm_nonneg _))
      (norm_nonneg _)).trans (entry_limit hm v hs.1 h ht.2)
  next h =>
    rw [past,norm_div,norm_mul,norm_neg]
    exact (div_le_div_of_nonneg_right
      (mul_le_mul (in1 _ ht.1) (out2 _ hs.2) (norm_nonneg _) (norm_nonneg _))
      (norm_nonneg _)).trans (entry_limit hm v ht.1 (le_of_not_ge h) hs.2)

end Flow

end UV.OpticalMoment

end

/-! Joint path, momentum and time measurability for the exact columns. This argument integrates only deterministic ordered times. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open Real

set_option maxHeartbeats 1600000

namespace Flow

variable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

theorem moving_window {u v : Ω→ℝ} {F : Ω→ℝ→E}
    (hu : Measurable u) (hv : Measurable v) (h : Measurable (Function.uncurry F)) :
    Measurable (fun q => ∫ t in Ioc (u q) (v q),F q t) := by
  let S := {z : Ω × ℝ | z.2∈Ioc (u z.1) (v z.1)}
  have m : MeasurableSet S :=
    (measurableSet_lt (hu.comp measurable_fst) measurable_snd).inter
      (measurableSet_le measurable_snd (hv.comp measurable_fst))
  have a := (h.indicator m).stronglyMeasurable.integral_prod_right' (ν:=volume)
  convert a.measurable using 1
  funext q
  rw [←integral_indicator measurableSet_Ioc]
  apply integral_congr_ae
  exact ae_of_all _ fun t => by simp [Set.indicator,S]

theorem moving_integral {u v : Ω→ℝ} {F : Ω→ℝ→E}
    (hu : Measurable u) (hv : Measurable v) (h : Measurable (Function.uncurry F)) :
    Measurable (fun q => ∫ t in u q..v q,F q t) :=
  (moving_window hu hv h).sub (moving_window hv hu h)

variable {V : Ω→ℝ→ℂ} (m : ℝ)
theorem iter_m (mV : Measurable (Function.uncurry V)) (n : ℕ) :
    Measurable (fun z : Ω × ℝ=>iter m (V z.1) n z.2) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    let j : (Ω × ℝ) × ℝ → Ω × ℝ := fun z=>(z.1.1,z.2)
    have h : Measurable j := measurable_fst.fst.prodMk measurable_snd
    have b : Measurable (fun z : (Ω × ℝ) × ℝ =>
        drive m (V z.1.1 z.2) (iter m (V z.1.1) n z.2)) :=
      ((measurable_const.mul (ih.comp h).fst).add ((mV.comp h).mul (ih.comp h).snd)).prodMk
        (((continuous_star.measurable.comp (mV.comp h)).mul (ih.comp h).fst).add
          (measurable_const.mul (ih.comp h).snd))
    simp only [iter]
    exact moving_integral (Ω:=Ω × ℝ) (E:=Pair) (v:=Prod.snd) (u:=fun _=>0) (F:=fun z t=>
      drive m (V z.1 t) (iter m (V z.1) n t)) measurable_const measurable_snd b

theorem series_m (mV : Measurable (Function.uncurry V)) (c : ∀ q,Continuous (V q)) :
    Measurable (fun z : Ω × ℝ=>series m (V z.1) z.2) :=
  measurable_of_tendsto_metrizable' (atTop : Filter (Finset ℕ))
    (fun s => Finset.measurable_sum s (fun n _ => iter_m m mV n))
    (tendsto_pi_nhds.mpr fun z => series_sum m (c z.1) z.2)

end Flow

end UV.OpticalMoment

end

/-! The causal branch, coincident branch, and both propagating columns are measurable jointly in a varying potential and both vertex times. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open Real

set_option maxHeartbeats 1600000

namespace Flow

variable {Ω : Type*} [MeasurableSpace Ω] (m T : ℝ)
    {V : Ω→ℝ→ℂ} {s t : Ω→ℝ}

theorem turn_m (v : Measurable (Function.uncurry V)) :
    Measurable (fun z : Ω × ℝ=>turn T (V z.1) z.2) :=
  continuous_star.measurable.comp (v.comp
    (measurable_fst.prodMk (measurable_const.sub measurable_snd)))

theorem x_m (v : Measurable (Function.uncurry V)) (h : ∀ a,Continuous (V a))
    (hs : Measurable s) : Measurable (fun a=>x m (V a) (s a)) :=
  ((series_m m v h).comp (measurable_id.prodMk hs)).fst

theorem y_m (v : Measurable (Function.uncurry V)) (h : ∀ a,Continuous (V a))
    (hs : Measurable s) : Measurable (fun a=>y m (V a) (s a)) :=
  ((series_m m v h).comp (measurable_id.prodMk hs)).snd

theorem in_m (v : Measurable (Function.uncurry V)) (h : ∀ a,Continuous (V a))
    (hs : Measurable s) (i : Bool) :
    Measurable (fun a=>incoming m (V a) i (s a)) ∧
    Measurable (fun a=>incomingDual m (V a) i (s a)) := by
  cases i
  · exact ⟨x_m m v h hs,y_m m v h hs⟩
  · exact ⟨y_m m v h hs,(x_m m v h hs).neg⟩

theorem out_m (v : Measurable (Function.uncurry V)) (h : ∀ a,Continuous (V a))
    (hs : Measurable s) (i : Bool) :
    Measurable (fun a=>outgoing m T (V a) i (s a)) ∧
    Measurable (fun a=>outgoingDual m T (V a) i (s a)) := by
  have f:=x_m m (V:=fun a=>turn T (V a)) (turn_m T v)
    (fun a=>turn_ct T (h a)) (show Measurable (fun a=>T-s a) from measurable_const.sub hs)
  have g:=y_m m (V:=fun a=>turn T (V a)) (turn_m T v)
    (fun a=>turn_ct T (h a)) (show Measurable (fun a=>T-s a) from measurable_const.sub hs)
  cases i
  · exact ⟨g,f⟩
  · exact ⟨f.neg,g⟩

theorem green_m (v : Measurable (Function.uncurry V)) (h : ∀ a,Continuous (V a))
    (hs : Measurable s) (ht : Measurable t) (i j : Bool) :
    Measurable (fun a=>green m T (V a) i j (t a) (s a)) := by
  have d:=y_m m v h (s:=fun _=>T) measurable_const
  exact Measurable.ite (measurableSet_le hs ht)
    (((out_m m T v h ht i).1.mul (in_m m v h hs j).2).div d)
    (((in_m m v h ht i).1.neg.mul (out_m m T v h hs j).2).div d)

end Flow

end UV.OpticalMoment

end

/-! The actual scalar or first-derivative hop. A unit complex phase may depend on the whole time history. The square pays precisely the split-end power. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.SectorPlane UV.NeutralTipPair UV.MovingChargedDepth

open private UV.OpticalPairVolume.scaled_envelope from UV.OpticalVolumeFull

namespace Model
variable (M : Model)

theorem symbol_bound :
    ∃ L : ℝ,0≤L ∧ ∀ r>0,∀ x : Spatial, |M.symbol r x|≤L*M.envelope r x := by
  obtain ⟨D,hD,b⟩:=UV.OpticalPairVolume.scaled_envelope M.hk M.E.b
  refine ⟨|M.g| * D,mul_nonneg (abs_nonneg _) hD,?_⟩
  intro r hr x
  have h:=M.pulse_pos hr
  have g:=b (M.pulse r*‖x‖) (mul_nonneg h.le (norm_nonneg _))
  have E : (M.pulse r)⁻¹^M.E.b*(M.pulse r*‖x‖)^M.E.b = ‖x‖^M.E.b := by
    rw [←mul_pow,inv_mul_cancel_left₀ h.ne']
  have J:=mul_le_mul_of_nonneg_left g (mul_nonneg (abs_nonneg M.g) (M.loss_nn r))
  rw [show -(M.κ*(M.pulse r*‖x‖)^2)= -(M.κ*M.pulse r^2)*‖x‖^2 by ring,
    show -(M.κ/2*(M.pulse r*‖x‖)^2)= -(M.κ/2*M.pulse r^2)*‖x‖^2 by ring] at J
  unfold symbol
  rw [abs_mul,abs_mul,abs_of_nonneg (pow_nonneg (norm_nonneg _) _),abs_of_pos (exp_pos _)]
  unfold envelope heat loss
  unfold loss at J
  rw [←mul_assoc, mul_assoc |M.g|, E] at J
  exact J.trans_eq (by ring)

theorem symbol_cont : Continuous (fun q : ℝ × Spatial=>M.symbol q.1 q.2) := by
  unfold symbol
  have h:=M.pulse_cont
  fun_prop

def drive (p : M.Path) (x : Spatial) (φ : ℝ→ℂ) (t : ℝ) : ℂ :=
  (M.symbol (p.val t) x:ℂ)*φ t

theorem drive_c (p : M.Path) (x : Spatial) {φ : ℝ→ℂ} (u : Continuous φ) :
    Continuous (M.drive p x φ) :=
  (Complex.continuous_ofReal.comp (M.symbol_cont.comp
    (p.val.continuous.prodMk continuous_const))).mul u

theorem drive_norm (p : M.Path) (x : Spatial) {φ : ℝ→ℂ} (u : ∀ t,‖φ t‖=1) (t : ℝ) :
    ‖M.drive p x φ t‖ = |M.symbol (p.val t) x| := by
  rw [drive,norm_mul,u,mul_one,Complex.norm_real,Real.norm_eq_abs]

theorem inside_point {p : M.Path} (hp : M.inside p) {t : ℝ} (h : t∈Icc (0:ℝ) M.T) :
    p.val t∈Ioc (0:ℝ) 1 := ⟨p.property t h,hp t h⟩

theorem accumulated :
    ∃ C : ℝ,0≤C ∧ ∀ p : M.Path,M.inside p → ∀ x : Spatial,∀ φ : ℝ→ℂ,Continuous φ →
      (∀ t,‖φ t‖=1) → Flow.accum (M.drive p x φ) M.T ≤ C*M.B p := by
  obtain ⟨L,_,q⟩:=M.symbol_bound
  refine ⟨L^2,sq_nonneg _,?_⟩
  intro p hp x φ u v
  have c:=M.drive_c p x u
  unfold Flow.accum B occupy neutralRadialOccupation
  rw [←intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on M.ht.le ((c.norm.pow 2).intervalIntegrable _ _)
    (((sampled_cont M.E.cost p).intervalIntegrable_of_Icc M.ht.le).const_mul _)
  intro t ht
  have r:=M.inside_point hp ht
  rw [M.drive_norm p x v]
  refine (pow_le_pow_left₀ (abs_nonneg _) (q _ r.1 x) 2).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (M.envelope_nn _ _)
    (M.local_bound _ _) 2).trans (M.loss_square r)) (sq_nonneg _)

end Model

end UV.OpticalMoment

end

/-! The occupied diagonal determinant divided by the onsite vacuum. The modulus is bounded below by one and above by the exponential of the actual integrated symbol. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open Real

set_option maxHeartbeats 1600000

namespace Flow

variable {V : ℝ→ℂ} {m t : ℝ}

def area (V : ℝ→ℂ) (t : ℝ) := ∫ s in (0:ℝ)..t,‖V s‖

theorem area_d (v : Continuous V) (t : ℝ) : HasDerivAt (area V) ‖V t‖ t :=
  intervalIntegral.integral_hasDerivAt_right (v.norm.intervalIntegrable 0 t)
    v.norm.stronglyMeasurable.stronglyMeasurableAtFilter v.norm.continuousAt

theorem mass_ge (hm : 0<m) (v : Continuous V) (ht : 0≤t) : 1≤mass m V t :=
  (flux_one hm v ht).trans ((sub_le_self _ (sq_nonneg _)).trans (le_add_of_nonneg_right (sq_nonneg _)))

theorem slope_bound (hm : 0<m) (V : ℝ→ℂ) (t : ℝ) :
    2*m*flux m V t+4*off m V t ≤ 2*(m+‖V t‖)*mass m V t := by
  have a:=off_le m V t
  unfold flux mass
  nlinarith only [a,mul_nonneg hm.le (sq_nonneg ‖x m V t‖),
    mul_nonneg (norm_nonneg (V t)) (sq_nonneg (‖y m V t‖-‖x m V t‖))]

theorem growth (hm : 0<m) (v : Continuous V) (ht : 0≤t) :
    mass m V t ≤ exp (2*(m*t+area V t)) := by
  let G (s : ℝ) := Real.log (mass m V s) - 2*(m*s+area V s)
  have h : AntitoneOn G (Ici 0) := by
    apply flow_quant
    intro s hs
    have p:=zero_lt_one.trans_le (mass_ge hm v hs)
    refine ⟨_,?_,((dmass m v s).log p.ne').sub
      ((((hasDerivAt_id' s).const_mul m).add (area_d v s)).const_mul 2)⟩
    rw [sub_nonpos,div_le_iff₀ p,mul_one]
    exact slope_bound hm V s
  have e : G 0 = 0 := by simp [G,mass,area,x_zero m v,y_zero m v]
  exact (Real.log_le_iff_le_exp (zero_lt_one.trans_le (mass_ge hm v ht))).mp
    (sub_nonpos.mp ((h (mem_Ici.mpr le_rfl) ht ht).trans_eq e))

def diagonal (m : ℝ) (V : ℝ→ℂ) (t : ℝ) := (exp (-(m*t)):ℂ)*y m V t

theorem vacuum_band (hm : 0<m) (v : Continuous V) (ht : 0≤t) :
    1≤‖diagonal m V t‖ ∧ ‖diagonal m V t‖≤exp (area V t) := by
  rw [diagonal,norm_mul,Complex.norm_real,Real.norm_of_nonneg (exp_nonneg _)]
  refine ⟨normalized_lower hm v ht,?_⟩
  have h : ‖y m V t‖^2 ≤ exp (m*t+area V t)^2 := by
    rw [sq (exp _),←exp_add,←two_mul]
    exact (le_add_of_nonneg_right (sq_nonneg _)).trans (growth hm v ht)
  have b : ‖y m V t‖ ≤ exp (m*t+area V t) := by
    nlinarith only [h,norm_nonneg (y m V t),exp_nonneg (m*t+area V t)]
  exact (mul_le_mul_of_nonneg_left b (exp_nonneg _)).trans_eq (by rw [←exp_add,neg_add_cancel_left])

end Flow

end UV.OpticalMoment

end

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

end

/-! Polynomial propagation and a single path integral controlling every finite spatial cutoff of the normalized matter determinant. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.SectorPlane UV.NeutralTipPair UV.MovingChargedDepth

namespace Model
variable (M : Model)

def field (p : M.Path) (φ : ℝ→ℂ) (k : Site) := M.drive p (M.momentum k) φ
def G (p : M.Path) (φ : ℝ→ℂ) (k : Site) := Flow.green M.m M.T (M.field p φ k)
def factor (p : M.Path) (φ : ℝ→ℂ) (k : Site) := Flow.diagonal M.m (M.field p φ k) M.T

theorem dressed_bound :
    ∃ C : ℝ,0<C ∧ ∀ p : M.Path,M.inside p → ∀ φ : ℝ→ℂ,Continuous φ → (∀ t,‖φ t‖=1) →
      ∀ k : Site,∀ i j : Bool,∀ t∈Icc (0:ℝ) M.T,∀ s∈Icc (0:ℝ) M.T,
        ‖M.G p φ k i j t s‖≤C*M.size p := by
  obtain ⟨C,hC,q⟩:=M.accumulated
  have m:=M.hm
  refine ⟨1+C/(4*M.m),by positivity,?_⟩
  intro p hp φ u v k i j t ht s hs
  refine (Flow.point_bound m (M.drive_c p (M.momentum k) u) hs ht i j).trans ?_
  unfold Flow.expense size
  have a:=div_le_div_of_nonneg_right (q p hp (M.momentum k) φ u v) (by positivity : 0≤4*M.m)
  rw [mul_div_right_comm] at a
  nlinarith only [a,M.B_nonneg p,show 0≤C/(4*M.m) by positivity]

theorem finite_cost :
    ∃ C : ℝ,0≤C ∧ ∀ p : M.Path,M.inside p → ∀ φ : ℝ→ℂ,Continuous φ → (∀ t,‖φ t‖=1) →
      ∀ s : Finset Site,(∑ k ∈ s, Flow.area (M.field p φ k) M.T) ≤ C*M.B p := by
  obtain ⟨L,hL,b⟩:=M.symbol_bound
  obtain ⟨C,hC,q⟩:=M.trace_price
  refine ⟨L*C,mul_nonneg hL hC,?_⟩
  intro p hp φ u v s
  have h (k : Site) (_ : k∈s) : IntervalIntegrable (fun t=>‖M.field p φ k t‖) volume 0 M.T :=
    (M.drive_c p (M.momentum k) u).norm.intervalIntegrable _ _
  unfold Flow.area B occupy neutralRadialOccupation
  rw [←intervalIntegral.integral_finset_sum h,←intervalIntegral.integral_const_mul]
  have i : IntervalIntegrable (fun t=>∑ k∈s,‖M.field p φ k t‖) volume 0 M.T := by
    have eq : (fun t=>∑ k∈s,‖M.field p φ k t‖) = ∑ k∈s,fun t=>‖M.field p φ k t‖ :=
      funext fun t=>by rw [Finset.sum_apply]
    rw [eq]
    exact IntervalIntegrable.sum s h
  apply intervalIntegral.integral_mono_on M.ht.le i
    (((sampled_cont M.E.cost p).intervalIntegrable_of_Icc M.ht.le).const_mul _)
  intro t ht
  have r:=M.inside_point hp ht
  obtain ⟨a,g⟩:=q _ r 0
  simp only [add_zero] at a g
  simp only [field,M.drive_norm p _ v]
  refine (Finset.sum_le_sum (fun k _=>b _ r.1 (M.momentum k))).trans ?_
  rw [←Finset.mul_sum,mul_assoc]
  exact mul_le_mul_of_nonneg_left ((a.sum_le_tsum s (fun _ _=>M.envelope_nn _ _)).trans g) hL

theorem single_cost (p : M.Path) {φ : ℝ→ℂ} (u : Continuous φ) (k : Site) :
    1≤‖M.factor p φ k‖ ∧ log ‖M.factor p φ k‖ ≤ Flow.area (M.field p φ k) M.T := by
  obtain ⟨l,h⟩:=Flow.vacuum_band M.hm (M.drive_c p (M.momentum k) u) M.ht.le
  exact ⟨l,(log_le_iff_le_exp (zero_lt_one.trans_le l)).mpr h⟩

end Model

end UV.OpticalMoment

end

/-! The two columns away from the jump solve the same pointwise carrier equation. Integrate the one-sided onsite evolution before any absolute estimates. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open Real

set_option maxHeartbeats 1600000

namespace Flow

variable {V : ℝ→ℂ} {m T : ℝ}

def link (V : ℝ→ℂ) (i : Bool) (s : ℝ) := if i then conj (V s) else V s
def rate (m : ℝ) (i : Bool) := if i then m else -m

theorem d_in (m : ℝ) (v : Continuous V) (i : Bool) (t : ℝ) :
    HasDerivAt (incoming m V i)
      ((rate m i:ℂ)*incoming m V i t+link V i t*incoming m V (!i) t) t := by
  cases i
  · simpa [incoming,rate,link] using dx m v t
  · simpa [incoming,rate,link,add_comm] using dy m v t

theorem d_out (m T : ℝ) (v : Continuous V) (i : Bool) (t : ℝ) :
    HasDerivAt (outgoing m T V i)
      ((rate m i:ℂ)*outgoing m T V i t+link V i t*outgoing m T V (!i) t) t := by
  cases i
  · convert db m T v t using 1
    simp [rate,outgoing,link]
    ring
  · convert (da m T v t).neg using 1
    simp [rate,outgoing,link]
    ring

theorem past_d (m T : ℝ) (v : Continuous V) (i j : Bool) (s t : ℝ) :
    HasDerivAt (fun u=>past m T V i j u s)
      ((rate m i:ℂ)*past m T V i j t s+link V i t*past m T V (!i) j t s) t := by
  convert (((d_in m v i t).neg.mul_const (outgoingDual m T V j s)).div_const (y m V T)) using 1
  unfold past
  ring

theorem future_d (m T : ℝ) (v : Continuous V) (i j : Bool) (s t : ℝ) :
    HasDerivAt (fun u=>future m T V i j u s)
      ((rate m i:ℂ)*future m T V i j t s+link V i t*future m T V (!i) j t s) t := by
  convert ((d_out m T v i t).mul_const (incomingDual m V j s)).div_const (y m V T) using 1
  unfold future
  ring

theorem link_ct (v : Continuous V) (i : Bool) : Continuous (link V i) := by
  cases i
  · exact v
  · exact continuous_star.comp v

def decay (r s t : ℝ) : ℂ := exp (r*(s-t))

theorem decay_d (r s t : ℝ) :
    HasDerivAt (decay r s) (-(r:ℂ)*decay r s t) t := by
  convert ((((hasDerivAt_id' t).const_sub s).const_mul r).exp).ofReal_comp using 1
  simp [decay,mul_comm]

theorem incoming_step {F G : ℝ→ℂ} (r u v s : ℝ)
    (hf : ∀ t,HasDerivAt F ((r:ℂ)*F t+G t) t) (hg : Continuous G) :
    (∫ t in u..v,decay r s t*G t)=decay r s v*F v-decay r s u*F u := by
  have d (t : ℝ) : HasDerivAt (fun t=>decay r s t*F t) (decay r s t*G t) t := by
    convert (decay_d r s t).mul (hf t) using 1
    ring
  have c : Continuous (decay r s) := continuous_iff_continuousAt.mpr fun t=>(decay_d r s t).continuousAt
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _=>d t)
    ((c.mul hg).intervalIntegrable _ _)

theorem decay_same (r s : ℝ) : decay r s s=1 := by simp [decay]

end Flow

end UV.OpticalMoment

end

/-! The vacuum relative to the filled onsite slot differs from one by an absolutely summable majorant, even with a complex angular character. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open Real

set_option maxHeartbeats 1600000

namespace Flow

variable {V : ℝ→ℂ} {m T : ℝ}

theorem area_nn (V : ℝ→ℂ) (ht : 0≤T) : 0≤area V T :=
  intervalIntegral.integral_nonneg ht fun _ _ => norm_nonneg _

theorem area_mono (v : Continuous V) : Monotone (area V) :=
  monotone_of_hasDerivAt_nonneg (area_d v) fun _ => norm_nonneg _

theorem defect (hm : 0<m) (v : Continuous V) (ht : 0≤T) :
    ‖diagonal m V T-1‖≤exp (area V T)*area V T := by
  have q:=incoming_step (F:=y m V) (G:=fun t=>conj (V t)*x m V t) m 0 T 0
    (fun t=> by rw [add_comm]; exact dy m v t)
    ((link_ct v true).mul (continuous_iff_continuousAt.mpr (fun t=>(dx m v t).continuousAt)))
  rw [y_zero m v,decay_same,one_mul] at q
  have id0 (t : ℝ) : decay m 0 t=(exp (-(m*t)):ℂ) := by simp [decay]
  rw [id0] at q
  rw [diagonal,←q,show exp (area V T)*area V T =
    ∫ t in (0:ℝ)..T,exp (area V T)*‖V t‖ by rw [intervalIntegral.integral_const_mul];rfl]
  apply intervalIntegral.norm_integral_le_of_norm_le ht _ ((v.norm.intervalIntegrable _ _).const_mul _)
  filter_upwards with t h
  simp only [id0,norm_mul,RCLike.norm_conj]
  rw [mul_comm ‖V t‖,←mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  refine (mul_le_mul_of_nonneg_left (separation hm v h.1.le).le (norm_nonneg _)).trans ?_
  rw [←norm_mul]
  exact (vacuum_band hm v h.1.le).2.trans (exp_le_exp.mpr (area_mono v h.2))

end Flow

end UV.OpticalMoment

end

/-! Take the actual unrestricted product of normalized diagonal entries over the spatial mode lattice. The price is a single exponential of the optical occupation. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.SectorPlane UV.NeutralTipPair UV.MovingChargedDepth

namespace Model
variable (M : Model)

def determinant (N : ℕ) (p : M.Path) (φ : ℝ→ℂ) : ℂ := (∏' k,M.factor p φ k)^N

theorem product_one {ι : Type} {s : Finset ι} {f : ι→ℝ}
    (h : ∀ i∈s,1≤f i) : 1≤∏ i∈s,f i := by
  simpa only [Finset.prod_const_one] using
    (Finset.prod_le_prod (f:=fun _=>(1:ℝ)) (fun _ _=>zero_le_one) h)

theorem absolute_product :
    ∃ C : ℝ,0≤C ∧ ∀ p : M.Path,M.inside p → ∀ φ : ℝ→ℂ,Continuous φ → (∀ t,‖φ t‖=1) →
      Summable (fun k=>‖M.factor p φ k-1‖) ∧ Multipliable (M.factor p φ) ∧
      ∀ s : Finset Site,1≤‖∏ k ∈ s,M.factor p φ k‖ ∧
        ‖∏ k ∈ s,M.factor p φ k‖≤exp (C*M.B p) := by
  obtain ⟨C,hC,b⟩:=M.finite_cost
  refine ⟨C,hC,?_⟩
  intro p hp φ u v
  let a (k : Site):=Flow.area (M.field p φ k) M.T
  have n (k):0≤a k:=Flow.area_nn _ M.ht.le
  have s : Summable a:=summable_of_sum_le n (b p hp φ u v)
  have h (k) : a k≤C*M.B p :=
    (le_of_eq (Finset.sum_singleton (f:=a) k).symm).trans (b p hp φ u v {k})
  have d : Summable (fun k=>‖M.factor p φ k-1‖) := by
    apply (s.mul_left (exp (C*M.B p))).of_nonneg_of_le fun _=>norm_nonneg _
    intro k
    exact (Flow.defect M.hm (M.drive_c p (M.momentum k) u) M.ht.le).trans
      (mul_le_mul_of_nonneg_right (exp_le_exp.mpr (h k)) (n k))
  refine ⟨d,?_,?_⟩
  · have m:=Complex.multipliable_one_add_of_summable (f:=fun k=>M.factor p φ k-1) d.of_norm
    simpa only [show ∀ z : ℂ,1+(z-1)=z by intro z; ring] using m
  intro l
  rw [norm_prod]
  refine ⟨product_one (fun k _=>(M.single_cost p u k).1),?_⟩
  refine (Finset.prod_le_prod (fun _ _=>norm_nonneg _) (fun k _=>
    (Flow.vacuum_band M.hm (M.drive_c p (M.momentum k) u) M.ht.le).2)).trans ?_
  rw [←exp_sum]
  exact exp_le_exp.mpr (b p hp φ u v l)

theorem determinant_band (N : ℕ) :
    ∃ C : ℝ,0≤C ∧ ∀ p : M.Path,M.inside p → ∀ φ : ℝ→ℂ,Continuous φ → (∀ t,‖φ t‖=1) →
      1≤‖M.determinant N p φ‖ ∧ ‖M.determinant N p φ‖≤exp (C*M.B p) := by
  obtain ⟨C,hC,b⟩:=M.absolute_product
  refine ⟨(N:ℝ)*C,by positivity,?_⟩
  intro p hp φ u v
  obtain ⟨_,h,q⟩:=b p hp φ u v
  have t:= (show Tendsto (fun s : Finset Site=>∏ k ∈ s,M.factor p φ k)
    atTop (𝓝 (∏' k,M.factor p φ k)) from h.hasProd).norm
  rw [determinant,norm_pow,mul_assoc,exp_nat_mul]
  exact ⟨one_le_pow₀ (ge_of_tendsto t (Eventually.of_forall fun s=>(q s).1)),
    pow_le_pow_left₀ (norm_nonneg _) (le_of_tendsto t (Eventually.of_forall fun s=>(q s).2)) N⟩

theorem determinant_real (N : ℕ) (p : M.Path) (hp : M.inside p) :
    (M.determinant N p (fun _=>1)).im=0 ∧ 1≤(M.determinant N p (fun _=>1)).re := by
  let φ : ℝ→ℂ:=fun _=>1
  have u : Continuous φ:=continuous_const
  obtain ⟨_,_,b⟩:=M.absolute_product
  obtain ⟨_,h,_⟩:=b p hp φ u (fun _=>norm_one)
  have q (k : Site) : 1≤(M.factor p φ k).re ∧ ((M.factor p φ k).re:ℂ)=M.factor p φ k :=
    Flow.diagonal_pos M.hm (M.drive_c p (M.momentum k) u)
      (fun t=>by simp [field,drive,φ]) M.ht.le
  have t:= (show Tendsto (fun s : Finset Site=>∏ k ∈ s,M.factor p φ k)
    atTop (𝓝 (∏' k,M.factor p φ k)) from h.hasProd).pow N
  have w (s : Finset Site) :
      (∏ k ∈ s,M.factor p φ k)^N=(((∏ k ∈ s,(M.factor p φ k).re)^N:ℝ):ℂ) := by
    rw [Complex.ofReal_pow,Complex.ofReal_prod]
    exact congrArg (·^N) (Finset.prod_congr rfl (fun k _=>(q k).2.symm))
  constructor
  · exact tendsto_nhds_unique (Complex.continuous_im.continuousAt.tendsto.comp t)
      (tendsto_const_nhds.congr (fun s=>by simp [Function.comp_def,w]))
  · apply ge_of_tendsto (Complex.continuous_re.continuousAt.tendsto.comp t)
    exact Eventually.of_forall fun s=>by
      simp only [Function.comp_apply,w,Complex.ofReal_re]
      exact one_le_pow₀ (product_one fun k _=>(q k).1)

end Model

end UV.OpticalMoment

end

/-! The time connection is integrated at its actual moving readout depth. Square each endpoint in its own carrier frequency before summing the full spatial Coulomb kernel. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.SectorPlane UV.NeutralTipPair UV.MovingChargedDepth

open private UV.MovingChargedDepth.scalar_end_square from UV.MovingIntervalFourier
namespace Model

variable (M : Model)

def primitive (p : M.Path) (t : ℝ) (z : Photon) :=
  scalarEnd (M.aperture p) 0 t z.2 (M.momentum z.1)

def coulomb (p : M.Path) (t : ℝ) (z : Photon) :=
  if z.1=0 then 0 else ‖M.primitive p t z‖/‖M.momentum z.1‖

def row (p : M.Path) (k : Site) (s : ℝ) :=
  if k=0 then (0:ℝ≥0∞) else
    ENNReal.ofReal (exp (-(2*M.aperture p s*‖M.momentum k‖))/‖M.momentum k‖^2)

theorem coulomb_nn (p : M.Path) (t : ℝ) (z : Photon) : 0≤M.coulomb p t z := by
  unfold coulomb
  split <;> positivity

theorem row_m (p : M.Path) (k : Site) : Measurable (M.row p k) := by
  unfold row
  by_cases h : k=0
  · simp only [if_pos h]
    exact measurable_const
  · simp only [if_neg h]
    exact ((((measurable_const.mul (M.aperture_m p)).mul_const _).neg.exp).div_const _).ennreal_ofReal

theorem primitive_square (p : M.Path) {t : ℝ} (ht : t∈Icc (0:ℝ) M.T) (k : Site) :
    (∫⁻ ν : ℝ, ENNReal.ofReal (M.coulomb p t (k,ν)^2)) ≤
      ENNReal.ofReal (2*π) * ∫⁻ s,M.row p k s ∂M.slab := by
  by_cases h : k=0
  · simp [coulomb,row,h]
  let a:=‖M.momentum k‖
  let f (s : ℝ):=exp (-(2*M.aperture p s*a))/a^2
  have i : IntegrableOn f (Ioc 0 t) := by
    have m : Measurable f :=
      (((measurable_const.mul (M.aperture_m p)).mul_const _).neg.exp).div_const _
    apply Integrable.of_bound m.aestronglyMeasurable (1/a^2)
    filter_upwards with s
    dsimp only [f]
    rw [Real.norm_of_nonneg (by positivity)]
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    exact exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg
      (mul_nonneg (by norm_num) (M.width_nn _)) (norm_nonneg _)))
  obtain ⟨u,e⟩:=UV.MovingChargedDepth.scalar_end_square (M.aperture p) (M.aperture_m p)
    (fun _=>M.width_nn _) 0 t (M.momentum k)
  simp only [coulomb,h,if_false,div_pow,primitive]
  rw [←ofReal_integral_eq_lintegral_ofReal (u.div_const (a^2))
    (ae_of_all _ fun _=>div_nonneg (sq_nonneg _) (sq_nonneg _)),integral_div,e,uIoc_of_le ht.1,
    mul_div_assoc,ENNReal.ofReal_mul (p:=2*π) (by positivity)]
  apply mul_le_mul' le_rfl
  have eq : (∫ s in Ioc 0 t,exp (-2*M.aperture p s*‖M.momentum k‖))/a^2 = ∫ s in Ioc 0 t,f s := by
    unfold f a
    simp_rw [neg_mul,integral_div]
  rw [eq,ofReal_integral_eq_lintegral_ofReal i (ae_of_all _ fun s=>by unfold f;positivity)]
  refine le_trans (b:=∫⁻ s, ENNReal.ofReal (f s) ∂M.slab)
    (lintegral_mono_set (Ioc_subset_Ioc_right ht.2)) ?_
  exact le_of_eq (lintegral_congr fun s=>by simp only [row,if_neg h]; rfl)

def AC := 26/M.d^2/(2*M.d)*M.a⁻¹

theorem AC_pos : 0<M.AC := by
  have d:=M.hd
  have a:=M.ha
  unfold AC
  positivity

theorem row_sum (p : M.Path) {s : ℝ} (hs : s∈Ioc (0:ℝ) M.T) :
    (∑' k,M.row p k s)≤ENNReal.ofReal M.AC*ENNReal.ofReal (M.demand p s) := by
  have r:=p.property s (Ioc_subset_Icc_self hs)
  have h:=M.width_pos r
  have d:=M.hd
  refine (ordered_torus_spatial_chord_budgets M.hd M.gap h).2.trans ?_
  rw [←ENNReal.ofReal_mul (by positivity),←ENNReal.ofReal_mul M.AC_pos.le]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ = 26/M.d^2/(2*M.d)*(M.width (p.val s))⁻¹ := by field_simp
    _ ≤ 26/M.d^2/(2*M.d)*(M.a⁻¹*M.E.cost.V (p.val s)) :=
      mul_le_mul_of_nonneg_left (M.inverse_width r) (by positivity)
    _ = _ := by rw [AC,demand,mul_assoc]

theorem temporal (p : M.Path) {t : ℝ} (ht : t∈Icc (0:ℝ) M.T) :
    (∫⁻ z,ENNReal.ofReal (M.coulomb p t z ^2) ∂photonLaw) ≤
      ENNReal.ofReal (2*π*M.AC*M.B p) := by
  refine (lintegral_prod_le _).trans ?_
  rw [lintegral_count]
  refine (ENNReal.tsum_le_tsum (M.primitive_square p ht)).trans ?_
  rw [ENNReal.tsum_mul_left,←lintegral_tsum (fun k=>(M.row_m p k).aemeasurable),
    ENNReal.ofReal_mul (mul_nonneg (by positivity) M.AC_pos.le),
    ENNReal.ofReal_mul (q:=M.AC) (by positivity),mul_assoc,←M.demand_total,
    ←lintegral_const_mul _ (M.demand_m p).ennreal_ofReal]
  exact mul_le_mul' le_rfl (lintegral_mono_ae
    ((ae_restrict_mem measurableSet_Ioc).mono fun _ hs=>M.row_sum p hs))

end Model

end UV.OpticalMoment

end

/-! A single transverse end with the heat-width factor from the Wilson derivative. Two squared ends can be integrated at unrelated times. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.SectorPlane UV.NeutralTipPair UV.MovingChargedDepth

namespace Model

variable (M : Model)

def lineT (z : Photon) :=
  if z.1=0 then 0 else (z.2^2+‖M.momentum z.1‖^2)⁻¹

def trans (r : ℝ) (z : Photon) :=
  M.pulse r*exp (-(M.width r*‖M.momentum z.1‖))*sqrt (M.lineT z)

theorem lineT_nn (z : Photon) : 0≤M.lineT z := by
  unfold lineT
  split <;> positivity

theorem trans_nn (r : ℝ) (z : Photon) : 0≤M.trans r z :=
  mul_nonneg (mul_nonneg (rpow_nonneg (abs_nonneg _) _) (exp_nonneg _)) (sqrt_nonneg _)

theorem transverse_entry (r : ℝ) (z : Photon) :
    M.trans r z ^2 = M.pulse r ^2 * orderedTorusTransverse M.δ (M.width r) z.1 z.2 := by
  rw [trans,mul_pow,mul_pow,sq_sqrt (M.lineT_nn _),sq (exp _),←exp_add,
    show -(M.width r*‖M.momentum z.1‖)+ -(M.width r*‖M.momentum z.1‖)=
      -(2*M.width r*‖M.momentum z.1‖) by ring]
  by_cases h : z.1=0
  · simp [lineT,orderedTorusTransverse,h]
  · simp [lineT,orderedTorusTransverse,h,momentum,div_eq_mul_inv,mul_assoc]

def AT := π*(26/M.d)*exp (2*M.a*M.d)/(2*M.a*M.d)^2

theorem AT_pos : 0<M.AT := by
  have d:=M.hd
  have a:=M.ha
  unfold AT
  positivity

theorem calibrated (r : ℝ) (h : r∈Ioc (0:ℝ) 1) :
    M.pulse r^2*(π*((26/M.d)*(exp (2*M.width r*M.d)/(2*M.width r*M.d)^2))) ≤ M.AT := by
  have pw:=M.width_pos h.1
  have pa:=M.ha
  have pd:=M.hd
  obtain ⟨k,u,_⟩:=M.comparison h
  have q:=pow_le_pow_left₀ (mul_nonneg pa.le (M.pulse_pos h.1).le) k 2
  have e:=exp_le_exp.mpr (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left u
    (by norm_num : (0:ℝ)≤2)) pd.le)
  have H:=mul_le_mul q e (exp_nonneg _) (sq_nonneg _)
  unfold AT
  field_simp
  convert H using 1 <;> ring

theorem transverse (r : ℝ) (hr : r∈Ioc (0:ℝ) 1) :
    (∫⁻ z,ENNReal.ofReal (M.trans r z ^2) ∂photonLaw)≤ENNReal.ofReal M.AT := by
  have pw:=M.width_pos hr.1
  have d:=M.hd
  refine (lintegral_prod_le _).trans ?_
  rw [lintegral_count]
  simp only [transverse_entry, ENNReal.ofReal_mul (sq_nonneg _),
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    (ordered_torus_photon_time M.hd M.gap (M.width r) _).1,ENNReal.tsum_mul_left]
  refine (mul_le_mul' le_rfl (mul_le_mul' le_rfl
    (ordered_torus_spatial_chord_budgets M.hd M.gap pw).1)).trans ?_
  rw [←ENNReal.ofReal_mul (by positivity),←ENNReal.ofReal_mul pi_pos.le,
    ←ENNReal.ofReal_mul (sq_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (M.calibrated r hr)

end Model

end UV.OpticalMoment

end

/-! Joint measurability, including the moving limit of the temporal primitive. No differentiability of the radial history is used. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.SectorPlane UV.NeutralTipPair UV.MovingChargedDepth

namespace Model

variable (M : Model) {Ω : Type*} [MeasurableSpace Ω] {p : Ω→M.Path} {s : Ω→ℝ} {z : Ω→Photon}

theorem eval_m (hp : Measurable p) (hs : Measurable s) :
    Measurable (fun u=> (p u).val (s u)) := by
  have h : Measurable (fun x : M.Path × ℝ => x.1.val x.2) :=
    (continuous_eval.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)).measurable
  exact h.comp (hp.prodMk hs)

theorem wave_m {ν : Ω→ℝ} (hn : Measurable ν) (hs : Measurable s) :
    Measurable (fun u=>UV.openingFourierWave (ν u) (s u)) := by
  unfold UV.openingFourierWave
  exact Complex.continuous_exp.measurable.comp
    (((Complex.continuous_ofReal.measurable.comp hn).mul
      (Complex.continuous_ofReal.measurable.comp hs)).mul_const Complex.I)

theorem waveNumber (hz : Measurable z) :
    Measurable (fun u=>‖M.momentum (z u).1‖) :=
  (measurable_of_countable (fun k=>‖M.momentum k‖)).comp hz.fst

theorem lineT_m (hz : Measurable z) : Measurable (fun u=>M.lineT (z u)) :=
  Measurable.ite ((measurableSet_singleton (0:Site)).preimage hz.fst) measurable_const
    ((hz.snd.pow_const (2:ℕ)).add ((M.waveNumber hz).pow_const (2:ℕ))).inv

theorem trans_m (hp : Measurable p) (hs : Measurable s) (hz : Measurable z) :
    Measurable (fun u=>M.trans ((p u).val (s u)) (z u)) := by
  have e:=M.eval_m hp hs
  exact ((e.abs.pow_const (M.E.α/2)).mul (((M.width_meas.comp e).mul
    (M.waveNumber hz)).neg.exp)).mul (continuous_sqrt.measurable.comp (M.lineT_m hz))

theorem primitive_m (hp : Measurable p) (hs : Measurable s) (hz : Measurable z) :
    Measurable (fun u=>M.primitive (p u) (s u) (z u)) := by
  unfold primitive scalarEnd intervalAmplitude
  apply Flow.moving_integral measurable_const hs
  have e:= M.eval_m (hp.comp (measurable_fst (β:=ℝ))) measurable_snd
  have b : Measurable (fun a : Ω×ℝ=>‖M.momentum (z a.1).1‖) :=
    (M.waveNumber hz).comp measurable_fst
  exact (Complex.continuous_ofReal.measurable.comp
    (((M.width_meas.comp e).neg.mul b).exp)).mul
      (wave_m (hz.snd.comp measurable_fst) measurable_snd)

theorem coulomb_m (hp : Measurable p) (hs : Measurable s) (hz : Measurable z) :
    Measurable (fun u=>M.coulomb (p u) (s u) (z u)) :=
  Measurable.ite ((measurableSet_singleton (0:Site)).preimage hz.fst) measurable_const
    ((M.primitive_m hp hs hz).norm.div (M.waveNumber hz))

end Model

end UV.OpticalMoment

end

/-! Borel amplitude and determinant, including angular phases. Extend the latter by zero off the physical wall, a null set of the neutral law. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.SectorPlane UV.NeutralTipPair UV.MovingChargedDepth

open scoped Classical

namespace Model

variable (M : Model) {Ω : Type*} [MeasurableSpace Ω] {p : Ω→M.Path} {s t : Ω→ℝ}
    {k : Ω→Site} {φ : Ω→ℝ→ℂ}

theorem field_m (hp : Measurable p) (hk : Measurable k) (ho : Measurable (Function.uncurry φ)) :
    Measurable (Function.uncurry (fun a=>M.field (p a) (φ a) (k a))) := by
  have v : Measurable (fun z : Ω × ℝ=>(p z.1).val z.2) :=
    M.eval_m (hp.comp measurable_fst) measurable_snd
  have x : Measurable (fun z : Ω × ℝ=>M.momentum (k z.1)) :=
    (measurable_of_countable M.momentum).comp (hk.comp measurable_fst)
  exact (Complex.continuous_ofReal.measurable.comp
    (M.symbol_cont.measurable.comp (v.prodMk x))).mul ho

theorem G_m (hp : Measurable p) (hk : Measurable k) (ho : Measurable (Function.uncurry φ))
    (hu : ∀ a,Continuous (φ a)) (i j : Bool) (ht : Measurable t) (hs : Measurable s) :
    Measurable (fun a=>M.G (p a) (φ a) (k a) i j (t a) (s a)) :=
  Flow.green_m M.m M.T (V:=fun a=>M.field (p a) (φ a) (k a)) (M.field_m hp hk ho)
    (fun a=>M.drive_c (p a) (M.momentum (k a)) (hu a)) hs ht i j

theorem factor_m (hp : Measurable p) (hk : Measurable k) (ho : Measurable (Function.uncurry φ))
    (hu : ∀ a,Continuous (φ a)) :
    Measurable (fun a=>M.factor (p a) (φ a) (k a)) :=
  measurable_const.mul (Flow.y_m M.m (s:=fun _=>M.T) (V:=fun a=>M.field (p a) (φ a) (k a))
    (M.field_m hp hk ho) (fun a=>M.drive_c (p a) (M.momentum (k a)) (hu a)) measurable_const)

theorem inside_m : MeasurableSet {p : M.Path|M.inside p} := by
  have e : {p : M.Path|M.inside p} =
      ⋂ t, ⋂ (_ : t∈Icc (0:ℝ) M.T),{p : M.Path|p.val t≤1} := by
    ext p
    simp [inside]
  rw [e]
  exact (isClosed_iInter fun t=> isClosed_iInter fun _=>isClosed_le
    ((continuous_eval_const t).comp continuous_subtype_val) continuous_const).measurableSet

def relative (N : ℕ) (p : M.Path) (φ : ℝ→ℂ) :=
  if M.inside p then M.determinant N p φ else (0:ℂ)

theorem relative_m (N : ℕ) (hp : Measurable p) (ho : Measurable (Function.uncurry φ))
    (hu : ∀ a,Continuous (φ a)) (v : ∀ a t,‖φ a t‖=1) :
    Measurable (fun a=>M.relative N (p a) (φ a)) := by
  obtain ⟨_,_,h⟩:=M.absolute_product
  let f (s : Finset Site) (a : Ω) :=
    if M.inside (p a) then (∏ k∈s,M.factor (p a) (φ a) k)^N else (0:ℂ)
  have mf (s : Finset Site) : Measurable (f s) :=
    Measurable.ite (M.inside_m.preimage hp)
      ((Finset.measurable_prod s (fun k _=>M.factor_m hp (k:=fun _=>k) measurable_const ho hu)).pow_const N)
      measurable_const
  apply measurable_of_tendsto_metrizable' (atTop : Filter (Finset Site)) mf
  apply tendsto_pi_nhds.mpr
  intro a
  by_cases ha : M.inside (p a)
  · have j : Tendsto (fun s : Finset Site=>∏ k∈s,M.factor (p a) (φ a) k) atTop
        (𝓝 (∏' k,M.factor (p a) (φ a) k)) := (h (p a) ha (φ a) (hu a) (v a)).2.1.hasProd
    simpa only [f,relative,if_pos ha,determinant] using j.pow N
  · simp only [f,relative,if_neg ha]
    exact tendsto_const_nhds

end Model

end UV.OpticalMoment

end

/-! The bounds on a finite graph are polynomials in the same path cost. Record an explicit coefficient and degree, separately from the determinant. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.SectorPlane UV.NeutralTipPair UV.MovingChargedDepth

structure Power where
  c : ℝ
  nn : 0≤c
  n : ℕ

namespace Power

def const (c : ℝ) (h : 0≤c) : Power := ⟨c,h,0⟩
def linear (c : ℝ) (h : 0≤c) : Power := ⟨c,h,1⟩
def unit : Power := const 1 zero_le_one
def inc : Power := linear 1 zero_le_one
def times (P Q : Power) : Power := ⟨P.c*Q.c,mul_nonneg P.nn Q.nn,P.n+Q.n⟩
def cover (P Q : Power) : Power := ⟨P.c+Q.c,add_nonneg P.nn Q.nn,P.n+Q.n⟩
def raise (P : Power) (m : ℕ) : Power := ⟨P.c^m,pow_nonneg P.nn _,P.n*m⟩

end Power

namespace Model
variable (M : Model) (P Q : Power) (p : M.Path)

def price := P.c*M.size p^P.n
def pay := ENNReal.ofReal (M.price P p)

theorem size_nn : 0≤M.size p := zero_le_one.trans (M.size_one p)
theorem price_nn : 0≤M.price P p := mul_nonneg P.nn (pow_nonneg (M.size_nn p) _)
theorem price_times : M.price (P.times Q) p=M.price P p*M.price Q p := by
  simp only [price,Power.times,pow_add]
  ring
theorem pay_times : M.pay (P.times Q) p=M.pay P p*M.pay Q p := by
  rw [pay,M.price_times,ENNReal.ofReal_mul (M.price_nn P p)]
  rfl
theorem pay_raise (n : ℕ) : M.pay (P.raise n) p=M.pay P p^n := by
  rw [pay,pay,←ENNReal.ofReal_pow (M.price_nn P p)]
  simp only [price,Power.raise,pow_mul,mul_pow]
theorem pay_one : M.pay Power.unit p=1 := by simp [pay,price,Power.unit,Power.const]
theorem pay_const {c : ℝ} {h : 0≤c} :
    M.pay (Power.const c h) p=ENNReal.ofReal c := by simp [pay,price,Power.const]
theorem pay_linear {c : ℝ} {h : 0≤c} :
    M.pay (Power.linear c h) p=ENNReal.ofReal (c*M.size p) := by simp [pay,price,Power.linear]
theorem pay_inc : M.pay Power.inc p=ENNReal.ofReal (M.size p) := by
  simp [Power.inc,M.pay_linear]

theorem pay_cover :
    M.pay P p≤M.pay (P.cover Q) p ∧ M.pay Q p≤M.pay (P.cover Q) p := by
  constructor
  · exact ENNReal.ofReal_le_ofReal (mul_le_mul (le_add_of_nonneg_right Q.nn)
      (pow_le_pow_right₀ (M.size_one p) (Nat.le_add_right P.n Q.n))
      (pow_nonneg (M.size_nn p) _) (add_nonneg P.nn Q.nn))
  · exact ENNReal.ofReal_le_ofReal (mul_le_mul (le_add_of_nonneg_left P.nn)
      (pow_le_pow_right₀ (M.size_one p) (Nat.le_add_left Q.n P.n))
      (pow_nonneg (M.size_nn p) _) (add_nonneg P.nn Q.nn))

def tariff (t : ℝ) := M.pay P p*ENNReal.ofReal (M.demand p t)
theorem tariff_m : Measurable (M.tariff P p) :=
  measurable_const.mul (M.demand_m p).ennreal_ofReal
theorem tariff_cost :
    (∫⁻ t,M.tariff P p t ∂M.slab)≤M.pay (P.times Power.inc) p := by
  unfold tariff
  rw [lintegral_const_mul _ (M.demand_m p).ennreal_ofReal,M.demand_total,pay_times,pay_inc]
  exact mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_left zero_le_one))

end Model

end UV.OpticalMoment

end

/-! Both orientations of the two physical photon half-lines. A prepared photon test is an arbitrary measurable one-particle packet of unit or smaller norm, with scaling restored by linearity. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.SectorPlane UV.NeutralTipPair UV.MovingChargedDepth

structure Packet where
  f : Photon→ℂ
  m : Measurable f
  paid : (∫⁻ z,‖f z‖ₑ^2 ∂photonLaw)≤1

inductive Tip where
  | space
  | gauss
  | test (f : Packet)

namespace Model
variable (M : Model)
open Tip

def capacity := 1+M.AT+2*π*M.AC
theorem capacity_one : 1≤M.capacity := (le_add_of_nonneg_right M.AT_pos.le).trans
  (le_add_of_nonneg_right (mul_nonneg (by positivity) M.AC_pos.le))
def lineCost : Power := Power.linear M.capacity (zero_le_one.trans M.capacity_one)

def halfG (p : M.Path) (t : ℝ) (z : Photon) : ℂ :=
  if z.1=0 then 0 else M.primitive p t z / (‖M.momentum z.1‖:ℂ)
def tip (p : M.Path) (t : ℝ) (z : Photon) : Tip→ℂ
  | space => (M.trans (p.val t) z:ℂ)*UV.openingFourierWave z.2 t
  | gauss => M.halfG p t z
  | test f => f.f z
def face (e : Bool) (p : M.Path) (t : ℝ) (z : Photon) (a : Tip) : ℂ :=
  if e then conj (M.tip p t z a) else M.tip p t z a

theorem space_norm (p : M.Path) (t : ℝ) (z : Photon) :
    ‖M.tip p t z space‖=M.trans (p.val t) z := by
  rw [tip,norm_mul,UV.opening_fourier_wave_norm,mul_one,Complex.norm_real,
    Real.norm_of_nonneg (M.trans_nn _ _)]

theorem gauss_norm (p : M.Path) (t : ℝ) (z : Photon) :
    ‖M.tip p t z gauss‖=M.coulomb p t z := by
  rw [tip,halfG,coulomb]
  split
  · exact norm_zero
  · rw [norm_div,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _)]

theorem face_norm (e : Bool) (p : M.Path) (t : ℝ) (z : Photon) (a : Tip) :
    ‖M.face e p t z a‖=‖M.tip p t z a‖ := by
  cases e <;> simp [face]

theorem face_m {Ω : Type*} [MeasurableSpace Ω] {p : Ω→M.Path} {t : Ω→ℝ} {z : Ω→Photon}
    (hp : Measurable p) (ht : Measurable t) (hz : Measurable z) (a : Tip) (e : Bool) :
    Measurable (fun u=>M.face e (p u) (t u) (z u) a) := by
  have h : Measurable (fun u=>M.tip (p u) (t u) (z u) a) := by
    cases a with
    | space =>
      exact (Complex.continuous_ofReal.measurable.comp (M.trans_m hp ht hz)).mul
        (wave_m hz.snd ht)
    | gauss =>
      exact Measurable.ite ((measurableSet_singleton (0:Site)).preimage hz.fst)
        measurable_const ((M.primitive_m hp ht hz).div
          (Complex.continuous_ofReal.measurable.comp (M.waveNumber hz)))
    | test f => exact f.m.comp hz
  cases e
  · exact h
  · exact continuous_star.measurable.comp h

theorem face_cost {p : M.Path} (hp : M.inside p) {t : ℝ} (ht : t∈Icc (0:ℝ) M.T)
    (a : Tip) (e : Bool) :
    (∫⁻ z,‖M.face e p t z a‖ₑ^2 ∂photonLaw)≤M.pay M.lineCost p := by
  rw [lineCost,pay_linear]
  have c:=M.capacity_one
  have b:=M.size_one p
  have h:=M.AT_pos
  have g:=M.AC_pos
  cases a with
  | space =>
    simp only [←ofReal_norm_eq_enorm,face_norm,space_norm,←ENNReal.ofReal_pow (M.trans_nn _ _)]
    refine (M.transverse _ ⟨p.property t ht,hp t ht⟩).trans (ENNReal.ofReal_le_ofReal ?_)
    exact ((le_add_of_nonneg_left zero_le_one).trans
      (le_add_of_nonneg_right (mul_nonneg (by positivity : 0≤2*π) g.le))).trans
      (le_mul_of_one_le_right (zero_le_one.trans c) b)
  | gauss =>
    simp only [←ofReal_norm_eq_enorm,face_norm,gauss_norm,←ENNReal.ofReal_pow (M.coulomb_nn _ _ _)]
    refine (M.temporal p ht).trans (ENNReal.ofReal_le_ofReal ?_)
    exact mul_le_mul (le_add_of_nonneg_left (add_nonneg zero_le_one h.le))
      (le_add_of_nonneg_left zero_le_one) (M.B_nonneg p) (zero_le_one.trans c)
  | test f =>
    have hw (z : Photon) : ‖M.face e p t z (test f)‖ₑ=‖f.f z‖ₑ := by
      rw [←ofReal_norm_eq_enorm,face_norm,tip,ofReal_norm_eq_enorm]
    simp only [hw]
    exact f.paid.trans (ENNReal.one_le_ofReal.mpr (one_le_mul_of_one_le_of_one_le c b))

end Model

end UV.OpticalMoment

end

/-! Actual complex half-line products are retained through the time transform. Each orientation has one copy of a paired frequency label, with no restriction on coincidence at a hop. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.SectorPlane UV.NeutralTipPair UV.MovingChargedDepth

open Product

abbrev Modes4 (n : ℕ) := Modes Photon n

structure Bundle (n : ℕ) where
  ids : List (Fin n)
  tip : Fin n→Tip

namespace Model
variable (M : Model) {n : ℕ}

theorem width_c : Continuous M.width := continuous_const.mul
  (continuous_abs.rpow_const (p:=M.E.γ) (fun _=>Or.inr M.E.hg.le))

theorem primitive_c (p : M.Path) (z : Photon) : Continuous (fun t=>M.primitive p t z) := by
  have h : Continuous (M.aperture p) := M.width_c.comp p.val.continuous
  exact intervalIntegral.continuous_primitive (fun a b =>
    ((Complex.continuous_ofReal.comp (continuous_exp.comp (h.neg.mul (continuous_const (y:=‖M.momentum z.1‖))))).mul
      (UV.opening_fourier_wave_continuous z.2)).intervalIntegrable a b) 0

theorem face_c (e : Bool) (p : M.Path) (z : Photon) (a : Tip) :
    Continuous (fun t=>M.face e p t z a) := by
  have h : Continuous (fun t=>M.tip p t z a) := by
    cases a with
    | space =>
      have d : Continuous (fun t=>M.trans (p.val t) z) :=
        ((M.pulse_cont.comp p.val.continuous).mul (continuous_exp.comp
          (((M.width_c.comp p.val.continuous).mul (continuous_const (y:=‖M.momentum z.1‖))).neg))).mul continuous_const
      exact (Complex.continuous_ofReal.comp d).mul (UV.opening_fourier_wave_continuous _)
    | gauss =>
      by_cases u : z.1=0
      · simp only [tip,halfG,if_pos u]; exact continuous_const
      · simp only [tip,halfG,if_neg u]
        exact (M.primitive_c p z).div_const _
    | test => exact continuous_const
  cases e
  · exact h
  · exact continuous_star.comp h

def tips (e : Bool) (A : Bundle n) (p : M.Path) (t : ℝ) (z : Modes4 n) :=
  (A.ids.map fun i=>M.face e p t (z i) (A.tip i)).prod

def side (e : Bool) (A : Bundle n) (p : M.Path) : Side Photon ℝ n where
  labels := A.ids
  d t i z := ‖M.face e p t z (A.tip i)‖ₑ^2
  meas i := (M.face_m (p:=fun _=>p) measurable_const measurable_fst measurable_snd
    (A.tip i) e).enorm.pow_const (2:ℕ)

theorem side_small (e : Bool) (A : Bundle n) {p : M.Path} (hp : M.inside p) :
    (M.side e A p).small photonLaw M.slab (M.pay M.lineCost p) :=
  (ae_restrict_mem measurableSet_Ioc).mono fun _ h i _=>
    M.face_cost hp (Ioc_subset_Icc_self h) (A.tip i) e

theorem tips_sq (e : Bool) (A : Bundle n) (p : M.Path) (t : ℝ) (z : Modes4 n) :
    ‖M.tips e A p t z‖ₑ^2=(M.side e A p).pay t z := by
  unfold tips Side.pay factors
  simp only [side]
  induction A.ids with
  | nil => simp
  | cons i l ih => rw [List.map_cons,List.prod_cons,enorm_mul,mul_pow,ih,List.map_cons,List.prod_cons]

theorem tips_m {Ω : Type*} [MeasurableSpace Ω] {p : Ω→M.Path} {t : Ω→ℝ} {z : Ω→Modes4 n}
    (hp : Measurable p) (ht : Measurable t) (hz : Measurable z) (e : Bool) (A : Bundle n) :
    Measurable (fun a=>M.tips e A (p a) (t a) (z a)) := by
  unfold tips
  induction A.ids with
  | nil =>
    simp only [List.map_nil,List.prod_nil]
    exact measurable_const
  | cons i _ ih => exact (M.face_m hp ht ((measurable_pi_apply i).comp hz) (A.tip i) e).mul ih

theorem tips_c (e : Bool) (A : Bundle n) (p : M.Path) (z : Modes4 n) :
    Continuous (fun t=>M.tips e A p t z) := by
  unfold tips
  induction A.ids with
  | nil =>
    simp only [List.map_nil,List.prod_nil]
    exact continuous_const
  | cons i _ ih => exact (M.face_c e p (z i) (A.tip i)).mul ih

theorem tips_bound (A B : Bundle n) (p : M.Path) (t : ℝ) (z : Modes4 n) :
    ‖M.tips false A p t z*M.tips true B p t z‖ₑ≤
      root ((M.side false A p).pay t z*(M.side true B p).pay t z) := by
  apply root_le
  rw [enorm_mul,mul_pow,tips_sq,tips_sq]

end Model

end UV.OpticalMoment

end

/-! Local factors left after the independent photon and hop weights have been extracted. Time ordering, spin contractions, phases and any finite number of dressed columns can be multiplied before Fourier transformation. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.SectorPlane UV.NeutralTipPair UV.MovingChargedDepth

open Product
namespace Model
variable (M : Model)

abbrev Base (X : Type) (n : ℕ) := M.Path × X × Modes4 n
abbrev Point (X Y : Type) (n : ℕ) := M.Base X n × Y × Site

variable {Ω : Type} [MeasurableSpace Ω] (p : Ω→M.Path)

structure Mask where
  value : Ω→ℂ
  m : Measurable value
  order : Power
  local_bound : ∀ u,M.inside (p u)→‖value u‖ₑ≤M.pay order (p u)

namespace Mask
variable {M p}

def fixed (p : Ω→M.Path) (f : Ω→ℂ) (m : Measurable f)
    {C : ℝ} (h : 0≤C) (b : ∀ u,‖f u‖≤C) : M.Mask p where
  value := f
  m := m
  order := Power.const C h
  local_bound u _ := by
    rw [pay_const,←ofReal_norm_eq_enorm]
    exact ENNReal.ofReal_le_ofReal (b u)

def one (M : Model) (p : Ω→M.Path) : M.Mask p :=
  fixed p (fun _=>1) measurable_const zero_le_one (fun _=>norm_one.le)

def mul (f g : M.Mask p) : M.Mask p where
  value u := f.value u*g.value u
  m := f.m.mul g.m
  order := f.order.times g.order
  local_bound u h := by
    rw [enorm_mul,pay_times]
    exact mul_le_mul' (f.local_bound u h) (g.local_bound u h)

def restrict (f : M.Mask p) {A : Set Ω} (h : MeasurableSet A) : M.Mask p where
  value := A.indicator f.value
  m := f.m.indicator h
  order := f.order
  local_bound u a := by
    by_cases b : u∈A
    · rw [indicator_of_mem b]
      exact f.local_bound u a
    · rw [indicator_of_notMem b,enorm_zero]
      exact zero_le _

def pull {Y : Type} [MeasurableSpace Y] (f : M.Mask p) {g : Y→Ω} (h : Measurable g) :
    M.Mask (p ∘ g) where
  value := f.value ∘ g
  m := f.m.comp h
  order := f.order
  local_bound u := f.local_bound (g u)

end Mask

def clip (t : ℝ) := min M.T (max 0 t)
theorem clip_in (t : ℝ) : M.clip t∈Icc (0:ℝ) M.T :=
  ⟨le_min M.ht.le (le_max_left _ _),min_le_left _ _⟩
theorem clip_self {t : ℝ} (h : t∈Icc (0:ℝ) M.T) : M.clip t=t := by
  rw [clip,max_eq_right h.1,min_eq_right h.2]
theorem clip_m : Measurable M.clip := (continuous_const.min (continuous_const.max continuous_id)).measurable

def flight (φ : Ω→ℝ→ℂ) (k : Ω→Site) (i j : Bool) (t s : Ω→ℝ) (u : Ω) :=
  M.G (p u) (φ u) (k u) i j (M.clip (t u)) (M.clip (s u))

theorem flight_price (φ : Ω→ℝ→ℂ) (k : Ω→Site) (i j : Bool) (t s : Ω→ℝ)
    (hp : Measurable p) (hk : Measurable k) (ht : Measurable t) (hs : Measurable s)
    (m : Measurable (Function.uncurry φ)) (c : ∀ u,Continuous (φ u)) (h : ∀ u t,‖φ u t‖=1) :
    ∃ H : M.Mask p,H.value=M.flight p φ k i j t s := by
  obtain ⟨C,hC,b⟩:=M.dressed_bound
  refine ⟨⟨M.flight p φ k i j t s,
    M.G_m hp hk m c i j (M.clip_m.comp ht) (M.clip_m.comp hs),Power.linear C hC.le,?_⟩,rfl⟩
  intro u a
  rw [pay_linear,←ofReal_norm_eq_enorm]
  exact ENNReal.ofReal_le_ofReal (b _ a _ (c u) (h u) (k u) i j _ (M.clip_in _) _ (M.clip_in _))

end Model

end UV.OpticalMoment

end

/-! A translated Wilson symbol factors exactly as one optical pulse per transverse leg and a residual charged entry. Unit vectors may depend on the discrete momenta. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.SectorPlane UV.NeutralTipPair UV.MovingChargedDepth

open Product
namespace Model
variable (M : Model)

open UV.FixedShell
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X : Type} [MeasurableSpace X] {n d : ℕ}

def residual (F : Spatial→E) (L : E→L[ℝ] ℂ) (r : ℝ) (u : Directions d) (x : Spatial) : ℂ :=
  L (M.loss r • mark F u (M.pulse r • x))

theorem residual_exact (F : Spatial→E) (h : ContDiff ℝ ∞ F)
    (L : E→L[ℝ] ℂ) (r : ℝ) (u : Directions d) (x : Spatial) :
    L (mark (M.zoomSymbol F r) u x)=(M.pulse r:ℂ)^d*M.residual F L r u x := by
  rw [M.zoom_mark F h,mul_comm, mul_smul,map_smul,Complex.real_smul,Complex.ofReal_pow]
  rfl

theorem residual_bound (F : Spatial→E) (h : ContDiff ℝ ∞ F)
    (L : E→L[ℝ] ℂ) {D : ℝ}
    (b : ∀ r (u : Directions d) x,‖mark (M.zoomSymbol F r) u x‖≤D*M.envelope r x*M.pulse r^d)
    {r : ℝ} (a : 0<r) (u : Directions d) (x : Spatial) :
    ‖M.residual F L r u x‖≤(‖L‖*D)*M.envelope r x := by
  have g:=(L.le_opNorm (mark (M.zoomSymbol F r) u x)).trans
    (mul_le_mul_of_nonneg_left (b r u x) (norm_nonneg _))
  rw [M.residual_exact F h,norm_mul,norm_pow,Complex.norm_real,
    Real.norm_of_nonneg (M.pulse_pos a).le,mul_comm] at g
  exact le_of_mul_le_mul_right (g.trans_eq (by ring)) (pow_pos (M.pulse_pos a) d)

theorem residual_cont (F : Spatial→E) (h : ContDiff ℝ ∞ F)
    (L : E→L[ℝ] ℂ) (u : Directions d) :
    Continuous (fun q : ℝ × Spatial=>L (mark F u (M.pulse q.1 • q.2))) := by
  have f : ContDiff ℝ d F := h.of_le (by exact_mod_cast le_top)
  have c : Continuous (mark F u) :=
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin d=>Spatial) E
      (fun j=>(u j).val)).continuous.comp f.continuous_iteratedFDeriv'
  exact L.continuous.comp (c.comp ((M.pulse_cont.comp continuous_fst).smul continuous_snd))

theorem residual_m {Ω J : Type} [MeasurableSpace Ω] [MeasurableSpace J]
    [Countable J] [MeasurableSingletonClass J] (F : Spatial→E) (h : ContDiff ℝ ∞ F)
    (L : E→L[ℝ] ℂ) (u : J→Directions d) {r : Ω→ℝ} {x : Ω→Spatial} {i : Ω→J}
    (hr : Measurable r) (hx : Measurable x) (hi : Measurable i) :
    Measurable (fun q=>M.residual F L (r q) (u (i q)) (x q)) := by
  have c : Measurable (fun z : J × ℝ × Spatial=>L (mark F (u z.1) (M.pulse z.2.1 • z.2.2))) :=
    measurable_from_prod_countable_left fun j=>(M.residual_cont F h L (u j)).measurable
  have m : Measurable M.loss := (M.pulse_cont.measurable.inv).pow_const _
  simp only [residual,map_smul]
  exact (m.comp hr).smul (c.comp (hi.prodMk (hr.prodMk hx)))

structure Vertex (X : Type) [MeasurableSpace X] (n : ℕ) where
  value : M.Point X ℝ n→ℂ
  m : Measurable value
  shift : M.Base X n→Spatial
  c : ℝ
  nn : 0≤c
  spatial : ∀ q : M.Base X n,∀ t∈Icc (0:ℝ) M.T,∀ k : Site,
    ‖value (q,t,k)‖≤c*M.envelope (q.1.val t) (M.momentum k+shift q)

def chord (F : Spatial→E) (L : E→L[ℝ] ℂ) (s : M.Base X n→Spatial)
    (u : M.Base X n→Directions d) (q : M.Point X ℝ n) : ℂ :=
  M.residual F L (q.1.1.val q.2.1) (u q.1) (M.momentum q.2.2+s q.1)

theorem vertex_rule {J : Type} [MeasurableSpace J] [Countable J] [MeasurableSingletonClass J]
    {i : M.Base X n→J} (hi : Measurable i) (u : J→Directions d)
    {s : M.Base X n→Spatial} (hs : Measurable s) (F : Spatial→E) (h : ContDiff ℝ ∞ F)
    (L : E→L[ℝ] ℂ)
    (b : ∃ D : ℝ,0≤D ∧ ∀ r (w : Directions d) x,‖mark (M.zoomSymbol F r) w x‖≤D*M.envelope r x*M.pulse r^d) :
    ∃ H : M.Vertex X n,H.value=M.chord F L s (u ∘ i) := by
  obtain ⟨D,hD,g⟩:=b
  refine ⟨⟨M.chord F L s (u ∘ i),?_,s,‖L‖*D,mul_nonneg (norm_nonneg _) hD,?_⟩,rfl⟩
  · exact M.residual_m F h L u
      (M.eval_m measurable_fst.fst measurable_snd.fst)
      (((measurable_of_countable M.momentum).comp measurable_snd.snd).add (hs.comp measurable_fst))
      (hi.comp measurable_fst)
  · intro q t ht k
    exact M.residual_bound F h L g (q.1.property t ht) _ _

end Model

end UV.OpticalMoment

end

/-! The same translated vertex may be used as a local contact, as the distinguished unsplit trace hop, or on either side of a split endpoint. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.SectorPlane UV.NeutralTipPair UV.MovingChargedDepth

open Product
namespace Model
variable (M : Model)

variable {X : Type} [MeasurableSpace X] {n : ℕ}

theorem vertex_local (H : M.Vertex X n) (q : M.Base X n) (t : ℝ) (ht : t∈Icc (0:ℝ) M.T)
    (k : Site) : ‖H.value (q,t,k)‖≤H.c*M.loss (q.1.val t) :=
  (H.spatial q t ht k).trans (mul_le_mul_of_nonneg_left (M.local_bound _ _) H.nn)

theorem vertex_trace (H : M.Vertex X n) :
    ∃ C : ℝ,0≤C ∧ ∀ q : M.Base X n,M.inside q.1→∀ t∈Icc (0:ℝ) M.T,
      (∫⁻ k,‖H.value (q,t,k)‖ₑ ∂Measure.count)≤ENNReal.ofReal (C*M.demand q.1 t) := by
  obtain ⟨C,h,b⟩:=M.trace_price
  refine ⟨H.c*C,mul_nonneg H.nn h,?_⟩
  intro q hp t ht
  obtain ⟨s,u⟩:=b _ (M.inside_point hp ht) (H.shift q)
  have a:=s.mul_left H.c
  rw [lintegral_count]
  simp only [←ofReal_norm_eq_enorm]
  refine (ENNReal.tsum_le_tsum fun k=>ENNReal.ofReal_le_ofReal (H.spatial q t ht k)).trans ?_
  rw [←ENNReal.ofReal_tsum_of_nonneg (fun _=>mul_nonneg H.nn (M.envelope_nn _ _)) a,
    tsum_mul_left,mul_assoc]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left u H.nn)

def localValue (H : Option (M.Vertex X n)) (q : M.Point X ℝ n) : ℂ :=
  match H with
  | none=>1
  | some h=>h.value q

def localPrice (H : Option (M.Vertex X n)) :=
  match H with
  | none=>(1:ℝ)
  | some h=>h.c

theorem price_pos (H : Option (M.Vertex X n)) : 0≤M.localPrice H := by
  cases H with
  | none=>exact zero_le_one
  | some h=>exact h.nn

theorem local_m (H : Option (M.Vertex X n)) : Measurable (M.localValue H) := by
  cases H with
  | none=>exact measurable_const
  | some h=>exact h.m

theorem local_point (H : Option (M.Vertex X n)) (q : M.Base X n) (h : M.inside q.1)
    {t : ℝ} (ht : t∈Icc (0:ℝ) M.T) (k : Site) :
    ‖M.localValue H (q,t,k)‖≤M.localPrice H*M.loss (q.1.val t) := by
  cases H with
  | some a=>exact M.vertex_local a q t ht k
  | none=>
    rw [localValue,localPrice,norm_one,one_mul,loss]
    exact one_le_pow₀ (one_le_inv₀ (M.pulse_pos (q.1.property t ht)) |>.mpr
      (M.comparison (M.inside_point h ht)).2.2)

theorem local_visit (H : Option (M.Vertex X n)) (q : M.Base X n) (h : M.inside q.1)
    {t : ℝ} (ht : t∈Icc (0:ℝ) M.T) (k : Site) :
    ‖M.localValue H (q,t,k)‖ₑ≤ENNReal.ofReal (M.localPrice H*M.demand q.1 t) := by
  rw [←ofReal_norm_eq_enorm]
  exact ENNReal.ofReal_le_ofReal ((M.local_point H q h ht k).trans
    (mul_le_mul_of_nonneg_left (M.loss_le (M.inside_point h ht)) (M.price_pos H)))

theorem local_square (H : Option (M.Vertex X n)) (q : M.Base X n) (h : M.inside q.1)
    {t : ℝ} (ht : t∈Icc (0:ℝ) M.T) (k : Site) :
    ‖M.localValue H (q,t,k)‖ₑ^2≤ENNReal.ofReal (M.localPrice H^2*M.demand q.1 t) := by
  rw [←ofReal_norm_eq_enorm,←ENNReal.ofReal_pow (norm_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  refine (pow_le_pow_left₀ (norm_nonneg _) (M.local_point H q h ht k) 2).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left (M.loss_square (M.inside_point h ht)) (sq_nonneg _)

end Model

end UV.OpticalMoment

end

/-! Keep one spatial mode as a carrier variable. Local factors give uniform bounds, and exactly one other factor in a trace or packet pairing pays the counting measure. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.SectorPlane UV.NeutralTipPair UV.MovingChargedDepth

open Product
namespace Model
variable (M : Model)

def spend (a : Bool) (f : Site→ℂ) (w : ℝ≥0∞) : Prop :=
  if a then (∫⁻ k,‖f k‖ₑ ∂Measure.count)≤w else ∀ k,‖f k‖ₑ≤w

theorem spend_mul {a : Bool} {f g : Site→ℂ} {u v : ℝ≥0∞}
    (h : spend a f u) (q : spend false g v) :
    spend a (fun k=>f k*g k) (u*v) := by
  have b : ∀ k,‖g k‖ₑ≤v:=q
  cases a
  · have l : ∀ k,‖f k‖ₑ≤u:=h
    change ∀ k,‖f k*g k‖ₑ≤u*v
    intro k
    rw [enorm_mul]
    exact mul_le_mul' (l k) (b k)
  · have r : (∫⁻ k,‖f k‖ₑ ∂Measure.count)≤u:=h
    change (∫⁻ k,‖f k*g k‖ₑ ∂Measure.count)≤u*v
    rw [lintegral_count] at r ⊢
    simp only [enorm_mul]
    refine le_trans ?_ (mul_le_mul' r (le_refl v))
    rw [←ENNReal.tsum_mul_right]
    exact ENNReal.tsum_le_tsum (fun k=>mul_le_mul' le_rfl (b k))

theorem spend_const {a : Bool} {f : Site→ℂ} {u : ℝ≥0∞} (h : spend a f u) (c : ℂ)
    {w : ℝ≥0∞} (b : ‖c‖ₑ≤w) :
    spend a (fun k=>f k*c) (u*w) :=
  spend_mul (g:=fun _=>c) h (show ∀ _ : Site,‖c‖ₑ≤w from fun _=>b)

variable {X Y Z : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    {n : ℕ} {l r j k : List (Fin n)} {ν : Measure Y} {ρ : Measure Z} [SFinite ν] [SFinite ρ]

def Block (a : Bool) (l r : List (Fin n)) (ν : Measure Y) [SFinite ν]
    (F : M.Point X Y n→ℂ) :=
  Measurable F ∧ ∃ P : Power,∀ p : M.Path,M.inside p→∀ x : X,
    ∃ W : Y→Modes4 n→ℝ≥0∞, Word photonLaw (M.pay M.lineCost p) l r (M.pay P p) ν W ∧
      ∀ z,∀ᵐ y ∂ν,spend a (fun k=>F ((p,x,z),y,k)) (W y z)

variable {M} {F : M.Point X Y n→ℂ} {A : M.Point X Z n→ℂ} {a : Bool}

theorem Block.join (h : M.Block a l r ν F) (g : M.Block false j k ρ A) :
    M.Block a (l++j) (r++k) (ν.prod ρ)
      (fun q : M.Point X (Y×Z) n=>F (q.1,q.2.1.1,q.2.2)*A (q.1,q.2.1.2,q.2.2)) := by
  obtain ⟨m,P,hP⟩:=h
  obtain ⟨d,Q,hQ⟩:=g
  refine ⟨(m.comp (measurable_fst.prodMk (measurable_snd.fst.fst.prodMk measurable_snd.snd))).mul
    (d.comp (measurable_fst.prodMk (measurable_snd.fst.snd.prodMk measurable_snd.snd))),
    P.times Q,?_⟩
  intro p hp x
  obtain ⟨W,w,f⟩:=hP p hp x
  obtain ⟨U,u,v⟩:=hQ p hp x
  rw [pay_times]
  refine ⟨_,w.join u,?_⟩
  intro z
  filter_upwards [(Measure.quasiMeasurePreserving_fst (μ:=ν) (ν:=ρ)).ae (f z),
    (Measure.quasiMeasurePreserving_snd (μ:=ν) (ν:=ρ)).ae (v z)] with y b c
  exact spend_mul b c

theorem Block.attach (h : M.Block a l r ν F) (G : M.Mask (fun q : M.Point X Y n=>q.1.1)) :
    M.Block a l r ν (fun q=>F q*G.value q) := by
  obtain ⟨m,P,hP⟩:=h
  refine ⟨m.mul G.m,G.order.times P,?_⟩
  intro p hp x
  obtain ⟨W,w,f⟩:=hP p hp x
  rw [pay_times]
  refine ⟨_,w.fixed (M.pay G.order p),?_⟩
  intro z
  filter_upwards [f z] with y h
  rw [mul_comm]
  exact spend_mul (g:=fun k=>G.value ((p,x,z),y,k)) h
    (show ∀ k,‖G.value ((p,x,z),y,k)‖ₑ≤M.pay G.order p from fun k=>G.local_bound _ hp)

end Model

end UV.OpticalMoment

end

