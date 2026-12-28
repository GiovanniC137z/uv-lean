import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import UV.MovingSeamTrace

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
  rw [←lintegral_prod_symm' _ A.um,lintegral_prod_of_measurable _ A.um]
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

/-! Absolute integration over an entire independent real carrier variable. The time endpoints are split only after the two Fourier transforms, and Parseval recovers the sewn value. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.OpticalMoment
open scoped ComplexInnerProductSpace ComplexConjugate ENNReal
open Real

set_option maxHeartbeats 1600000

namespace Product

open UV.MovingChargedDepth

def port (T : ℝ) (f g : ℝ→ℂ) (ξ : ℝ) :=
  (intervalAmplitude 0 T f (-ξ)*intervalAmplitude 0 T g ξ)/((2*π:ℝ):ℂ)

def proper (f : ℝ→ℂ) := Measurable f ∧ ∃ C : ℝ, ∀ t, ‖f t‖≤C
abbrev times (T : ℝ) := (volume : Measure ℝ).restrict (Ioc 0 T)

theorem proper_sq {f : ℝ→ℂ} (h : proper f) (T : ℝ) :
    Integrable (fun s=>‖f s‖^2) (times T) := by
  obtain ⟨m,C,b⟩ := h
  apply Integrable.of_bound (m.norm.pow_const (2:ℕ)).aestronglyMeasurable (C^2)
  exact ae_of_all _ fun s => (Real.norm_of_nonneg (sq_nonneg _)).trans_le
    (pow_le_pow_left₀ (norm_nonneg _) (b s) 2)

theorem square_real {f : ℝ→ℂ} (h : proper f) {T : ℝ} {a : ℝ→ℝ≥0∞}
    (b : ∀ᵐ s ∂times T, ‖f s‖ₑ^2 ≤ a s) :
    ENNReal.ofReal (∫ s,‖f s‖^2 ∂times T) ≤ ∫⁻ s,a s ∂times T := by
  rw [ofReal_integral_eq_lintegral_ofReal (proper_sq h T) (ae_of_all _ fun _=>sq_nonneg _)]
  apply lintegral_mono_ae
  filter_upwards [b] with s hs
  rwa [ENNReal.ofReal_pow (norm_nonneg _),ofReal_norm_eq_enorm]

theorem port_sewn {T : ℝ} (ht : 0<T) {f g : ℝ→ℂ} (p : proper f) (q : proper g) :
    Integrable (port T f g) ∧ (∫ ξ,port T f g ξ)=∫ s,f s*g s ∂times T := by
  obtain ⟨m,M,h⟩:=p
  obtain ⟨n,N,k⟩:=q
  obtain ⟨i,e,_⟩:=charged_seam_trace ht f g m n M N h k
  refine ⟨i.div_const _,?_⟩
  unfold port
  rw [integral_div,e,mul_div_cancel_left₀ _ (by exact_mod_cast (by positivity : (2*π:ℝ)≠0))]

theorem port_pay {T : ℝ} (ht : 0<T) {f g : ℝ→ℂ} (p : proper f) (q : proper g)
    {a b : ℝ→ℝ≥0∞} (h : ∀ᵐ s ∂times T, ‖f s‖ₑ^2≤a s) (k : ∀ᵐ s ∂times T, ‖g s‖ₑ^2≤b s) :
    (∫⁻ ξ,‖port T f g ξ‖ₑ)≤root ((∫⁻ s,a s ∂times T)*(∫⁻ s,b s ∂times T)) := by
  have ia:=square_real p h
  have ib:=square_real q k
  rw [←ofReal_integral_norm_eq_lintegral_enorm (port_sewn ht p q).1]
  apply root_le
  refine le_trans ?_ (mul_le_mul' ia ib)
  rw [←ENNReal.ofReal_pow (integral_nonneg (fun _=>norm_nonneg _)),←ENNReal.ofReal_mul
    (integral_nonneg fun _=>sq_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  obtain ⟨m,M,u⟩:=p
  obtain ⟨n,N,v⟩:=q
  have bnd:= (charged_seam_trace ht f g m n M N u v).2.2
  have A : 0≤∫ s,‖f s‖^2 ∂times T := integral_nonneg fun _=>sq_nonneg _
  have B : 0≤∫ s,‖g s‖^2 ∂times T := integral_nonneg fun _=>sq_nonneg _
  have bound : (∫ ξ,‖port T f g ξ‖) ≤
      sqrt (∫ s,‖f s‖^2 ∂times T) * sqrt (∫ s,‖g s‖^2 ∂times T) := by
    simp_rw [port,norm_div,Complex.norm_real,Real.norm_of_nonneg
      (show 0≤2*π by positivity)]
    rw [integral_div]
    exact bnd
  exact (pow_le_pow_left₀ (integral_nonneg (fun _=>norm_nonneg _)) bound 2).trans_eq
    (by rw [mul_pow,sq_sqrt A,sq_sqrt B])

end Product

end UV.OpticalMoment

end

