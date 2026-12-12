import UV.OpticalAnnulusLaw

/-! The finite Fock block in occupation coordinates. In the basis of
singular vectors each even pair hop changes a local empty slot to a
double occupation or back. Both single occupations have energy m. The
two local changes have even fermion parity and carry no spectator sign.
No radial variables are copied when the tensor product is taken. -/
noncomputable section
namespace UV.OpticalPairVolume.Tensor
open MeasureTheory Real Set Filter UV.SectorPlane
open scoped Topology

inductive Occupation
  | empty
  | particle
  | hole
  | double
  deriving DecidableEq, Fintype

open Occupation

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {m T : ℝ} {b : ι → ℝ → ℝ}

def localRate (m B : ℝ) (a : Occupation → ℝ) : Occupation → ℝ
  | empty => B * a double
  | particle => -m * a particle
  | hole => -m * a hole
  | double => B * a empty - 2*m * a double

def rate (m : ℝ) (b : ι → ℝ → ℝ) (t : ℝ) (ψ : (ι → Occupation) → ℝ) (z : ι → Occupation) :=
  ∑ i, localRate m (b i t) (fun o => ψ (Function.update z i o)) (z i)

def component {B : ℝ → ℝ} (x : PairEvolution m T B) : Occupation → ℝ → ℝ
  | empty => x.vacuum
  | particle | hole => fun _ => 0
  | double => x.pair

def amplitude (x : ∀ i, PairEvolution m T (b i)) (t : ℝ) (z : ι → Occupation) :=
  ∏ i, component (x i) (z i) t

omit [DecidableEq ι] in
theorem tensor_initial (x : ∀ i, PairEvolution m T (b i)) (z : ι → Occupation) :
    amplitude x 0 z = if z = fun _ => empty then 1 else 0 := by
  split
  · next h => simp [h,amplitude,component,PairEvolution.vacuum_zero]
  · next h =>
      obtain ⟨i,hi⟩ := Function.ne_iff.mp h
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      cases hzi : z i <;> simp [component,PairEvolution.pair_zero]
      exact (hi hzi).elim

private theorem updated (x : ∀ i, PairEvolution m T (b i)) (z : ι → Occupation)
    (t : ℝ) (i : ι) (o : Occupation) :
    amplitude x t (Function.update z i o) =
      (∏ j ∈ Finset.univ.erase i, component (x j) (z j) t) * component (x i) o t := by
  unfold amplitude
  rw [←Finset.prod_erase_mul _ _ (Finset.mem_univ i),Function.update_self]
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]

/-- Exact Schrödinger equation in Euclidean time on the full finite
occupation basis, including the singly occupied spectator rows. -/
theorem tensor_evolution (x : ∀ i, PairEvolution m T (b i)) (z : ι → Occupation) :
    ContinuousOn (fun t => amplitude x t z) (Icc 0 T) ∧
    ∀ t ∈ Ioo 0 T, HasDerivAt (fun s => amplitude x s z) (rate m b t (amplitude x t) z) t := by
  constructor
  · refine continuousOn_finset_prod _ fun i _ => ?_
    cases z i
    · exact (x i).continuous_vacuum
    · exact continuousOn_const
    · exact continuousOn_const
    · exact (x i).continuous_pair
  intro t ht
  let c := fun i => localRate m (b i t) (fun o => component (x i) o t) (z i)
  have hd (i : ι) (_ : i ∈ Finset.univ) : HasDerivAt (component (x i) (z i)) (c i) t := by
    dsimp only [c]
    cases z i
    · exact (x i).deriv_vacuum t ht
    · simpa only [localRate,component,mul_zero] using hasDerivAt_const t (0:ℝ)
    · simpa only [localRate,component,mul_zero] using hasDerivAt_const t (0:ℝ)
    · exact (x i).deriv_pair t ht
  apply (HasDerivAt.fun_finset_prod hd).congr_deriv
  apply Finset.sum_congr rfl
  intro i _
  dsimp only [c,smul_eq_mul]
  cases z i <;> simp only [localRate,updated] <;> ring

def hop (v κ α L : ℝ) (d : ℕ) (r : RadialHistory T) (n : OrderedHopWinding) (t : ℝ) :=
  opticalHop v κ α d (orderedTorusMomentum (fun _ => 2*π/L) n) (r.val t)

theorem hop_cont (v κ α L : ℝ) (d : ℕ) (r : RadialHistory T) (n : OrderedHopWinding) :
    ContinuousOn (hop v κ α L d r n) (Icc 0 T) := by
  have p := r.val.continuous.continuousOn.rpow_const (p := α) fun t ht => Or.inl (r.property t ht).ne'
  exact continuousOn_const.mul (continuous_exp.comp_continuousOn ((continuousOn_const.mul p).mul continuousOn_const).neg)

def cutoff (m v κ α L : ℝ) (d N : ℕ) (s : Finset OrderedHopWinding) (r : RadialHistory T) :=
  (∏ n ∈ s, modeVacuum m T v κ α L d r.val n)^N

/-- For any finite spin multiplicity and any finite mode cutoff, the
vacuum entry is computed by evolving the full tensor on the same path. -/
theorem cutoff_fock (hT : 0<T) (m v κ α L : ℝ) (d N : ℕ)
    (s : Finset OrderedHopWinding) (r : RadialHistory T) :
    let B := fun i : Fin N × ↥s => hop v κ α L d r i.2.val
    ∃ ψ : ℝ → ((Fin N × ↥s) → Occupation) → ℝ,
      (∀ z, ψ 0 z = if z = fun _ => empty then 1 else 0) ∧
      (∀ z, ContinuousOn (fun t => ψ t z) (Icc 0 T) ∧
        ∀ t ∈ Ioo 0 T, HasDerivAt (fun w => ψ w z) (rate m B t (ψ t) z) t) ∧
      ψ T (fun _ => empty) = cutoff m v κ α L d N s r := by
  intro B
  choose x hx using fun i : Fin N × ↥s => continuous_pair_evolution (m:=m) hT.le
    (b:=B i) (hop_cont v κ α L d r i.2.val)
  refine ⟨amplitude x,tensor_initial x,tensor_evolution x,?_⟩
  have e (i : Fin N × ↥s) : (x i).vacuum T = modeVacuum m T v κ α L d r.val i.2.val :=
    congrArg Prod.fst (hx i T (right_mem_Icc.mpr hT.le)).2
  simp only [amplitude,component,e,Fintype.prod_prod_type,Finset.prod_const,Finset.card_univ,
    Fintype.card_fin,cutoff]
  rw [Finset.prod_subtype s (fun _ => Iff.rfl)]


open private mono_of_rate from UV.OpticalPairVolume
open private positive_min measurable_mode pathVacuum_one_le from UV.OpticalVolumeRadial

private theorem cone {B : ℝ → ℝ} (P : PairEvolution m T B) (hm : 0<m)
    (hb : ∀ t ∈ Ioo 0 T, 0 ≤ B t) {t : ℝ} (ht : t ∈ Icc 0 T) :
    P.pair t ≤ P.vacuum t := by
  have der (u : ℝ) (hu : u∈Ioo 0 T) :
      HasDerivAt (fun s => P.vacuum s^2 - P.pair s^2) (4*m*P.pair u^2) u := by
    convert ((P.deriv_vacuum u hu).pow 2).sub ((P.deriv_pair u hu).pow 2) using 1
    ring
  have mono := mono_of_rate ((P.continuous_vacuum.pow 2).sub (P.continuous_pair.pow 2))
    der (fun _ _ => by positivity)
  have h := mono (left_mem_Icc.mpr (ht.1.trans ht.2)) ht ht.1
  simp only [P.vacuum_zero,P.pair_zero] at h
  nlinarith [(P.positive_slot hm.le hb ht).1]

/-- The logarithm of the one-slot vacuum is superlinear under scaling
of the hop. This bounds any number of identical copies on the same
path by a single copy at the scaled coupling. -/
theorem copy_bound {B : ℝ → ℝ} (P : PairEvolution m T B) {N : ℕ} (hN : 0<N)
    (Q : PairEvolution m T (fun t => N * B t)) (hm : 0<m) (hT : 0≤T)
    (hb : ∀ t ∈ Ioo 0 T, 0 ≤ B t) :
    P.vacuum T ^ N ≤ Q.vacuum T := by
  have hn : 1 ≤ (N:ℝ) := by exact_mod_cast hN
  have hq (t : ℝ) (ht : t∈Ioo 0 T) := mul_nonneg (Nat.cast_nonneg (α:=ℝ) N) (hb t ht)
  let W := fun t => Q.pair t*P.vacuum t - Q.vacuum t*P.pair t
  have der (u : ℝ) (hu : u∈Ioo 0 T) :
      HasDerivAt (fun s => exp (2*m*s)*W s)
        (exp (2*m*u)*((N-1)*B u)*(Q.vacuum u*P.vacuum u - Q.pair u*P.pair u)) u := by
    have d := ((hasDerivAt_id u).const_mul (2*m)).exp
    convert d.mul (((Q.deriv_pair u hu).mul (P.deriv_vacuum u hu)).sub
      ((Q.deriv_vacuum u hu).mul (P.deriv_pair u hu))) using 1
    simp only [id_eq,Pi.sub_apply,Pi.mul_apply]
    ring
  have cw : ContinuousOn W (Icc 0 T) := (Q.continuous_pair.mul P.continuous_vacuum).sub
    (Q.continuous_vacuum.mul P.continuous_pair)
  have mono := mono_of_rate (show ContinuousOn (fun s => exp (2*m*s)*W s) (Icc 0 T)
    from (show Continuous (fun s => exp (2*m*s)) by fun_prop).continuousOn.mul cw) der (by
      intro u hu
      have h := Ioo_subset_Icc_self hu
      exact mul_nonneg (mul_nonneg (exp_nonneg _) (mul_nonneg (sub_nonneg.mpr hn) (hb u hu)))
        (sub_nonneg.mpr (mul_le_mul (cone Q hm hq h) (cone P hm hb h)
          (P.positive_slot hm.le hb h).2 (zero_le_one.trans (Q.positive_slot hm.le hq h).1))))
  have hw (u : ℝ) (hu : u∈Ioo 0 T) : 0 ≤ W u := by
    have hi := mono (left_mem_Icc.mpr hT) (Ioo_subset_Icc_self hu) hu.1.le
    have hz : W 0 = 0 := by simp [W,Q.pair_zero,P.pair_zero]
    simp only [hz,mul_zero] at hi
    exact nonneg_of_mul_nonneg_right hi (exp_pos _)
  have pp (t) (ht : t∈Icc 0 T) := zero_lt_one.trans_le (P.positive_slot hm.le hb ht).1
  have qp (t) (ht : t∈Icc 0 T) := zero_lt_one.trans_le (Q.positive_slot hm.le hq ht).1
  have dl (u : ℝ) (hu : u∈Ioo 0 T) :
      HasDerivAt (fun s => log (Q.vacuum s) - N*log (P.vacuum s))
        ((N:ℝ)*B u*W u/(Q.vacuum u*P.vacuum u)) u := by
    have pu := pp u (Ioo_subset_Icc_self hu)
    have qu := qp u (Ioo_subset_Icc_self hu)
    convert ((Q.deriv_vacuum u hu).log qu.ne').sub
      (((P.deriv_vacuum u hu).log pu.ne').const_mul (N:ℝ)) using 1
    dsimp [W]
    field_simp
  have h := mono_of_rate ((Q.continuous_vacuum.log (fun t ht => (qp t ht).ne')).sub
    (continuousOn_const.mul (P.continuous_vacuum.log (fun t ht => (pp t ht).ne')))) dl
    (fun t ht => div_nonneg (mul_nonneg (hq t ht) (hw t ht))
      (mul_pos (qp t (Ioo_subset_Icc_self ht)) (pp t (Ioo_subset_Icc_self ht))).le)
  have hl := h (left_mem_Icc.mpr hT) (right_mem_Icc.mpr hT) hT
  simp only [P.vacuum_zero,Q.vacuum_zero,log_one,mul_zero,sub_zero] at hl
  exact (log_le_log_iff (pow_pos (pp T (right_mem_Icc.mpr hT)) N)
    (qp T (right_mem_Icc.mpr hT))).mp (by rw [log_pow]; exact sub_nonneg.mp hl)

theorem slot_copies (hm : 0<m) (hT : 0≤T) (v κ α L : ℝ) (d : ℕ) {N : ℕ}
    (hN : 0<N) (r : RadialHistory T) (n : OrderedHopWinding) :
    modeVacuum m T v κ α L d r.val n ^ N ≤ modeVacuum m T (N*v) κ α L d r.val n := by
  let B := hop v κ α L d r n
  have hc : ContinuousOn B (Icc 0 T) := hop_cont v κ α L d r n
  obtain ⟨P,hp⟩ := continuous_pair_evolution (m:=m) hT hc
  obtain ⟨Q,hq⟩ := continuous_pair_evolution (m:=m) hT ((continuousOn_const (c:=(N:ℝ))).mul hc)
  have e : hop ((N:ℝ)*v) κ α L d r n = fun t => (N:ℝ)*B t := by
    funext t
    simp only [B,hop,opticalHop,abs_mul,Nat.abs_cast,mul_assoc]
  change (timeOrderedSlot m B T).1 ^ N ≤ (timeOrderedSlot m (hop _ _ _ _ _ _ _) T).1
  rw [e,←(hp T (right_mem_Icc.mpr hT)).2,←(hq T (right_mem_Icc.mpr hT)).2]
  exact copy_bound P hN Q hm hT (by intro t _; dsimp [B,hop,opticalHop]; positivity)

end UV.OpticalPairVolume.Tensor
