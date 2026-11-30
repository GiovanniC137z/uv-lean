import UV.ThermalPairPhysicalModeWick
import UV.ThermalPairCARTraceOrdered

/-! The charged factor in the standing-mode Wick coefficient is the
actual ordered CAR trace on the joint free space. The spectator photons
contribute exactly their free partition function. -/
noncomputable section
namespace UV.ThermalPair.PhotonTrace
open Smeared Smeared.Interaction Real
open scoped NNReal

private theorem photon_slice_heat {s : ℝ} (hs : 0≤s) (d m : ℝ)
    (p : PhotonOccupation) (x y : MatterOccupation) (c : ℂ)
    (eq : ∀ S : ChargedOccupation, x (S,p)=c*y (S,0)) (S : ChargedOccupation) :
    CARTrace.freeHeat hs d m x (S,p)=
      (CARTrace.boltzmann s d m (∅,p):ℂ)*c*CARTrace.freeHeat hs d m y (S,0) := by
  rw [CARTrace.freeHeat_apply,CARTrace.freeHeat_apply,boltzmann_split,Complex.ofReal_mul,eq S]
  ring

private theorem photon_weight_add (s t d m : ℝ) (p : PhotonOccupation) :
    (CARTrace.boltzmann (s+t) d m (∅,p):ℂ)=
      (CARTrace.boltzmann s d m (∅,p):ℂ)*(CARTrace.boltzmann t d m (∅,p):ℂ) := by
  rw [←Complex.ofReal_mul]
  unfold CARTrace.boltzmann
  rw [←exp_add]
  congr 2
  ring

private theorem current_word_slice (d m : ℝ) :
    ∀ {n : ℕ} (A : Fin n → CARTrace.Op) (_hA : ∀ i, Fiber (A i))
      (u : Fin n → ℝ) (hu : ∀ i, 0≤u i) (p : PhotonOccupation) (x y : MatterOccupation) (c : ℂ),
      (∀ S : ChargedOccupation, x (S,p)=c*y (S,0)) → ∀ S : ChargedOccupation,
      let B := Duhamel.word (fun i => A i*CARTrace.freeHeat (hu i) d m)
      B x (S,p)=(CARTrace.boltzmann (∑ i,u i) d m (∅,p):ℂ)*c*B y (S,0) := by
  intro n
  induction n with
  | zero =>
    intro A hA u hu p x y c eq S
    simpa [Duhamel.word,CARTrace.boltzmann] using eq S
  | succ n ih =>
    intro A hA u hu p x y c eq S
    let B := Duhamel.word (fun i : Fin n => A i.succ*CARTrace.freeHeat (hu i.succ) d m)
    let H := CARTrace.freeHeat (hu 0) d m
    let t := ∑ i : Fin n,u i.succ
    have f (R : ChargedOccupation) :
        B x (R,p) = (CARTrace.boltzmann t d m (∅,p):ℂ)*c*B y (R,0) :=
      ih _ (fun i => hA i.succ) _ (fun i => hu i.succ) p x y c eq R
    have g (R : ChargedOccupation) := photon_slice_heat (hu 0) d m p _ _ _ f R
    change A 0 (H (B x)) (S,p)=(CARTrace.boltzmann (∑ i,u i) d m (∅,p):ℂ)*c*A 0 (H (B y)) (S,0)
    rw [hA 0 _ _ p 0 _ g S,Fin.sum_univ_succ,photon_weight_add]
    simp only [mul_assoc,H,t]

/-- Summing the actual ordered charged-current word over all photon
occupations multiplies the charged-vacuum-fiber trace by the exact
positive-temperature photon partition function. -/
theorem current_fiber_trace {β d m : ℝ} (hβ : 0<β) (hd : 0<d) (hm : 0<m)
    {n : ℕ} {u : Fin n → ℝ} (hu : u∈Duhamel.simplex n β)
    (A : Fin n → CARTrace.Op) (hA : ∀ i, Fiber (A i)) :
    let H := CARTrace.freeHeat (sub_nonneg.mpr hu.2.le) d m
    let B := Duhamel.word (fun i => A i*CARTrace.freeHeat (hu.1 i).le d m)
    (∑' z : JointOccupation, ((H*B) (CARTrace.ket z)) z) =
      (∑' S : ChargedOccupation, ((H*B) (CARTrace.ket (S,0))) (S,0))*
        ∑' p : PhotonOccupation, (CARTrace.boltzmann β d m (∅,p):ℂ) := by
  intro H B
  let f (S : ChargedOccupation) := ((H*B) (CARTrace.ket (S,0))) (S,0)
  let w (p : PhotonOccupation) : ℂ := CARTrace.boltzmann β d m (∅,p)
  have weight (S : ChargedOccupation) (p : PhotonOccupation) :
      ((H*B) (CARTrace.ket (S,p))) (S,p)=f S*w p := by
    have h (R : ChargedOccupation) :
        CARTrace.ket (S,p) (R,p)=(1:ℂ)*CARTrace.ket (S,0) (R,0) := by
      change (ket (S,p):MatterOccupation) (R,p)=(1:ℂ)*(ket (S,0):MatterOccupation) (R,0)
      simp [ket_coord]
    have e := current_word_slice d m A hA u (fun i => (hu.1 i).le) p _ _ 1 h
    have a := photon_slice_heat (sub_nonneg.mpr hu.2.le) d m p _ _ _ e S
    change ((H*B) (CARTrace.ket (S,p))) (S,p)=_ at a
    rw [a,mul_one,←photon_weight_add]
    have t : β-∑ i,u i+∑ i,u i=β := by ring
    rw [t]
    exact mul_comm ..
  have sw : Summable (fun p => ‖w p‖) := by
    have i : Function.Injective (fun p : PhotonOccupation => (((∅:ChargedOccupation),p):JointOccupation)) :=
      fun _ _ e => congrArg Prod.snd e
    apply ((CARTrace.boltzmann_summable hβ hd hm).comp_injective i).congr
    intro p
    change CARTrace.boltzmann β d m (∅,p)=‖(CARTrace.boltzmann β d m (∅,p):ℂ)‖
    rw [Complex.norm_real,Real.norm_of_nonneg (show 0≤CARTrace.boltzmann β d m (∅,p) from (exp_pos _).le)]
  have sf : Summable (fun S => ‖f S‖) := by
    let s := β-∑ i,u i
    have i : Function.Injective (fun S : ChargedOccupation => ((S,0):JointOccupation)) :=
      fun _ _ e => congrArg Prod.fst e
    apply (((CARTrace.boltzmann_summable (show 0<s from sub_pos.mpr hu.2) hd hm).comp_injective i).mul_right
      ‖B‖).of_nonneg_of_le (fun _ => norm_nonneg _)
    intro S
    change ‖(CARTrace.boltzmann s d m (S,0):ℂ)*(B (CARTrace.ket (S,0))) (S,0)‖≤
      CARTrace.boltzmann s d m (S,0)*‖B‖
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (show 0≤CARTrace.boltzmann s d m (S,0) from (exp_pos _).le)]
    exact mul_le_mul_of_nonneg_left ((lp.norm_apply_le_norm (by norm_num) _ _).trans
      ((B.le_opNorm _).trans_eq (by simp [CARTrace.ket,lp.norm_single]))) (exp_pos _).le
  rw [show (∑' S : ChargedOccupation, ((H*B) (CARTrace.ket (S,0))) (S,0))*(∑' p,w p)=
      ∑' z : JointOccupation,f z.1*w z.2 from tsum_mul_tsum_of_summable_norm sf sw]
  exact tsum_congr (fun z => weight z.1 z.2)

/-- The charged trace in the factorized physical coefficient can be
evaluated by the same full free occupation-basis CAR trace used for the
ordered charged fields. -/
theorem modeWickCoefficient_eq_car {β d m r : ℝ} (hβ : 0<β) (hd : 0<d) (hm : 0<m)
    (g : ℝ) (J : MaxwellMode → CARTrace.Op) (hf : ∀ j,Fiber (J j))
    {n : ℕ} {u : Fin n → ℝ} (hu : u∈Duhamel.simplex n β) (a : Fin n → MaxwellMode) :
    let H := CARTrace.freeHeat (sub_nonneg.mpr hu.2.le) d m
    let B := Duhamel.word (fun i => ((g:ℂ) • J (a i))*CARTrace.freeHeat (hu.1 i).le d m)
    modeWickCoefficient d m r g J hu a =
      (∑' z : JointOccupation, ((H*B) (CARTrace.ket z)) z)*
        readoutWick β d r (timedAssignment a u (fun i => (hu.1 i).le)) := by
  intro H B
  have h (i : Fin n) : Fiber ((g:ℂ) • J (a i)) := by
    intro v w p q c e S
    change (g:ℂ)*J (a i) v (S,p)=c*((g:ℂ)*J (a i) w (S,q))
    rw [hf (a i) v w p q c e S]
    ring
  unfold modeWickCoefficient
  rw [current_fiber_trace hβ hd hm hu _ h]


/-- Both charged fields at one current vertex have the same creation
direction. An internal contraction between those two fields is zero
on the physical thermal circle, for every spin and spatial momentum. -/
theorem same_direction_pair_zero {β d m : ℝ} (hβ : 0<β) (hd : 0<d) (hm : 0<m)
    (create : Bool) (i j : PairFermionMode) (u v : ℝ≥0) :
    let w : List CARTrace.Timed := [((create,i),u),((create,j),v)]
    ∀ ht : (CARTrace.duration w:ℝ)≤β,
      (∑' z : JointOccupation, ((CARTrace.freeHeat (sub_nonneg.mpr ht) d m*
        CARTrace.operatorWord d m w) (CARTrace.ket z)) z)/(CARTrace.partition β d m:ℂ)=0 := by
  intro w ht
  rw [CARTrace.ordered_word_wick hβ hd hm w ht]
  simp [w,CARTrace.wickValue,CARTrace.partnerSum,CARTrace.delta]

end UV.ThermalPair.PhotonTrace
