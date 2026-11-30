import UV.ThermalPairReadoutWick
import UV.ThermalPairModeFactorization

/-! Passing from the full occupation-state photon trace to the photon
factor of an interaction word uses the same physical partition function.
The charged spectators are summed with their exact Gibbs weights. -/
noncomputable section
namespace UV.ThermalPair.PhotonTrace
open Real Smeared
open scoped NNReal

private theorem heat_slice {s : ℝ} (hs : 0≤s) (d m : ℝ)
    (S : ChargedOccupation) (x y : Core) (c : ℂ)
    (h : ∀ n : PhotonOccupation, x.val (S,n)=c*y.val (∅,n)) (n : PhotonOccupation) :
    (freeHeat hs d m x).val (S,n)=
      (CARTrace.boltzmann s d m (S,0):ℂ)*c*(freeHeat hs d m y).val (∅,n) := by
  rw [freeHeat_apply,freeHeat_apply,h n,boltzmann_split,Complex.ofReal_mul]
  ring

private theorem readout_slice {d : ℝ} (hd : 0<d) (r : ℝ) (j : MaxwellMode)
    (S : ChargedOccupation) (x y : Core) (c : ℂ)
    (h : ∀ n : PhotonOccupation, x.val (S,n)=c*y.val (∅,n)) (n : PhotonOccupation) :
    (magneticReadout hd r j x).val (S,n)=c*(magneticReadout hd r j y).val (∅,n) := by
  simp only [magneticReadout,LinearMap.smul_apply,LinearMap.add_apply,Submodule.coe_smul,Submodule.coe_add,
    lp.coeFn_smul,lp.coeFn_add,Pi.smul_apply,Pi.add_apply,smul_eq_mul,annihilator_coord,creator_coord]
  dsimp only [Interaction.raise,Interaction.lower]
  rw [h,h]
  ring

private theorem weight_add (s t d m : ℝ) (S : ChargedOccupation) :
    (CARTrace.boltzmann (s+t) d m (S,0):ℂ)=
      (CARTrace.boltzmann s d m (S,0):ℂ)*(CARTrace.boltzmann t d m (S,0):ℂ) := by
  rw [←Complex.ofReal_mul]
  unfold CARTrace.boltzmann
  rw [←exp_add]
  congr 2
  ring

private theorem readout_word_slice {d : ℝ} (hd : 0<d) (m r : ℝ) (w : List TimedReadout)
    (S : ChargedOccupation) (x y : Core) (c : ℂ)
    (h : ∀ n : PhotonOccupation, x.val (S,n)=c*y.val (∅,n)) (n : PhotonOccupation) :
    (readoutWord hd m r w x).val (S,n)=
      (CARTrace.boltzmann (readoutDuration w) d m (S,0):ℂ)*c*
        (readoutWord hd m r w y).val (∅,n) := by
  induction w generalizing n with
  | nil => simpa [readoutWord,readoutDuration,CARTrace.boltzmann] using h n
  | cons a w ih =>
    let A := readoutWord hd m r w
    let H := freeHeat a.2.property d m
    let M := magneticReadout hd r a.1
    let t := (readoutDuration w:ℝ)
    have e : (readoutDuration (a::w):ℝ)=(a.2:ℝ)+t := rfl
    have q (p : PhotonOccupation) :
        (H (A x)).val (S,p)=
          ((CARTrace.boltzmann a.2 d m (S,0):ℂ)*((CARTrace.boltzmann t d m (S,0):ℂ)*c))*
            (H (A y)).val (∅,p) :=
      heat_slice a.2.property d m S (A x) (A y) _ ih p
    have f := readout_slice hd r a.1 S (H (A x)) (H (A y)) _ q n
    change (M (H (A x))).val (S,n)=
      (CARTrace.boltzmann (readoutDuration (a::w)) d m (S,0):ℂ)*c*(M (H (A y))).val (∅,n)
    rw [f,e,weight_add]
    dsimp only [M]
    simp only [mul_assoc]

private theorem readout_full_diag {β d : ℝ} (hd : 0<d) (m r : ℝ) (w : List TimedReadout)
    (h : (readoutDuration w:ℝ)≤β) (S : ChargedOccupation) (n : PhotonOccupation) :
    let A := freeHeat (sub_nonneg.mpr h) d m*readoutWord hd m r w
    (A (ket (S,n))).val (S,n)=(CARTrace.boltzmann β d m (S,0):ℂ)*(A (ket (∅,n))).val (∅,n) := by
  intro A
  have initial (p : PhotonOccupation) : (ket (S,n)).val (S,p)=(1:ℂ)*(ket (∅,n)).val (∅,p) := by
    simp [ket_coord]
  have wrel := readout_word_slice hd m r w S (ket (S,n)) (ket (∅,n)) 1 initial
  have q := heat_slice (sub_nonneg.mpr h) d m S _ _ _ wrel n
  change (A (ket (S,n))).val (S,n)=_ at q
  rw [q,mul_one,←weight_add]
  have sumTime : β-(readoutDuration w:ℝ)+(readoutDuration w:ℝ)=β := by ring
  change (CARTrace.boltzmann (β-(readoutDuration w:ℝ)+(readoutDuration w:ℝ)) d m (S,0):ℂ)*_ = _
  rw [sumTime]
  rfl

/-- In a charged-vacuum fiber the readout trace is the photon partition
function times the same normalized Wick value as on the joint space. -/
theorem photon_fiber_wick {β d m : ℝ} (hβ : 0<β) (hd : 0<d) (hm : 0<m)
    (r : ℝ) (w : List TimedReadout) (h : (readoutDuration w:ℝ)≤β) :
    let A := freeHeat (sub_nonneg.mpr h) d m*readoutWord hd m r w
    let g := fun n : PhotonOccupation => (A (ket (∅,n))).val (∅,n)
    let Zp := ∑' n : PhotonOccupation, (CARTrace.boltzmann β d m (∅,n):ℂ)
    Summable (fun n => ‖g n‖) ∧ (∑' n,g n)=Zp*readoutWick β d r w := by
  intro A g Zp
  let f (S : ChargedOccupation) : ℂ := CARTrace.boltzmann β d m (S,0)
  let p (n : PhotonOccupation) : ℂ := CARTrace.boltzmann β d m (∅,n)
  let Zm := ∑' S : ChargedOccupation,f S
  have hf : Function.Injective (fun S : ChargedOccupation => ((S,0):JointOccupation)) :=
    fun _ _ eq => congrArg Prod.fst eq
  have hp : Function.Injective (fun n : PhotonOccupation => (((∅:ChargedOccupation),n):JointOccupation)) :=
    fun _ _ eq => congrArg Prod.snd eq
  have sm {ι : Type} (e : ι → JointOccupation) (hinj : Function.Injective e) :
      Summable (fun i => ‖(CARTrace.boltzmann β d m (e i):ℂ)‖) := by
    apply ((CARTrace.boltzmann_summable hβ hd hm).comp_injective hinj).congr
    intro i
    rw [Complex.norm_real,Real.norm_of_nonneg (show 0≤CARTrace.boltzmann β d m (e i) from (exp_pos _).le)]
    rfl
  have sf : Summable (fun S => ‖f S‖) := sm _ hf
  have sp : Summable (fun n => ‖p n‖) := sm _ hp
  have zm : Zm≠0 := by
    dsimp only [Zm,f]
    rw [←Complex.ofReal_tsum]
    exact Complex.ofReal_ne_zero.mpr (((CARTrace.boltzmann_summable hβ hd hm).comp_injective hf).tsum_pos
      (fun _ => (exp_pos _).le) ∅ (exp_pos _)).ne'
  have z : Zm*Zp=(CARTrace.partition β d m:ℂ) := by
    change (∑' S,f S)*(∑' n,p n)=_
    rw [tsum_mul_tsum_of_summable_norm sf sp,CARTrace.partition,Complex.ofReal_tsum]
    apply tsum_congr
    intro a
    dsimp only [f,p]
    rw [←Complex.ofReal_mul,←boltzmann_split]
  have hfull := ordered_readout_wick hβ hd hm r w h
  have sg : Summable (fun n => ‖g n‖) := hfull.1.comp_injective hp
  refine ⟨sg,mul_left_cancel₀ zm ?_⟩
  rw [←mul_assoc,z]
  have diagonal : (∑' a : JointOccupation,(A (ket a)).val a)=Zm*(∑' n,g n) := by
    rw [show Zm=(∑' S,f S) from rfl,tsum_mul_tsum_of_summable_norm sf sg]
    apply tsum_congr
    intro a
    exact readout_full_diag hd m r w h a.1 a.2
  have eq := (div_eq_iff (Complex.ofReal_ne_zero.mpr (CARTrace.partition_pos hβ hd hm).ne')).mp hfull.2
  rw [diagonal] at eq
  exact eq.trans (mul_comm ..)

end UV.ThermalPair.PhotonTrace
