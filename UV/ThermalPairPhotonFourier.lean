import UV.ThermalPairPhotonOrdered
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! The two transverse magnetic insertions give the periodic carrier line
of the thermal graph sum, with the physical curl and depth factors. -/
noncomputable section
namespace UV.ThermalPair.PhotonTrace
open Real Smeared

def splitDiagonal {β τ : ℝ} (hτ : 0≤τ) (ht : τ≤β) (d m : ℝ)
    (A B : Op) (z : JointOccupation) : ℂ :=
  ((freeHeat (sub_nonneg.mpr ht) d m*(A*freeHeat hτ d m*B)) (ket z)).val z

def splitTrace {β τ : ℝ} (hτ : 0≤τ) (ht : τ≤β) (d m : ℝ) (A B : Op) : ℂ :=
  (∑' z,splitDiagonal hτ ht d m A B z)/(CARTrace.partition β d m:ℂ)

theorem split_ladders {β τ d m : ℝ} (hβ : 0<β) (hd : 0<d) (hm : 0<m)
    (hτ : 0≤τ) (ht : τ≤β) (a b : Letter) :
    Summable (fun z => ‖splitDiagonal hτ ht d m (ladder hd a) (ladder hd b) z‖) ∧
    splitTrace hτ ht d m (ladder hd a) (ladder hd b)=
      heatPhase d a τ*gibbs β d m (ladder hd a*ladder hd b) := by
  have eqOp : freeHeat (sub_nonneg.mpr ht) d m*(ladder hd a*freeHeat hτ d m*ladder hd b)=
      heatPhase d a τ • (freeHeat (add_nonneg (sub_nonneg.mpr ht) hτ) d m*(ladder hd a*ladder hd b)) := by
    rw [commute_heat hd m a hτ,Algebra.smul_mul_assoc,Algebra.mul_smul_comm,←mul_assoc,
      ←mul_assoc,heat_add,mul_assoc]
  have total : β-τ+τ=β := by ring
  have rows (z : JointOccupation) : splitDiagonal hτ ht d m (ladder hd a) (ladder hd b) z=
      heatPhase d a τ*diagonal β d m (ladder hd a*ladder hd b) z := by
    rw [splitDiagonal,eqOp]
    simp only [LinearMap.smul_apply,Submodule.coe_smul,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,
      Module.End.mul_apply,freeHeat_apply,diagonal]
    rw [total]
  simp only [rows,norm_mul,splitTrace,tsum_mul_left,mul_div_assoc,gibbs]
  refine ⟨?_,trivial⟩
  simpa only [diagonal,word_cons,word_nil,mul_one] using
    (word_summable_norm hβ hd hm [a,b]).mul_left ‖heatPhase d a τ‖

/-- The coefficient of each oscillator row at a unit magnetic standing
mode after harmonic extension to the stated positive depth. -/
def magneticAmplitude (d r : ℝ) (j : MaxwellMode) : ℝ :=
  1/sqrt 2*exp (-r*photonFrequency d j)*sqrt (photonFrequency d j)

def magneticReadout {d : ℝ} (hd : 0<d) (r : ℝ) (j : MaxwellMode) : Op :=
  (magneticAmplitude d r j:ℂ) • (annihilator hd j+creator hd j)

private theorem amplitude_product (d r : ℝ) (i : MaxwellMode) :
    (magneticAmplitude d r i)^2 =
      (photonFrequency d i/2)*exp (-(2*r)*photonFrequency d i) := by
  unfold magneticAmplitude
  rw [mul_pow,mul_pow,div_pow,sq_sqrt (by norm_num : (0:ℝ)≤2),one_pow,
    sq_sqrt (show 0≤photonFrequency d i from norm_nonneg _),sq (exp _),←exp_add,show -r*photonFrequency d i + -r*photonFrequency d i =
      -(2*r)*photonFrequency d i by ring]
  ring

/-- Before Fourier transformation, the physical, normalized two-mode
trace vanishes for distinct oscillator labels, including distinct
polarizations. A diagonal entry carries both thermal orderings. -/
theorem magnetic_readout_time {β τ d m : ℝ} (hβ : 0<β) (hd : 0<d) (hm : 0<m)
    (hτ : 0≤τ) (ht : τ≤β) (r : ℝ) (i j : MaxwellMode) :
    let k := photonFrequency d i
    splitTrace hτ ht d m (magneticReadout hd r i) (magneticReadout hd r j)=
      (if i=j then 1 else 0 : ℂ)*
      (((k/2)*exp (-(2*r)*k)*(exp (-τ*k)+exp (-(β-τ)*k))/(1-exp (-β*k)):ℝ):ℂ) := by
  intro k
  let C := magneticAmplitude d r i
  let D := magneticAmplitude d r j
  let t (a b : Bool) := splitDiagonal hτ ht d m (ladder hd (a,i)) (ladder hd (b,j))
  have h (a b : Bool) : Summable (t a b) :=
    (split_ladders hβ hd hm hτ ht (a,i) (b,j)).1.of_norm
  have e (z : JointOccupation) :
      splitDiagonal hτ ht d m (magneticReadout hd r i) (magneticReadout hd r j) z =
        (C:ℂ)*(D:ℂ)*((t false false z+t false true z)+(t true false z+t true true z)) := by
    have op :
        magneticReadout hd r i*freeHeat hτ d m*magneticReadout hd r j =
          ((C:ℂ)*(D:ℂ)) •
            ((ladder hd (false,i)*freeHeat hτ d m*ladder hd (false,j)+
              ladder hd (false,i)*freeHeat hτ d m*ladder hd (true,j))+
            (ladder hd (true,i)*freeHeat hτ d m*ladder hd (false,j)+
              ladder hd (true,i)*freeHeat hτ d m*ladder hd (true,j))) := by
      unfold magneticReadout
      rw [Algebra.smul_mul_assoc,Algebra.mul_smul_comm,Algebra.smul_mul_assoc,smul_smul,mul_comm (D:ℂ)]
      congr 1
      change (annihilator hd i+creator hd i)*freeHeat hτ d m*(annihilator hd j+creator hd j)=_
      rw [add_mul,add_mul]
      simp only [mul_add,ladder,Bool.false_eq_true,if_false,if_true]
    rw [splitDiagonal,op,Algebra.mul_smul_comm,mul_add,mul_add,mul_add]
    simp only [LinearMap.smul_apply,LinearMap.add_apply,Submodule.coe_smul,Submodule.coe_add,
      lp.coeFn_smul,lp.coeFn_add,Pi.smul_apply,Pi.add_apply,smul_eq_mul,t,splitDiagonal]
  unfold splitTrace
  simp only [e,tsum_mul_left,(h false false |>.add (h false true)).tsum_add (h true false |>.add (h true true)),
    (h false false).tsum_add (h false true),(h true false).tsum_add (h true true),mul_div_assoc,add_div]
  change (C:ℂ)*(D:ℂ)*((splitTrace hτ ht d m (ladder hd (false,i)) (ladder hd (false,j))+
    splitTrace hτ ht d m (ladder hd (false,i)) (ladder hd (true,j)))+
    (splitTrace hτ ht d m (ladder hd (true,i)) (ladder hd (false,j))+
    splitTrace hτ ht d m (ladder hd (true,i)) (ladder hd (true,j))))=_
  simp only [(split_ladders hβ hd hm hτ ht _ _).2]
  have same (b : Bool) : gibbs β d m (ladder hd (b,i)*ladder hd (b,j))=0 := by
    rw [thermal_two_point hβ hd hm]
    simp [delta]
  rw [same false,same true,mul_zero,mul_zero,zero_add,add_zero]
  change (C:ℂ)*(D:ℂ)*(heatPhase d (false,i) τ*gibbs β d m (annihilator hd i*creator hd j)+
    heatPhase d (true,i) τ*gibbs β d m (creator hd i*annihilator hd j))=_
  rw [(thermal_two_point_orders hβ hd hm i j).1,(thermal_two_point_orders hβ hd hm j i).2]
  by_cases hij : i=j
  · subst j
    have ec : (C:ℂ)*(C:ℂ)=((k/2)*exp (-(2*r)*k):ℝ) := by
      rw [←Complex.ofReal_mul]
      exact_mod_cast (show C*C=(k/2)*exp (-(2*r)*k) by simpa only [pow_two] using amplitude_product d r i)
    have ex : (exp (τ*k):ℂ)*(exp (-β*k):ℂ)=(exp (-(β-τ)*k):ℂ) := by
      rw [←Complex.ofReal_mul,←exp_add]
      exact congrArg (fun x : ℝ => (exp x:ℂ)) (by ring)
    simp only [heatPhase,D,Bool.false_eq_true,if_false,if_true,one_mul,mul_one]
    change (C:ℂ)*(C:ℂ)*((exp (-τ*k):ℂ)*(1/(1-(exp (-β*k):ℂ)))+
      (exp (τ*k):ℂ)*((exp (-β*k):ℂ)/(1-(exp (-β*k):ℂ))))=
      (((k/2)*exp (-(2*r)*k)*(exp (-τ*k)/(1-exp (-β*k))+
        exp (-(β-τ)*k)/(1-exp (-β*k))):ℝ):ℂ)
    rw [ec]
    simp only [Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_add,Complex.ofReal_sub,Complex.ofReal_one]
    rw [←ex]
    ring
  · simp [hij,Ne.symm hij]

def magneticTime {d : ℝ} (hd : 0<d) (β m r : ℝ) (i j : MaxwellMode) (τ : ℝ) : ℂ :=
  if h : 0≤τ ∧ τ≤β then
    splitTrace h.1 h.2 d m (magneticReadout hd r i) (magneticReadout hd r j)
  else 0

theorem boson_phase {β : ℝ} (hβ : 0<β) (n : ℤ) :
    Complex.exp (Complex.I*((2*π/β*(n:ℝ):ℝ):ℂ)*(β:ℂ))=1 := by
  have h : 2*π/β*(n:ℝ)*β=(n:ℝ)*(2*π) := by
    field_simp
  rw [mul_assoc,←Complex.ofReal_mul,h]
  push_cast
  rw [show Complex.I*((n:ℂ)*(2*(π:ℂ)))=(n:ℂ)*(2*(π:ℂ)*Complex.I) by ring,
    Complex.exp_int_mul_two_pi_mul_I]


/-- Fourier transform of the genuine two-insertion Gibbs trace. Its
signed integer carrier frequency and spatial winding agree exactly with
the bare routed magnetic line. -/
theorem magnetic_readout_fourier {β d m : ℝ} (hβ : 0<β) (hd : 0<d) (hm : 0<m)
    (r : ℝ) (i j : MaxwellMode) (n : ℤ) :
    let ν := (2*π/β)*(n:ℝ)
    (∫ τ in (0:ℝ)..β, Complex.exp (Complex.I*(ν:ℂ)*(τ:ℂ))*magneticTime hd β m r i j τ) =
      (if i=j then 1 else 0 : ℂ)*(Graph.magneticLine (2*π/β) d r (n,i.2.val):ℂ) := by
  intro ν
  by_cases hij : i=j
  · subst j
    let k := photonFrequency d i
    let C : ℂ := (k:ℂ)/2*(exp (-(2*r)*k):ℂ)
    let q : ℂ := exp (-β*k)
    let a := -(k:ℂ)+Complex.I*(ν:ℂ)
    let b := (k:ℂ)+Complex.I*(ν:ℂ)
    have hk := photonFrequency_pos hd i
    have ha : a≠0 := by
      intro e
      have z := congrArg Complex.re e
      simp [a,Complex.mul_re] at z
      exact hk.ne' z
    have hb : b≠0 := by
      intro e
      have z := congrArg Complex.re e
      simp [b,Complex.mul_re] at z
      exact hk.ne' z
    have hq : 1-q≠0 := by
      dsimp only [q]
      exact_mod_cast (sub_pos.mpr (exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_neg_of_pos hβ) hk))).ne'
    have ea (τ : ℝ) : Complex.exp (a*(τ:ℂ)) =
        (exp (-τ*k):ℂ)*Complex.exp (Complex.I*(ν:ℂ)*(τ:ℂ)) := by
      rw [show a*(τ:ℂ)=((-τ*k:ℝ):ℂ)+Complex.I*(ν:ℂ)*(τ:ℂ) by dsimp [a]; push_cast; ring,
        Complex.exp_add,←Complex.ofReal_exp]
    have eb (τ : ℝ) : Complex.exp (b*(τ:ℂ)) =
        (exp (τ*k):ℂ)*Complex.exp (Complex.I*(ν:ℂ)*(τ:ℂ)) := by
      rw [show b*(τ:ℂ)=((τ*k:ℝ):ℂ)+Complex.I*(ν:ℂ)*(τ:ℂ) by dsimp [b]; push_cast; ring,
        Complex.exp_add,←Complex.ofReal_exp]
    have eab : Complex.exp (a*(β:ℂ))=q := by rw [ea,boson_phase hβ n,mul_one]
    have ebb : Complex.exp (b*(β:ℂ))=(exp (β*k):ℂ) := by rw [eb,boson_phase hβ n,mul_one]
    have eq : q*(exp (β*k):ℂ)=1 := by
      dsimp only [q]
      rw [←Complex.ofReal_mul,←exp_add,show -β*k+β*k=0 by ring,exp_zero,Complex.ofReal_one]
    have hI := Complex.I_sq
    have prod : a*b= -(((ν:ℂ)^2)+(k:ℂ)^2) := by
      dsimp only [a,b]
      linear_combination (ν:ℂ)^2*hI
    calc
      _ = ∫ τ in (0:ℝ)..β, (C/(1-q))*(Complex.exp (a*(τ:ℂ))+q*Complex.exp (b*(τ:ℂ))) := by
        apply intervalIntegral.integral_congr
        intro τ hτ
        rw [Set.uIcc_of_le hβ.le] at hτ
        have ht : 0≤τ ∧ τ≤β := hτ
        simp only [magneticTime,dif_pos ht,magnetic_readout_time hβ hd hm ht.1 ht.2,if_true,one_mul,
          Complex.ofReal_div,Complex.ofReal_sub,Complex.ofReal_one,Complex.ofReal_mul,Complex.ofReal_add]
        rw [ea,eb]
        have et : exp (-(β-τ)*k)=exp (-β*k)*exp (τ*k) := by rw [←exp_add]; congr 1; ring
        rw [et,Complex.ofReal_mul]
        simp only [C,q,k,Complex.ofReal_mul]
        norm_num
        ring
      _ = C*(-1/a+1/b) := by
        rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add,
          intervalIntegral.integral_const_mul,integral_exp_mul_complex ha,integral_exp_mul_complex hb,
          eab,ebb]
        · simp only [Complex.ofReal_zero,mul_zero,Complex.exp_zero]
          have u : (q-1)/a=(1-q)*(-1/a) := by ring
          have v : q*(((exp (β*k):ℂ)-1)/b)=(1-q)*(1/b) := by
            rw [←mul_div_assoc,mul_sub,eq,mul_one]
            ring
          rw [u,v,←mul_add,←mul_assoc,div_mul_cancel₀ _ hq]
        · exact (show Continuous (fun τ : ℝ => Complex.exp (a*(τ:ℂ))) by fun_prop).intervalIntegrable ..
        · exact (show Continuous (fun τ : ℝ => q*Complex.exp (b*(τ:ℂ))) by fun_prop).intervalIntegrable ..
      _ = _ := by
        simp only [if_true,one_mul,Graph.magneticLine]
        change C*(-1/a+1/b)=((k^2*exp (-(2*r)*k)/(ν^2+k^2):ℝ):ℂ)
        have he : ((ν:ℂ)^2+(k:ℂ)^2)≠0 := by
          exact_mod_cast (add_pos_of_nonneg_of_pos (sq_nonneg ν) (sq_pos_of_pos hk)).ne'
        push_cast
        rw [show -1/a+1/b=(a-b)/(a*b) by field_simp [ha,hb]; ring]
        rw [prod,show a-b= -2*(k:ℂ) by dsimp [a,b]; ring]
        dsimp only [C]
        push_cast
        field_simp [he]
  · simp only [if_neg hij,zero_mul]
    calc
      _ = ∫ τ in (0:ℝ)..β, (0:ℂ) := by
        apply intervalIntegral.integral_congr
        intro τ hτ
        rw [Set.uIcc_of_le hβ.le] at hτ
        have ht : 0≤τ ∧ τ≤β := hτ
        simp [magneticTime,ht,magnetic_readout_time hβ hd hm ht.1 ht.2,hij]
      _ = _ := by simp

end UV.ThermalPair.PhotonTrace
