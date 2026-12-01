import UV.GlobalConvergence
import UV.FurtherBoundaryCollar
import UV.ContinueRelativeSoftDeterminant
import UV.ContinueHeatMaxwellSignSphere

/-! Short-distance trace and radial estimates for the *relative* Wilson
chord coupled to the massive Dirac inverse on a fixed sector plane. -/
noncomputable section
namespace UV.RelativeSoft
open MeasureTheory Set Real

private theorem reciprocal_heat {a : ℝ} (ha : 0<a) (n : ℕ) :
    let f := fun t : ℝ => (t⁻¹)^2*(t⁻¹)^n*exp (-a*t⁻¹)
    IntegrableOn f (Ioi 0) ∧ (∫ t in Ioi 0,f t)=(a⁻¹)^(n+1)*n.factorial := by
  intro f
  let g := fun y : ℝ => y^n*exp (-a*y)
  have ig : IntegrableOn g (Ioi 0) := by
    simpa only [g,rpow_natCast,rpow_one] using integrableOn_rpow_mul_exp_neg_mul_rpow
      (p:=1) (s:=(n:ℝ)) (b:=a) (by linarith only [Nat.cast_nonneg (α:=ℝ) n]) le_rfl ha
  have jac (t : ℝ) : (|(-1:ℝ)| *t^((-1:ℝ)-1)) • g (t^(-1:ℝ)) = f t := by
    dsimp [g,f]
    rw [show (-1:ℝ)-1=-(2:ℕ) by norm_num,Real.rpow_neg_natCast,Real.rpow_neg_one]
    norm_num [smul_eq_mul,inv_pow,mul_assoc]
    exact Or.inl rfl
  have eqn : (fun t : ℝ => (|(-1:ℝ)| *t^((-1:ℝ)-1)) • g (t^(-1:ℝ)))=f := funext jac
  have sub := (integrableOn_Ioi_comp_rpow_iff g (by norm_num : (-1:ℝ)≠0)).mpr ig
  have eqv := integral_comp_rpow_Ioi g (by norm_num : (-1:ℝ)≠0)
  rw [eqn] at sub eqv
  refine ⟨sub,eqv.trans ?_⟩
  have h := integral_rpow_mul_exp_neg_mul_rpow (p:=1) (q:=(n:ℝ)) (b:=a) one_pos
    (by have hn := Nat.cast_nonneg (α:=ℝ) n; linarith) ha
  simp only [div_one,mul_one,rpow_one,rpow_natCast,Gamma_nat_eq_factorial] at h
  rw [h]
  rw [←Nat.cast_succ,Real.rpow_neg ha.le,Real.rpow_natCast,inv_pow]

/-- The singular heat lift of the massive resolvent has inverse-square
and inverse-cube costs for its scalar and differentiated parts. -/
theorem relative_chord_free_lift {m ρ : ℝ} (hm : 0<m) (hρ : 0<ρ) :
    let f := fun t : ℝ => (m*(t⁻¹)^2+ρ*(t⁻¹)^3)*exp (-(ρ^2/4)*t⁻¹-m^2*t)
    IntegrableOn f (Ioi 0) ∧ (∫ t in Ioi 0,f t)≤4*m/ρ^2+16/ρ^3 := by
  intro f
  let a := ρ^2/4
  have ha : 0<a := by dsimp [a]; positivity
  let g := fun n : ℕ => fun t : ℝ => (t⁻¹)^2*(t⁻¹)^n*exp (-a*t⁻¹)
  have b n := reciprocal_heat ha n
  let M := fun t : ℝ => m*g 0 t+ρ*g 1 t
  have iM : IntegrableOn M (Ioi 0) := ((b 0).1.const_mul m).add ((b 1).1.const_mul ρ)
  have bd (t : ℝ) (ht : 0<t) : ‖f t‖≤M t := by
    dsimp only [f,M,g]
    rw [Real.norm_of_nonneg (by positivity)]
    have cut := mul_le_mul_of_nonneg_left (exp_le_exp.mpr (sub_le_self (-a*t⁻¹)
      (mul_nonneg (sq_nonneg m) ht.le))) (show 0≤m*(t⁻¹)^2+ρ*(t⁻¹)^3 by positivity)
    exact cut.trans_eq (by ring)
  have fi : IntegrableOn f (Ioi 0) := iM.mono' (by dsimp [f]; fun_prop)
    ((ae_restrict_mem measurableSet_Ioi).mono fun t ht => bd t ht)
  refine ⟨fi,(integral_mono_ae fi iM ((ae_restrict_mem measurableSet_Ioi).mono fun t ht =>
    (le_abs_self (f t)).trans (bd t ht))).trans_eq ?_⟩
  rw [show (∫ t in Ioi 0,M t) = m*(∫ t in Ioi 0,g 0 t)+ρ*(∫ t in Ioi 0,g 1 t) by
    rw [←integral_const_mul,←integral_const_mul,←integral_add ((b 0).1.const_mul m) ((b 1).1.const_mul ρ)]]
  rw [show (∫ t in Ioi 0,g 0 t)=_ from (b 0).2,show (∫ t in Ioi 0,g 1 t)=_ from (b 1).2]
  dsimp [a]; field_simp; ring

/-- Pair the singular inverse-cube Dirac kernel and a bounded regular
remainder with the Gaussian derivative chord in four dimensions. The
integral has an exact inverse-fourth term and an inverse-first term. -/
theorem relative_chord_trace_envelope {σ : ℝ} (hσ : 0<σ) :
    let f := fun z : UV.LoopMomentum => (σ^6)⁻¹*(‖z‖+‖z‖^(-2:ℝ))*exp (-((4*σ^2)⁻¹)*‖z‖^2)
    Integrable f ∧ (∫ z,f z) = 32*π^2*Gamma (5/2)/σ + 4*π^2/σ^4 := by
  intro f
  let b := (4*σ^2)⁻¹
  have hb : 0<b := by dsimp [b]; positivity
  let g := fun d : ℝ => fun z : UV.LoopMomentum => ‖z‖^(d-2)*exp (-b*‖z‖^2)
  have eqn : f=fun z => (σ^6)⁻¹*(g 3 z+g 0 z) := by
    funext z
    norm_num [f,g,b]; ring
  rw [eqn]
  have ig (d : ℝ) (hd : 0≤d) : Integrable (g d) := UV.massless_gaussian_integrable hd hb
  have val (d : ℝ) (hd : 0≤d) : (∫ z,g d z)=_ := UV.massless_gaussian_integral hd hb
  refine ⟨((ig 3 (by norm_num)).add (ig 0 le_rfl)).const_mul _,?_⟩
  rw [integral_const_mul,integral_add (ig 3 (by norm_num)) (ig 0 le_rfl),val 3 (by norm_num),val 0 le_rfl]
  have hpow : b^(-(1+3/2):ℝ)=(2*σ)^5 := by
    rw [show b=((2*σ)^2)⁻¹ by dsimp [b]; ring,Real.inv_rpow (by positivity),←Real.rpow_natCast _ 2,
      ←Real.rpow_mul (by positivity)]
    norm_num [Real.rpow_neg (by positivity : 0≤2*σ)]
  rw [hpow]
  norm_num [Real.rpow_neg_one,b,Gamma_one]
  field_simp; ring

local instance : MeasurableSpace UV.SectorPlane.EuclideanPlaneMomentum := borel _
local instance : BorelSpace UV.SectorPlane.EuclideanPlaneMomentum := ⟨rfl⟩

/-- On the locked sector plane this is an actual L¹ trace test for any
measurable contraction dominated by the inverse-cube Dirac envelope times
the derivative chord. The constant is uniform down to zero width. -/
theorem relative_chord_sector_trace {C σ : ℝ} (hC : 0≤C) (hs : σ∈Ioc (0:ℝ) 1)
    (F : UV.SectorPlane.EuclideanPlaneMomentum→ℝ) (mF : Measurable F)
    (major : ∀ z, |F z|≤C*((σ^6)⁻¹*(‖z‖+‖z‖^(-2:ℝ))*exp (-((4*σ^2)⁻¹)*‖z‖^2))) :
    Integrable F ∧ (∫ z,|F z|) ≤ C*(32*π^2*Gamma (5/2)+4*π^2)/σ^4 := by
  let e := UV.HeatMaxwell.heatSectorCoordinates
  let g := fun z : UV.LoopMomentum => (σ^6)⁻¹*(‖z‖+‖z‖^(-2:ℝ))*exp (-((4*σ^2)⁻¹)*‖z‖^2)
  obtain ⟨hi,val⟩ := relative_chord_trace_envelope hs.1
  have iG : Integrable (g ∘ e) := (e.measurePreserving.integrable_comp_emb e.toHomeomorph.measurableEmbedding).2 hi
  have upper z : |F z|≤C*(g ∘ e) z := by simpa only [Function.comp_apply,g,e.norm_map] using major z
  have Fint := (iG.const_mul C).mono' mF.aestronglyMeasurable (ae_of_all _ upper)
  have est := integral_mono Fint.abs (iG.const_mul C) upper
  rw [integral_const_mul] at est
  change (∫ z,|F z|)≤C*(∫ z,g (e z)) at est
  rw [e.measurePreserving.integral_comp e.toHomeomorph.measurableEmbedding g] at est
  change (∫ z,g z)=_ at val
  rw [val] at est
  refine ⟨Fint,est.trans ?_⟩
  have s₁ : σ^4≤σ := by simpa using pow_le_pow_of_le_one hs.1.le hs.2 (show 1≤4 by decide)
  have gamma := Gamma_pos_of_pos (by norm_num : (0:ℝ)<5/2)
  have bound := div_le_div_of_nonneg_left (show 0≤32*π^2*Gamma (5/2) by positivity) (pow_pos hs.1 4) s₁
  exact (mul_le_mul_of_nonneg_left (add_le_add_right bound _) hC).trans_eq (by ring)

/-- At the minimizing width σ²=κr a determinant bound exp(C/r²) and
every finite derivative loss r⁻ᵖ are integrable against r⁴ exp(-A/r³).
The constants may depend on the fixed charge-derivative order. -/
theorem relative_chord_radial_margin {A C : ℝ} (hA : 0<A) (hC : 0≤C) (p : ℝ) :
    IntegrableOn (fun r : ℝ => r^(4-p)*exp (-A*(r⁻¹)^3+C*(r⁻¹)^2)) (Ioc 0 1) := by
  let K := C*(2*C/A)^2
  have ik : IntegrableOn (fun r : ℝ => r^(-(p-4))*exp (-(A/2)*r^(-(3:ℝ)))) (Ioc 0 1) :=
    UV.FurtherBoundaryCollar.stretched_exponential_integrableOn (by norm_num) (half_pos hA) _
  apply (ik.const_mul (exp K)).mono' (by fun_prop)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
  have pos := hr.1
  let x := r⁻¹
  have hx : 0≤x := (inv_pos.mpr pos).le
  have cap : C*x^2 ≤ (A/2)*x^3+K := by
    by_cases h : x≤2*C/A
    · have bound := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx h 2) hC
      exact bound.trans (le_add_of_nonneg_left (mul_nonneg (half_pos hA).le (pow_nonneg hx 3)))
    · have hi := (div_lt_iff₀ hA).mp (lt_of_not_ge h)
      have hK : 0≤K := mul_nonneg hC (sq_nonneg _)
      nlinarith only [mul_le_mul_of_nonneg_right hi.le (sq_nonneg x),hK]
  rw [Real.norm_of_nonneg (mul_nonneg (rpow_nonneg pos.le _) (exp_pos _).le)]
  change _≤exp K*(r^(-(p-4))*exp (-(A/2)*r^(-(3:ℝ))))
  rw [show -(p-4)=4-p by ring,Real.rpow_neg pos.le,show r^(3:ℝ)=r^3 by norm_num,←inv_pow]
  calc
    _ ≤ r^(4-p)*exp (K+(-(A/2)*x^3)) := mul_le_mul_of_nonneg_left
      (exp_le_exp.mpr (by change -A*x^3+C*x^2≤_; linarith only [cap])) (rpow_nonneg pos.le _)
    _ = _ := by rw [exp_add]; dsimp [x]; ring

end UV.RelativeSoft
