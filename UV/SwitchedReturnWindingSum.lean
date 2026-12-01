import UV.SwitchedReturnKilling
import UV.ContinueOrderedHopWinding
import UV.FurtherBoundaryCollar

/-! Polynomially marked pairs of periodic spatial heat lifts at two depths.
Counting measure runs over the net winding and spatial volume over the first lift. -/
noncomputable section
namespace UV.ClosedReturn
open Real Set MeasureTheory UV.SectorPlane
open private density_cap from UV.SwitchedReturnHeat

private theorem split_gaussian {κ r u : ℝ} (hk : 0<κ) (hr : 0<r) (hu : 0<u)
    (r₁ : r≤1) (u₁ : u≤1) (z w : Spatial) (n : ℕ) :
    let c := (32*κ)⁻¹
    let t := 1+‖z‖+‖w‖
    t^n*exp (-(‖z‖^2/(8*κ*r)+‖w‖^2/(8*κ*u))) ≤
      ((n.factorial:ℝ)/c^n*exp (2*c))*exp (-c*‖z+w‖^2)*exp (-c*‖z‖^2) := by
  intro c t
  have hc : 0<c := by dsimp [c]; positivity
  have pa := UV.pow_mul_exp_neg_le hc (show 0≤t by dsimp [t]; positivity) n
  have tri := pow_le_pow_left₀ (norm_nonneg (z+w)) (norm_add_le z w) 2
  have geom : ‖z+w‖^2 ≤ 2*(‖z‖^2+‖w‖^2) := by nlinarith only [tri,sq_nonneg (‖z‖-‖w‖)]
  have len : t≤2+‖z‖^2+‖w‖^2 := by dsimp [t]; nlinarith [sq_nonneg (‖z‖-1/2),sq_nonneg (‖w‖-1/2)]
  have low (p x : ℝ) (hp : 0<p) (maxp : p≤1) : 4*c*x^2 ≤ x^2/(8*κ*p) := by
    apply le_trans _ (div_le_div_of_nonneg_left (sq_nonneg x) (by positivity)
      (show 8*κ*p≤8*κ by nlinarith [mul_le_mul_of_nonneg_left maxp (show 0≤8*κ by positivity)]))
    dsimp [c]; apply le_of_eq; ring
  have bd : exp (-(‖z‖^2/(8*κ*r)+‖w‖^2/(8*κ*u))) ≤
      exp (-(c*t))*exp (2*c)*exp (-c*‖z+w‖^2)*exp (-c*‖z‖^2) := by
    simp only [←exp_add,exp_le_exp]
    linarith only [low r ‖z‖ hr r₁,low u ‖w‖ hu u₁,mul_le_mul_of_nonneg_left geom hc.le,
      mul_le_mul_of_nonneg_left len hc.le,mul_nonneg hc.le (sq_nonneg ‖w‖)]
  have a := mul_le_mul_of_nonneg_left bd (show 0≤t^n by dsimp [t]; positivity)
  have k := mul_le_mul_of_nonneg_right pa (show 0≤exp (2*c)*exp (-c*‖z+w‖^2)*exp (-c*‖z‖^2) by positivity)
  linarith only [a,k]

/-- For gap zero the bound includes every winding. Taking gap equal to the
physical side length L retains precisely the nonzero windings by the lattice
gap. Any polynomial in the sum of the two chord lengths is allowed. -/
theorem switched_winding_sum {κ L : ℝ} (hk : 0<κ) (hL : 0<L) (n : ℕ) :
    ∃ C>0, ∀ {b R r u gap : ℝ}, 0<b → b≤r → b≤u → r≤1 → u≤1 → r≤2*R → u≤2*R → 0≤gap →
    let μ := (Measure.count : Measure OrderedHopWinding).prod (volume : Measure Spatial)
    let f := fun x : OrderedHopWinding×Spatial =>
      let v := orderedHopLattice L x.1
      let z := x.2
      let w := v-z
      if gap≤‖v‖ then (1+‖z‖+‖w‖)^n*twoBandDisplacementDensity (sqrt (κ*r)) z*
        twoBandDisplacementDensity (sqrt (κ*u)) w else 0
    Integrable f μ ∧ (∫ x,f x ∂μ) ≤ C*(b^(-(3/2):ℝ))^2*exp (-(gap^2/(32*κ*R))) := by
  classical
  let c := (32*κ)⁻¹
  have hc : 0<c := by dsimp [c]; positivity
  let D := (n.factorial:ℝ)/c^n*exp (2*c)
  let K := ((4*π*κ)^(3/2:ℝ))⁻¹
  let G := fun k => orderedHopWindingGaussian c L 0 k
  let H := fun z : Spatial => exp (-c*‖z‖^2)
  let base := fun x : OrderedHopWinding×Spatial => G x.1*H x.2
  let μ := (Measure.count : Measure OrderedHopWinding).prod (volume : Measure Spatial)
  have iG : Integrable G Measure.count := integrable_count_iff.mpr (by
    exact (orderedHop_winding_summable hc hL 0).congr (fun k => (Real.norm_of_nonneg (show 0≤G k from (exp_pos _).le)).symm))
  have iH : Integrable H := by
    have i := (UV.integrable_real_degree_gaussian (μ:=(volume : Measure Spatial)) hc (show (0:ℝ)≤0 by norm_num)).const_mul (1/2:ℝ)
    simp only [rpow_zero,one_add_one_eq_two] at i
    apply i.congr; exact ae_of_all _ (fun _ => by dsimp [H]; rw [neg_mul]; ring)
  have iBase := iG.mul_prod iH
  have pbase (x) : 0≤base x := mul_nonneg (exp_pos _).le (exp_pos _).le
  have pint : 0≤∫ x,base x ∂μ := integral_nonneg pbase
  have kpos : 0<K := by dsimp [K]; positivity
  have dpos : 0<D := by dsimp [D]; positivity
  refine ⟨K^2*D*(1+∫ x,base x ∂μ),by positivity,?_⟩
  intro b R r u gap hb br bu r₁ u₁ rb ub hg μ' f
  have hr := hb.trans_le br
  have hu := hb.trans_le bu
  let cut := exp (-(gap^2/(32*κ*R)))
  let P := K*b^(-(3/2):ℝ)
  have pp : 0<P := by dsimp [P]; positivity
  let mult := P^2*cut*D
  have mpos : 0≤mult := by dsimp [mult,cut]; positivity
  let pref := fun t : ℝ => ((4*π*(κ*t))^(3/2:ℝ))⁻¹
  have prefBound (t : ℝ) (tmin : b≤t) : pref t ≤ P := by
    have bound := density_cap hk hb tmin (0:Spatial)
    simpa only [twoBandDisplacementDensity,sq_sqrt (mul_nonneg hk.le (hb.trans_le tmin).le),
      norm_zero,zero_pow (by decide : (2:ℕ)≠0),mul_zero,neg_zero,exp_zero,mul_one,pref,P,K] using bound
  have nn (x) : 0≤f x := by
    dsimp [f]; split
    · unfold twoBandDisplacementDensity; positivity
    · exact le_rfl
  have mf : Measurable f := by
    have ml : Measurable (fun x : OrderedHopWinding×Spatial => orderedHopLattice L x.1) :=
      (measurable_of_countable (orderedHopLattice L)).comp measurable_fst
    apply Measurable.ite (measurableSet_le measurable_const ml.norm) _ measurable_const
    dsimp only [twoBandDisplacementDensity]; fun_prop
  have bd (x : OrderedHopWinding×Spatial) : f x ≤ mult*base x := by
    let v := orderedHopLattice L x.1
    let z := x.2
    let w := v-z
    have vw : z+w=v := by dsimp only [w]; abel
    by_cases h : gap≤‖v‖
    swap
    · exact (show f x=0 from if_neg h).le.trans (mul_nonneg mpos (pbase _))
    have split := split_gaussian hk hr hu r₁ u₁ z w n
    rw [vw] at split
    have wind := winding_reserve hk hr hu rb ub hg z w (vw ▸ h)
    let t := 1+‖z‖+‖w‖
    have res := mul_le_mul_of_nonneg_left wind (show 0≤t^n by dsimp [t]; positivity)
    have keep := mul_le_mul_of_nonneg_left split (exp_pos (-(gap^2/(32*κ*R)))).le
    have power : t^n*exp (-(‖z‖^2/(4*κ*r)+‖w‖^2/(4*κ*u))) ≤ cut*(D*base x) := by
      dsimp only [base,G,H,orderedHopWindingGaussian,sub_zero,D,cut,c]
      simp only [sub_zero]
      dsimp only [t,z,v] at res split keep ⊢
      linarith only [res,keep]
    have formula (s : ℝ) (hs : 0<s) (y : Spatial) : twoBandDisplacementDensity (sqrt (κ*s)) y =
        pref s*exp (-(‖y‖^2/(4*κ*s))) := by
      rw [twoBandDisplacementDensity,sq_sqrt (mul_nonneg hk.le hs.le)]
      dsimp [pref]; congr 2; ring
    have ff : f x=pref r*pref u*(t^n*exp (-(‖z‖^2/(4*κ*r)+‖w‖^2/(4*κ*u)))) := by
      dsimp only [f]; rw [if_pos h,formula r hr,formula u hu,neg_add,exp_add]
      dsimp [w,t,z,v]; ring
    rw [ff]
    have ab := mul_le_mul (prefBound r br) (prefBound u bu) (show 0≤pref u by dsimp [pref]; positivity) pp.le
    have product := mul_le_mul ab power (show 0≤t^n*exp _ by dsimp [t]; positivity) (mul_nonneg pp.le pp.le)
    dsimp only [mult]; linarith only [product]
  have major := iBase.const_mul mult
  have ifin : Integrable f μ' := major.mono' mf.aestronglyMeasurable (ae_of_all _ fun x =>
    (Real.norm_of_nonneg (nn x)).le.trans (bd x))
  refine ⟨ifin,?_⟩
  have cmp := integral_mono ifin major bd
  rw [integral_const_mul] at cmp
  change _ ≤ mult*(∫ x,base x ∂μ) at cmp
  apply cmp.trans
  change (K*b^(-(3/2):ℝ))^2*cut*D*(∫ x,base x ∂μ) ≤ K^2*D*(1+∫ x,base x ∂μ)*(b^(-(3/2):ℝ))^2*cut
  nlinarith only [mul_nonneg (mul_nonneg (sq_nonneg K) dpos.le) (mul_nonneg (sq_nonneg (b^(-(3/2):ℝ))) (exp_pos (-(gap^2/(32*κ*R)))).le)]

/-- Exponential winding or angular suppression integrates any fixed inverse
depth power with the remaining free one-dimensional heat prefactor. -/
theorem switched_tip_integrable {T a c : ℝ} (ht : 0<T) (ha : 0<a) (hc : 0<c) (p : ℝ) :
    Integrable (fun x : ℝ×ℝ => x.1^(-p)*exp (-c*x.1^(-a))*x.2^(-(1/2):ℝ))
      ((volume.restrict (Ioc 0 1)).prod (volume.restrict (Ioo 0 T))) := by
  have time : IntegrableOn (fun t : ℝ => t^(-(1/2):ℝ)) (Ioo 0 T) :=
    (intervalIntegral.integrableOn_Ioo_rpow_iff ht).mpr (by norm_num)
  exact (UV.FurtherBoundaryCollar.stretched_exponential_integrableOn (T:=1) ha hc p).mul_prod time

end UV.ClosedReturn
