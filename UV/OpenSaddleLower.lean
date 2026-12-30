import UV.OpenExponential

/-! A shrinking one-sided annulus around the unique positive saddle gives the full lower rate. -/

noncomputable section
open Real Set Filter MeasureTheory
open scoped ENNReal Topology RealInnerProductSpace
open UV.HeatLinkDeterminant UV.HeatLinkGround
namespace UV.OpenRadial
variable {α p A m r z : ℝ}



variable {w : ℝ → ℝ} {δ : ℝ}

def edge (α p A δ : ℝ) := ((1+δ)^α+(1+δ)*(α/p))*factor α p A

theorem annulus (ha : 0<α) (hp : 0<p) (hA : 0<A) (hz : 0<z) (hd : 0<δ)
    (hr : r ∈ Ioc (depth α p A z) ((1+δ)*depth α p A z)) :
    (1+δ)*A*r^(-p)+z*r^α ≤ scale α p z*edge α p A δ := by
  have ht := depth_pos ha hp hA hz
  obtain ⟨h1,h2⟩ := stationary ha hp hA hz
  calc
    _ ≤ (1+δ)*A*(depth α p A z)^(-p)+z*((1+δ)*depth α p A z)^α :=
      add_le_add (mul_le_mul_of_nonneg_left (rpow_le_rpow_of_nonpos ht hr.1.le
        (neg_nonpos.mpr hp.le)) (by positivity))
        (mul_le_mul_of_nonneg_left (rpow_le_rpow (ht.trans hr.1).le hr.2 ha.le) hz.le)
    _ = _ := by rw [mul_rpow (by positivity) ht.le, mul_assoc, h2, mul_left_comm z, h1,edge]; ring

theorem Tip.lower (hw : Tip p A w) (hm : 0<m) (ha : 0<α) (hp : 0<p) (hA : 0<A)
    (hd : 0<δ) :
    ∀ᶠ z in atTop, δ * depth α p A z *
      exp (-(scale α p z * edge α p A δ)) / ((m^2+1)*z) ≤ vector α m w z := by
  obtain ⟨a,ha₀,hb⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp ((hw.bounds hA hd).and
    (Ioo_mem_nhdsGT zero_lt_one))
  have htop := (depth_decreases ha hp A).const_mul (1+δ)
  rw [mul_zero] at htop
  filter_upwards [eventually_ge_atTop (1:ℝ),htop.eventually_le_const ha₀] with z hz hz'
  have hz₀ := zero_lt_one.trans_le hz
  let t := depth α p A z
  let L := exp (-(scale α p z*edge α p A δ))
  have ht : 0<t := depth_pos ha hp hA hz₀
  have hlt : t<(1+δ)*t := by nlinarith
  have hh : Ioc t ((1+δ)*t) ⊆ Ioc 0 a :=
    Ioc_subset_Ioc ht.le hz'
  have hs : Ioc t ((1+δ)*t) ⊆ unitBand := fun _ hr =>
    Ioo_subset_Ioc_self (hb (hh hr)).2
  have hi := hw.integral α hm hz₀.le
  calc
    _ = ∫ _r in Ioc t ((1+δ)*t), L/((m^2+1)*z) := by
      rw [setIntegral_const,smul_eq_mul,Real.volume_real_Ioc_of_le hlt.le]
      dsimp [t,L]
      ring
    _ ≤ ∫ r in Ioc t ((1+δ)*t), w r * marked α m z r := by
      apply setIntegral_mono_on (integrable_const _) (hi.mono_set hs) measurableSet_Ioc
      intro r hr
      have hr₀ := ht.trans hr.1
      have hm' : denom α m z r ≤ (m^2+1)*z := by
        have h := heat_le α hz₀.le hr₀
        have := exp_pos (-(z*r^α))
        unfold heat at h
        unfold denom heat
        nlinarith [mul_le_mul_of_nonneg_right hz (sq_nonneg m),
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ this.le h 2) hz₀.le]
      rw [marked,←mul_div_assoc]
      apply div_le_div₀ (mul_nonneg (hw.nonneg _) (exp_pos _).le) _
        (lt_of_lt_of_le (by positivity) (denom_lower α m r hz₀.le)) hm'
      apply le_trans _ (mul_le_mul_of_nonneg_right (hb (hh hr)).1.1 (exp_pos _).le)
      rw [←exp_add]
      exact exp_le_exp.mpr (by linarith only [annulus ha hp hA hz₀ hd hr])
    _ ≤ _ := setIntegral_mono_set hi (Eventually.of_forall fun r =>
      mul_nonneg (hw.nonneg _) (marked_nonneg α m r hz₀.le)) (Eventually.of_forall fun _ hr => hs hr)

end UV.OpenRadial
