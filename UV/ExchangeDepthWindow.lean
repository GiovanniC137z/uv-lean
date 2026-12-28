import UV.ExchangeDepthDyadic

/-! Uniform physical-time control at the fifth-power window and all finite moments of its random constant. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ContDiff InnerProductSpace
namespace UV.BandExchange
open UV.CollarEigenmode UV.ContinueCollarHSIdentity UV.OpticalPairVolume UV.ChargedBridge UV.SeamResummed Real

set_option maxHeartbeats 1600000

open UV.NeutralTipCharge

theorem mesh_bound {T ρ : ℝ} (hT : 0<T) (hρ : 0<ρ) (n : ℕ)
    (hn : (1/2:ℝ)^(n+1)<ρ^5/T) : mesh^n ≤ (1+2/T)*ρ^2 := by
  have z : (1/2:ℝ)^n ≤ 2/T*ρ^5 := by
    rw [pow_succ,div_eq_mul_inv (ρ^5)] at hn
    rw [div_eq_mul_inv 2 T]
    linarith only [hn]
  apply le_of_pow_le_pow_left₀ (n:=5) (by decide) (by positivity)
  have h : 2/T≤1+2/T := le_add_of_nonneg_left zero_le_one
  calc
    _ = (mesh^5)^n := by rw [←pow_mul,←pow_mul,Nat.mul_comm]
    _ ≤ ((1/2:ℝ)^2)^n := pow_le_pow_left₀ (pow_nonneg mesh_pos.le _) (by norm_num [mesh]) _
    _ = ((1/2:ℝ)^n)^2 := by rw [←pow_mul,←pow_mul,Nat.mul_comm]
    _ ≤ (2/T*ρ^5)^2 := pow_le_pow_left₀ (by positivity) z 2
    _ = (2/T)^2*(ρ^2)^5 := by ring
    _ ≤ _ := by
      rw [mul_pow (1+2/T)]
      exact mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ (by positivity) h _).trans
        (pow_le_pow_right₀ (by linarith [div_pos (by norm_num : (0:ℝ)<2) hT]) (by decide))) (by positivity)

def osc {T : ℝ} (r : RadialHistory T) := 7 * (1+2/T) * modulus r

theorem osc_meas {T : ℝ} : Measurable (osc (T:=T)) := measurable_const.mul meas_modulus

theorem osc_moment {T : ℝ} (hT : 0<T) (p : ℕ) :
    Integrable (fun r => osc r^p) (neutralContinuousRadialLaw hT) := by
  simp_rw [osc,mul_pow]
  exact (modulus_moment hT p).const_mul _

theorem osc_one {T : ℝ} (hT : 0<T) {r : RadialHistory T} (hr : edgeControl r) : 1≤osc r := by
  unfold osc
  exact one_le_mul_of_one_le_of_one_le (by linarith [div_pos (by norm_num : (0:ℝ)<2) hT]) hr.1

def slabCoord {T : ℝ} (hT : 0<T) {s : ℝ} (hs : s∈Icc (0:ℝ) T) : unitInterval :=
  ⟨(T-s)/T, div_nonneg (sub_nonneg.mpr hs.2) hT.le,(div_le_one hT).mpr (sub_le_self _ hs.1)⟩

theorem coord_eq {T : ℝ} (hT : 0<T) {s : ℝ} (hs : s∈Icc (0:ℝ) T) :
    T-T*(slabCoord hT hs:ℝ)=s := by
  change T-T*((T-s)/T)=s
  field_simp
  ring

theorem path_window {T : ℝ} (hT : 0<T) {r : RadialHistory T} (hr : edgeControl r)
    {s t ρ : ℝ} (hs : s∈Icc (0:ℝ) T) (ht : t∈Icc (0:ℝ) T)
    (hρ : 0<ρ) (h : |s-t|≤ρ^5) : |r.val s - r.val t| ≤ osc r * ρ^2 := by
  let x := slabCoord hT hs
  let y := slabCoord hT ht
  have hx : |(x:ℝ)-(y:ℝ)| ≤ min (ρ^5/T) 1 := by
    apply le_min
    · change |(T-s)/T-(T-t)/T|≤_
      rw [←sub_div,show T-s-(T-t)=t-s by ring,abs_div,abs_of_pos hT,abs_sub_comm]
      exact div_le_div_of_nonneg_right h hT.le
    · exact abs_le.mpr (by constructor <;> linarith only [x.property.1,x.property.2,y.property.1,y.property.2])
  obtain ⟨n,hn,hmax⟩ := exists_nat_pow_near_of_lt_one
    (show 0<min (ρ^5/T) 1 by positivity) (min_le_right _ _) (by norm_num : (0:ℝ)<1/2) (by norm_num)
  have d := dyadic_close hr x y n (hx.trans hmax)
  unfold x y at d
  rw [coord_eq hT hs,coord_eq hT ht] at d
  exact d.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mesh_bound hT hρ n (hn.trans_le (min_le_left _ _))) (zero_le_one.trans hr.1))
    (by norm_num : (0:ℝ)≤7)).trans_eq (by unfold osc; ring))

end UV.BandExchange
