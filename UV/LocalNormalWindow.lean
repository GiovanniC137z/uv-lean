import UV.MagneticConversionClusterMultiplier

/-! Width and lapse functions of one or more coordinates of the same Gaussian vector. No lower cutoff is used. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.LocalNormal

set_option maxHeartbeats 1300000

open UV.SectorPlane UV.Conversion UV.Conversion.Cluster
local notation "S" => Spatial
local notation "NormalField" => UV.Conversion.Cluster.Field
variable {ι:Type} [Fintype ι] {u v:Sample ι→ℝ}


structure Window (u:Sample ι→ℝ):Prop where
  meas:Measurable u
  pos:∀ x,0<u x
  lip:∃ B:ℝ,0≤B ∧ (∀ x,u x≤B) ∧ ∀ x y,‖u x-u y‖≤B*‖x-y‖
  inv:∃ C:ℝ,∃ k:ℕ,0≤C ∧ ∀ r:ℝ,0≤r→∀ x,‖x‖≤r→1+(u x)⁻¹≤C*(1+r)^k

theorem width (P:Depth) (i:ι):Window (fun y:Sample ι=>P.w (y i)):=by
  obtain ⟨C,k,p,e⟩:=P.inverse_polynomial
  have f:=P.length
  have g:=P.power
  have b:∀ x:ℝ,‖deriv P.w x‖≤P.δ/3*P.L:=by
    intro x
    rw [(P.w_deriv x).deriv,norm_mul,Real.norm_of_nonneg (P.w_pos x).le]
    exact mul_le_mul (P.slope_bound x) (P.w_le x) (P.w_pos x).le (by positivity)
  refine ⟨by unfold Depth.w;fun_prop,fun x=>P.w_pos (x i),
    ⟨P.L+P.δ/3*P.L,by positivity,fun x=>(P.w_le _).trans
    (le_add_of_nonneg_right (by positivity)),fun x y=>?_⟩,
    C,k,p,fun r a x h=>e r a _ ((norm_le_pi_norm x i).trans h)⟩
  have t:=(convex_univ (𝕜:=ℝ) (E:=ℝ)).norm_image_sub_le_of_norm_deriv_le
    (f:=P.w) (fun w _=>(P.w_deriv w).differentiableAt) (fun w _=>b w)
    (mem_univ (y i)) (mem_univ (x i))
  exact t.trans (mul_le_mul (le_add_of_nonneg_left f.le) (norm_le_pi_norm (x-y) i)
    (norm_nonneg _) (by positivity))

theorem Window.add (a:Window u) (b:Window v):Window (fun x=>u x+v x):=by
  obtain ⟨B,p,i,j⟩:=a.lip
  obtain ⟨D,q,l,m⟩:=b.lip
  obtain ⟨C,k,t,w⟩:=a.inv
  refine ⟨a.meas.add b.meas,fun x=>add_pos (a.pos x) (b.pos x),
    ⟨B+D,by positivity,fun x=>add_le_add (i x) (l x),fun x y=>?_⟩,
    C,k,t,fun r z x h=>le_trans ?_ (w r z x h)⟩
  · rw [add_sub_add_comm,add_mul]
    exact (norm_add_le _ _).trans (add_le_add (j x y) (m x y))
  exact add_le_add le_rfl (inv_anti₀ (a.pos x) (le_add_of_nonneg_right (b.pos x).le))

end UV.LocalNormal
