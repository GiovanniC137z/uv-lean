import UV.ExpandedRadialTipBarrier
import UV.ContinueCollarGreenBasis

/-! Real angular shifts on the quartic collar. The index of the potential is the square of the shifted angular momentum. Resolve the endpoint derivative on the whole closed radial interval, with no uniformity in the mode required. -/

noncomputable section
open Real Set Filter MeasureTheory UV.CollarEigenmode
open UV.ContinueCollarHSIdentity (radialMeasure radial_measure_eq_open)
open scoped NNReal Topology InnerProductSpace
namespace UV.QuarticTrace

set_option maxHeartbeats 1200000

def wall (x r : ℝ) := 2/r^2+x/r^8

theorem wall_nn {x : ℝ} (hx : 0≤x) (r : ℝ) : 0≤wall x r := by
  unfold wall
  positivity

theorem wall_le {x : ℝ} (hx : 0≤x) {r s : ℝ} (hr : 0<r) (h : r≤s) :
    wall x s≤wall x r := by
  exact add_le_add
    (div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_left₀ hr.le h 2))
    (div_le_div_of_nonneg_left hx (by positivity) (pow_le_pow_left₀ hr.le h 8))

theorem wall_cont (x : ℝ) : ContinuousOn (wall x) (Ioo 0 1) := by
  unfold wall
  exact (continuousOn_const.div (continuousOn_id.pow _) (fun _ h => pow_ne_zero _ h.1.ne')).add
    (continuousOn_const.div (continuousOn_id.pow _) (fun _ h => pow_ne_zero _ h.1.ne'))

structure Solution (x E : ℝ) (f : RealRadialL2) where
  u : ℝ → ℝ
  g : ℝ → ℝ
  cont : Continuous u
  slope : Continuous g
  left : u 0=0
  right : u 1=0
  rep : ∀ᵐ r ∂radialMeasure,f r=u r
  first : ∀ r∈Ioo (0:ℝ) 1,HasDerivAt u (g r) r
  second : ∀ r∈Ioo (0:ℝ) 1,HasDerivAt g ((wall x r-E)*u r) r
  bound : ∃ C,∀ r∈Ioo (0:ℝ) 1,|(wall x r-E)*u r| ≤ C

theorem regularize {x E : ℝ} {f : RealRadialL2} {u g : ℝ → ℝ}
    (h : Continuous u) (hl : u 0=0) (hr : u 1=0)
    (hf : ∀ᵐ r ∂radialMeasure,f r=u r)
    (hu : ∀ r∈Ioo (0:ℝ) 1,HasDerivAt u (g r) r)
    (hg : ∀ r∈Ioo (0:ℝ) 1,HasDerivAt g ((wall x r-E)*u r) r)
    {C : ℝ} (hc : 0≤C) (hb : ∀ r∈Ioo (0:ℝ) 1,|(wall x r-E)*u r| ≤ C) :
    Nonempty (Solution x E f) := by
  have hlip : LipschitzOnWith ⟨C,hc⟩ g (Ioo (0:ℝ) 1) := by
    apply (convex_Ioo (0:ℝ) 1).lipschitzOnWith_of_nnnorm_hasDerivWithin_le
      (fun r hr => (hg r hr).hasDerivWithinAt)
    intro r ha
    exact_mod_cast (show ‖(wall x r-E)*u r‖ ≤ C from (Real.norm_eq_abs _).trans_le (hb r ha))
  obtain ⟨G,hG,he⟩ := hlip.extend_real
  refine ⟨⟨u,G,h,hG.continuous,hl,hr,hf,fun r ha => ?_,fun r ha => ?_,C,hb⟩⟩
  · rw [←he ha]
    exact hu r ha
  · apply (hg r ha).congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds ha.1 ha.2] with z hz
    exact (he hz).symm

structure Tower (x : ℝ) where
  index : Type
  basis : HilbertBasis index ℝ RealRadialL2
  rate : index → ℝ
  positive : ∀ i,0<rate i
  mode : ∀ i,Solution x (rate i) (basis i)

end UV.QuarticTrace