import UV.RelativisticFlightInvoice

/-! Exact single-mode moments for the compensated path current. They apply to all polarizations from orthogonal projection of the spatial unit vectors. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.Flight

set_option maxHeartbeats 1300000

open UV.SectorPlane ProbabilityTheory
open scoped NNReal RealInnerProductSpace Classical
local notation "S" => Spatial
variable {m T:ℝ}
variable {W:Visit→ℂ} {d:ℝ} {p e:S}

theorem current_m (p e:S) (a:Measurable W):Measurable (current p e W):=
  series_m (segment_m (horizontal_m a p e))

theorem current_joint {Y:Type} [MeasurableSpace Y] {p e:Y→S} {W:Y→Visit→ℂ} {w:Y→Track}
    (u:Measurable p) (v:Measurable e) (a:Measurable (Function.uncurry W)) (b:Measurable w):
    Measurable (fun y=>current (p y) (e y) (W y) (w y)):=by
  refine packet_joint (v:=fun y=>horizontal (p y) (e y) (W y)) b fun i=>?_
  exact ((a.comp (measurable_id.prodMk (((time_m i).comp b).prodMk ((height_m i).comp b)))).mul
    (cis_ct.measurable.comp (dot_m (before_m b ((time_m i).comp b)) u))).mul
    (ray_m u v ((jump_m i).comp b))

theorem current_sum (hm:0<m) (T:ℝ) (h:‖e‖≤1) (o:⟪p,e⟫=0) (a:Measurable W)
    {C:ℝ} (b:∀ z,‖W z‖≤C):
    ∀ᵐ w ∂law m T,Summable fun s=>segment (horizontal p e W) s w:=by
  refine terminal (p:=p) (c:=C) hm T (horizontal_m a p e) (horizontal_odd o W) ?_
  intro j w
  rw [marked_size,mul_comm]
  have z:‖ray p e (jump j w)‖≤‖jump j w‖:=
    (mul_le_mul_iff_right₀ (L_pos _)).mp (raised_le h ..)
  exact mul_le_mul (b _) z (norm_nonneg _) ((norm_nonneg _).trans (b 0))

theorem current_mul (p e:S) (W:Visit→ℂ) (c:ℂ) (w:Track):
    current p e (fun z=>c*W z) w=c*current p e W w:=by
  simp only [current,packet,segment,horizontal,←tsum_mul_left,Finset.mul_sum,mul_assoc]

theorem normalized_current (hm:0<m) (h:‖e‖≤1) (o:⟪p,e⟫=0) (g:0<d) (l:d≤‖p‖)
    (a:Measurable W) (b:∀ z,‖W z‖≤1) {C D:ℝ} (cp:0≤C)
    (dc:H d≤D) (cd:C≤D^2)
    (cost:constant d*(L p*(∫ u,‖W u‖^2 ∂(slab T).prod visits))≤C) {n:ℕ} (hn:0<n):
    (∫⁻ w,‖(L p:ℂ)*current p e W w‖ₑ^(2*n) ∂law m T)≤
      ENNReal.ofReal (pairPrice n D C):=by
  let U:=fun z=>(L p:ℂ)*W z
  have j:Measurable U:=measurable_const.mul a
  have k (z):‖U z‖=L p*‖W z‖:=by
    rw [show U z=(L p:ℂ)*W z from rfl,norm_mul,Complex.norm_real,Real.norm_of_nonneg (L_pos _).le]
  have m1 (i w):‖horizontal p e U i w‖=L p*‖horizontal p e W i w‖:=by
    rw [marked_size,marked_size,k,mul_left_comm]
  have m2 (i w):‖horizontal p e U i w‖≤D:=by
    rw [m1,marked_size,←mul_assoc]
    exact (mul_le_of_le_one_right (mul_nonneg (L_pos _).le (norm_nonneg _)) (b _)).trans
      ((raised_uniform g l h _).trans dc)
  have m3 (i w):‖horizontal p e U i w‖^2≤fee d p W (mark i w):=by
    rw [m1];exact marked_B h g l W i w
  have sc:=current_sum hm T h o j (C:=L p)
    (fun z=>(k z).le.trans (mul_le_of_le_one_right (L_pos _).le (b z)))
  have r:=all_moments _ (horizontal_sym o m T j) sc ((H_one g).trans dc) m2 m3
    (fee_m _ _ a) (fee_nn d p W) (fee_i _ _ _ _ a b) cp cd ((fee_cost hm d T p W).trans cost) hn
  simp_rw [←current_mul]
  exact r


end UV.Flight
