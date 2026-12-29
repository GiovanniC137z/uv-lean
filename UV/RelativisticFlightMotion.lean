import UV.RelativisticFlightTerminal

/-! Displacement of the free carrier on the covering space. The marks are kept jointly with the increments, including evaluations at jump times themselves. -/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ContDiff InnerProductSpace ComplexInnerProductSpace ComplexConjugate ENNReal
namespace UV.Flight

set_option maxHeartbeats 1300000

open UV.SectorPlane ProbabilityTheory
open scoped NNReal RealInnerProductSpace Classical
local notation "S" => Spatial
variable {m T:ℝ}

def cis (x:ℝ):ℂ:=Complex.exp ((x:ℂ)*Complex.I)
theorem cis_norm (x:ℝ):‖cis x‖=1:=by simp [cis,Complex.norm_exp]
theorem cis_zero:cis 0=1:=by simp [cis]
theorem cis_add (x y:ℝ):cis (x+y)=cis x*cis y:=by simp [cis,add_mul,Complex.exp_add]
theorem cis_neg (x:ℝ):cis (-x)=conj (cis x):=by
  simp [cis,←Complex.exp_conj]
theorem cis_ct:Continuous cis:=by unfold cis;fun_prop

def time (j:Slot) (w:Track):ℝ:=(mark j w).2.1
def height (j:Slot) (w:Track):ℝ:=(mark j w).2.2
def jump (j:Slot) (w:Track):S:=shift (mark j w).1
theorem time_m (j:Slot):Measurable (time j):=(mark_m j).snd.fst
theorem height_m (j:Slot):Measurable (height j):=(mark_m j).snd.snd
theorem jump_m (j:Slot):Measurable (jump j):=shift_m.comp (mark_m j).fst

abbrev change (p:S):=swapAt (reflect p)
theorem mark_change (p:S) (i j:Slot) (w:Track):
    mark j (change p i w)=if j=i then reflect p (mark j w) else mark j w:=by
  simp [mark,change,swapAt,relabel,ite_apply]
theorem time_change (p:S) (i j:Slot) (w:Track):time j (change p i w)=time j w:=by
  unfold time;rw [mark_change];split <;> rfl
theorem height_change (p:S) (i j:Slot) (w:Track):height j (change p i w)=height j w:=by
  unfold height;rw [mark_change];split <;> rfl
theorem count_change (p:S) (i:Slot) (s:ℕ) (w:Track):(change p i w s).2=(w s).2:=rfl

theorem jump_change (p:S) (i j:Slot) (w:Track):
    jump j (change p i w)=if j=i then flip p (jump j w) else jump j w:=by
  unfold jump
  rw [mark_change];split
  · simp [reflect,shift]
  rfl

theorem parallel (p:S) (i j:Slot) (w:Track):⟪jump j (change p i w),p⟫=⟪jump j w,p⟫:=by
  rw [jump_change];split
  · exact flip_parallel _ _
  rfl

theorem jump_odd:OddAt (change 0) jump:=by
  intro i j w
  rw [jump_change];split
  · apply ext_inner_right ℝ
    intro x
    rw [flip_orthogonal (inner_zero_left _),inner_neg_left]
  rfl

def inside (D:Set ℝ) (j:Slot) (w:Track):S:=D.indicator (fun _=>jump j w) (time j w)
def travel (D:Set ℝ) (w:Track):S:=packet (inside D) w
def path (w:Track) (t:ℝ):S:=travel (Iic t) w
def before (w:Track) (t:ℝ):S:=travel (Iio t) w

theorem inside_m {D:Set ℝ} (h:MeasurableSet D) (j:Slot):Measurable (inside D j):=by
  exact Measurable.ite (h.preimage (time_m j)) (jump_m j) measurable_const

theorem travel_m {D:Set ℝ} (h:MeasurableSet D):Measurable (travel D):=
  series_m (segment_m (inside_m h))

theorem path_m {W:Type} [MeasurableSpace W] {u:W→Track} {t:W→ℝ}
    (a:Measurable u) (b:Measurable t):Measurable (fun w=>path (u w) (t w)):=by
  refine packet_joint (v:=fun w=>inside (Iic (t w))) a (fun j=>?_)
  simp only [inside,Set.indicator,mem_Iic]
  exact Measurable.ite (measurableSet_le ((time_m j).comp a) b) ((jump_m j).comp a) measurable_const
theorem before_m {W:Type} [MeasurableSpace W] {u:W→Track} {t:W→ℝ}
    (a:Measurable u) (b:Measurable t):Measurable (fun w=>before (u w) (t w)):=by
  refine packet_joint (v:=fun w=>inside (Iio (t w))) a (fun j=>?_)
  simp only [inside,Set.indicator,mem_Iio]
  exact Measurable.ite (measurableSet_lt ((time_m j).comp a) b) ((jump_m j).comp a) measurable_const


end UV.Flight
