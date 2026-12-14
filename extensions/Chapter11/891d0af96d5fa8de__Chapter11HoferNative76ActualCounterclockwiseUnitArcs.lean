import CannasHarness.Chapter11HoferNativeRoundDiskBoundaryDistance

/-! Literal marks (1,0), (0,1), (-1,0) on the original
unit circle. The three genuine counterclockwise closed arcs
have no common point, including at the marks. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 11000000
noncomputable section
open Set Function Topology Metric
open scoped Topology
namespace CannasHarness.Smooth.Ch11HoferNativeBubble
open Ch11HoferEnergy Ch11HoferNativeDisk
local notation "P" => CylinderModel
local notation "π" => Real.pi

def nativeHofer76ActualMark : Fin 3→P := ![(1,0),(0,1),(-1,0)]
def nativeHofer76MarkNext : Fin 3→Fin 3 := ![1,2,0]
def nativeHofer76ArcStart : Fin 3→ℝ := ![0,π/2,π]
def nativeHofer76ArcEnd : Fin 3→ℝ := ![π/2,π,2*π]
def nativeHofer76ActualAngle (t : ℝ) : P := (Real.cos t,Real.sin t)
def nativeHofer76ActualArcSpan (i : Fin 3) : Set ℝ := Icc (nativeHofer76ArcStart i) (nativeHofer76ArcEnd i)
def nativeHofer76ActualArc (i : Fin 3) : Set P := nativeHofer76ActualAngle '' nativeHofer76ActualArcSpan i

theorem native_hofer_76_true_angle_eq_original_circle (t : ℝ) :
    nativeHofer76ActualAngle t=nativeHoferCircle 1 ((t+π)/nativeHoferTurn) := by
  have hArg : nativeHoferTurn*((t+π)/nativeHoferTurn)-π=t := by
    rw [mul_comm nativeHoferTurn,div_mul_cancel₀ _ native_hofer_turn_pos.ne']
    ring
  rw [nativeHoferCircle,hArg]
  change (Real.cos t,Real.sin t)=(1*Real.cos t,1*Real.sin t)
  simp

theorem native_hofer_76_true_angle_has_counterclockwise_velocity (t : ℝ) :
    HasDerivAt nativeHofer76ActualAngle (nativeHoferQuarterTurn (nativeHofer76ActualAngle t)) t :=
  (Real.hasDerivAt_cos t).prodMk (Real.hasDerivAt_sin t)

theorem native_hofer_76_actual_angle_continuous : Continuous nativeHofer76ActualAngle :=
  Real.continuous_cos.prodMk Real.continuous_sin

theorem native_hofer_76_actual_arc_endpoints (i : Fin 3) :
    nativeHofer76ActualAngle (nativeHofer76ArcStart i)=nativeHofer76ActualMark i ∧
    nativeHofer76ActualAngle (nativeHofer76ArcEnd i)=nativeHofer76ActualMark (nativeHofer76MarkNext i) := by
  fin_cases i <;> norm_num [nativeHofer76ActualMark,nativeHofer76MarkNext,nativeHofer76ArcStart,
    nativeHofer76ArcEnd,nativeHofer76ActualAngle,Real.cos_pi_div_two,Real.sin_pi_div_two,
    Real.cos_pi,Real.sin_pi,Real.cos_two_pi,Real.sin_two_pi]
  rfl

theorem native_hofer_76_actual_arc_span_strict (i : Fin 3) :
    nativeHofer76ArcStart i<nativeHofer76ArcEnd i := by
  fin_cases i <;> norm_num [nativeHofer76ArcStart,nativeHofer76ArcEnd] <;> linarith [Real.pi_pos]

theorem native_hofer_76_actual_next_mark_ne (i : Fin 3) : i≠nativeHofer76MarkNext i := by
  fin_cases i <;> decide

theorem native_hofer_76_actual_arc_contains_both_marks (i : Fin 3) :
    nativeHofer76ActualMark i∈nativeHofer76ActualArc i ∧
    nativeHofer76ActualMark (nativeHofer76MarkNext i)∈nativeHofer76ActualArc i := by
  have hi := (native_hofer_76_actual_arc_span_strict i).le
  obtain ⟨hL,hR⟩ := native_hofer_76_actual_arc_endpoints i
  exact ⟨⟨nativeHofer76ArcStart i,⟨le_rfl,hi⟩,hL⟩,⟨nativeHofer76ArcEnd i,⟨hi,le_rfl⟩,hR⟩⟩

theorem native_hofer_76_actual_arc_sub_original_boundary (i : Fin 3) :
    nativeHofer76ActualArc i⊆nativeRoundBoundary 1 := by
  rintro p ⟨t,_,rfl⟩
  rw [native_hofer_76_true_angle_eq_original_circle]
  exact native_hofer_circle_radius_sq _ _

theorem native_hofer_76_actual_arc_compact (i : Fin 3) :
    IsCompact (nativeHofer76ActualArc i) :=
  isCompact_Icc.image native_hofer_76_actual_angle_continuous

theorem native_hofer_76_actual_angle_injective_on_arc_span (i : Fin 3) :
    InjOn nativeHofer76ActualAngle (nativeHofer76ActualArcSpan i) := by
  have hp : 0<π := Real.pi_pos
  fin_cases i
  · intro x hx y hy he
    change x∈Icc 0 (π/2) at hx
    change y∈Icc 0 (π/2) at hy
    exact Real.injOn_cos ⟨hx.1,by linarith [hx.2]⟩ ⟨hy.1,by linarith [hy.2]⟩
      (congrArg Prod.fst he)
  · intro x hx y hy he
    change x∈Icc (π/2) π at hx
    change y∈Icc (π/2) π at hy
    exact Real.injOn_cos ⟨by linarith [hx.1],hx.2⟩ ⟨by linarith [hy.1],hy.2⟩
      (congrArg Prod.fst he)
  · intro x hx y hy he
    change x∈Icc π (2*π) at hx
    change y∈Icc π (2*π) at hy
    have hx': 2*π-x∈Icc 0 π := ⟨by linarith [hx.2],by linarith [hx.1]⟩
    have hy': 2*π-y∈Icc 0 π := ⟨by linarith [hy.2],by linarith [hy.1]⟩
    have h : Real.cos x=Real.cos y := congrArg Prod.fst he
    have h' : Real.cos (2*π-x)=Real.cos (2*π-y) := by simpa only [Real.cos_two_pi_sub] using h
    linarith only [Real.injOn_cos hx' hy' h']

theorem native_hofer_76_actual_arc_is_embedding (i : Fin 3) :
    IsEmbedding (fun t : nativeHofer76ActualArcSpan i=>nativeHofer76ActualAngle t.val) := by
  letI : CompactSpace (nativeHofer76ActualArcSpan i) :=
    isCompact_iff_compactSpace.mp isCompact_Icc
  exact (Continuous.isClosedEmbedding
    (native_hofer_76_actual_angle_continuous.comp continuous_subtype_val)
    (fun x y he=>Subtype.ext (native_hofer_76_actual_angle_injective_on_arc_span i x.prop y.prop he))).isEmbedding

private theorem arc₀_quadrant (b : P) (hb : b∈nativeHofer76ActualArc 0) : 0≤b.1 ∧ 0≤b.2 := by
  obtain ⟨t,ht,rfl⟩ := hb
  change t∈Icc 0 (π/2) at ht
  have hp := Real.pi_pos
  exact ⟨Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [ht.1]) ht.2,
    Real.sin_nonneg_of_nonneg_of_le_pi ht.1 (by linarith [ht.2])⟩

private theorem arc₁_quadrant (b : P) (hb : b∈nativeHofer76ActualArc 1) : b.1≤0 ∧ 0≤b.2 := by
  obtain ⟨t,ht,rfl⟩ := hb
  change t∈Icc (π/2) π at ht
  have hp := Real.pi_pos
  exact ⟨Real.cos_nonpos_of_pi_div_two_le_of_le ht.1 (by linarith [ht.2]),
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [ht.1]) ht.2⟩

private theorem arc₂_lower (b : P) (hb : b∈nativeHofer76ActualArc 2) : b.2≤0 := by
  obtain ⟨t,ht,rfl⟩ := hb
  change t∈Icc π (2*π) at ht
  change Real.sin t≤0
  rw [←Real.sin_sub_two_pi]
  exact Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith [ht.2]) (by linarith [ht.1])

theorem native_hofer_76_actual_counterclockwise_arc_avoids_one_point_with_positive_gap
    (b : P) : ∃ i : Fin 3,
    nativeHofer76ActualArc i⊆nativeRoundBoundary 1\{b} ∧
      0<Metric.infDist b (nativeHofer76ActualArc i) := by
  have hChoose : ∃ i : Fin 3,b∉nativeHofer76ActualArc i := by
    by_contra! h
    have h₀ := arc₀_quadrant b (h 0)
    have h₁ := arc₁_quadrant b (h 1)
    have h₂ := arc₂_lower b (h 2)
    have hX := le_antisymm h₁.1 h₀.1
    have hY := le_antisymm h₂ h₀.2
    have hB : nativeHoferRadiusSq b=(1:ℝ)^2 :=
      native_hofer_76_actual_arc_sub_original_boundary 0 (h 0)
    simp [nativeHoferRadiusSq,hX,hY] at hB
  obtain ⟨i,hi⟩ := hChoose
  have hiC := native_hofer_76_actual_arc_compact i
  have hiN : (nativeHofer76ActualArc i).Nonempty := ⟨_,(native_hofer_76_actual_arc_contains_both_marks i).1⟩
  have hne : Metric.infDist b (nativeHofer76ActualArc i)≠0 := by
    intro hz
    exact hi (hiC.isClosed.closure_eq ▸ (Metric.mem_closure_iff_infDist_zero hiN).mpr hz)
  exact ⟨i,fun _ hp=>⟨native_hofer_76_actual_arc_sub_original_boundary i hp,
    fun he=>hi ((mem_singleton_iff.mp he) ▸ hp)⟩,lt_of_le_of_ne Metric.infDist_nonneg hne.symm⟩

#print axioms native_hofer_76_true_angle_eq_original_circle
#print axioms native_hofer_76_true_angle_has_counterclockwise_velocity
#print axioms native_hofer_76_actual_arc_endpoints
#print axioms native_hofer_76_actual_arc_is_embedding
#print axioms native_hofer_76_actual_counterclockwise_arc_avoids_one_point_with_positive_gap
end CannasHarness.Smooth.Ch11HoferNativeBubble
