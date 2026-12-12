import CannasHarness.Chapter05ActualBrownThreeArcOrder
import CannasHarness.Chapter05SlitCyclicOrbitComparison

/-! Straighten the actual terminal crop, by transporting the known
radial-arc chart through the exact old iterate and rescaling its
two actual endpoints. The entire Jordan curve is never assumed tame. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000
noncomputable section
namespace CannasHarness.Ch05ActualTerminalSlitChart
open Set Function Topology unitInterval
open Ch05LiteralStripPlaneExtension Ch05NativeTranslationArcAtPeriodicPoint
  Ch05FirstContactTranslationArc Ch05IteratedTranslationArcIncidence Ch05NativeFirstContactJordanLoop
  Ch05SimplePathCutAndJoin Ch05ActualBrownFirstCrop Ch05ActualBrownFinalCrop
  Ch05NativeRadialArcStraightening Ch05SupportedAxisCutIsotopy Ch05ActualBrownThreeArcOrder
  Ch05NativePlaneDisplacementAngle Ch05LiteralSlitPolar Ch05SlitOppositeChordBalance

def normalizeRealInterval (a b : ℝ) (hab : a < b) : ℝ ≃ₜ ℝ where
  toFun x := 2*(x-a)/(b-a)-1
  invFun y := a+(b-a)*(y+1)/2
  left_inv x := by dsimp;field_simp [sub_ne_zero.mpr hab.ne'];ring
  right_inv y := by dsimp;field_simp [sub_ne_zero.mpr hab.ne'];ring
  continuous_toFun :=
    ((continuous_const.mul (continuous_id.sub continuous_const)).div_const _).sub continuous_const
  continuous_invFun :=
    continuous_const.add ((continuous_const.mul (continuous_id.add continuous_const)).div_const _)

theorem normalizeRealInterval_left (a b : ℝ) (hab : a < b) :
    normalizeRealInterval a b hab a = -1 := by
  change 2*(a-a)/(b-a)-1 = -1
  rw [sub_self,mul_zero,zero_div,zero_sub]

theorem normalizeRealInterval_right (a b : ℝ) (hab : a < b) :
    normalizeRealInterval a b hab b = 1 := by
  change 2*(b-a)/(b-a)-1 = 1
  rw [mul_div_cancel_right₀ _ (sub_ne_zero.mpr hab.ne')]
  norm_num

theorem normalizeRealInterval_abs (a b : ℝ) (hab : a < b) (x : ℝ) :
    |normalizeRealInterval a b hab x| ≤ 1 ↔ x ∈ Icc a b := by
  have hp := sub_pos.mpr hab
  rw [abs_le]
  change -1 ≤ 2*(x-a)/(b-a)-1 ∧ 2*(x-a)/(b-a)-1 ≤ 1 ↔ a ≤ x ∧ x ≤ b
  have h0 : -1 ≤ 2*(x-a)/(b-a)-1 ↔ (0:ℝ) ≤ 2*(x-a)/(b-a) := by
    constructor <;> intro h <;> linarith
  have h1 : 2*(x-a)/(b-a)-1 ≤ 1 ↔ 2*(x-a)/(b-a) ≤ 2 := by
    constructor <;> intro h <;> linarith
  rw [h0,h1,le_div_iff₀ hp,div_le_iff₀ hp,zero_mul]
  constructor <;> rintro ⟨h,h'⟩ <;> constructor <;> linarith

def normalizeAxis (a b : ℝ) (hab : a < b) : Plane ≃ₜ Plane :=
  (normalizeRealInterval a b hab).prodCongr (Homeomorph.refl ℝ)

theorem normalizeAxis_real_horizontal (a b : ℝ) (hab : a < b) (x : ℝ) :
    normalizeAxis a b hab (horizontalAxis x) =
      horizontalAxis (normalizeRealInterval a b hab x) := rfl

theorem normalizeAxis_maps_interval (a b : ℝ) (hab : a < b) :
    normalizeAxis a b hab '' horizontalArc a b = axisSlit := by
  ext x
  constructor
  · rintro ⟨y,⟨u,hu,rfl⟩,rfl⟩
    apply (axisSlit_mem_iff _).mpr
    exact ⟨rfl,(normalizeRealInterval_abs a b hab u).mpr hu⟩
  · intro hx
    obtain ⟨hy,habs⟩ := (axisSlit_mem_iff x).mp hx
    let u := (normalizeRealInterval a b hab).symm x.1
    have hu : normalizeRealInterval a b hab u = x.1 := (normalizeRealInterval a b hab).apply_symm_apply _
    have huI : u ∈ Icc a b := (normalizeRealInterval_abs a b hab u).mp (hu.symm ▸ habs)
    refine ⟨horizontalAxis u,⟨u,huI,rfl⟩,?_⟩
    exact Prod.ext hu hy.symm

theorem true_terminal_arc_has_actual_slit_chart
    {g : Plane ≃ₜ Plane} {m p : Plane} {α : Path p (g p)}
    (hα : TranslationArcAt m p α) (h2 : g (g p) ≠ p)
    {F : FirstArcContact g α} (B : FirstBrownCrop F) (A : OrderedAxisChart α) :
    ∃ C : Plane ≃ₜ Plane, C (orbitPoint g p F.iterate) = west ∧ C B.croppedPoint = east ∧
      C '' range (trueTerminal B) = axisSlit := by
  let U := ordered_axis_chart_iterated_arc A F.iterate
  let a := (U.coords (orbitPoint g p F.iterate)).1
  let b := (U.coords B.croppedPoint).1
  have hentry := firstContact_entry_pos hα h2 F
  have hEnd : orbitArc g α F.iterate F.entry = B.croppedPoint := B.cut_hits.symm
  have hStart : orbitArc g α F.iterate 0 = orbitPoint g p F.iterate := (orbitArc g α F.iterate).source
  have hab : a < b := by
    have h := U.strictly_increasing hentry
    change (U.coords (orbitArc g α F.iterate 0)).1 < (U.coords (orbitArc g α F.iterate F.entry)).1 at h
    rwa [hStart,hEnd] at h
  have ha0 : U.coords (orbitPoint g p F.iterate) = horizontalAxis a :=
    Prod.ext rfl (by
      have h := U.on_axis 0
      change (U.coords (orbitArc g α F.iterate 0)).2=0 at h
      rwa [hStart] at h)
  have hb0 : U.coords B.croppedPoint = horizontalAxis b :=
    Prod.ext rfl (by
      have h := U.on_axis F.entry
      change (U.coords (orbitArc g α F.iterate F.entry)).2=0 at h
      rwa [hEnd] at h)
  let C := U.coords.trans (normalizeAxis a b hab)
  refine ⟨C,?_ ,?_ ,?_⟩
  · change normalizeAxis a b hab (U.coords (orbitPoint g p F.iterate)) = west
    rw [ha0,normalizeAxis_real_horizontal,normalizeRealInterval_left]
    rfl
  · change normalizeAxis a b hab (U.coords B.croppedPoint) = east
    rw [hb0,normalizeAxis_real_horizontal,normalizeRealInterval_right]
    rfl
  · rw [trueTerminal_range]
    have he : U.coords '' finalOrbitPrefix F = horizontalArc a b := by
      have h := ordered_axis_chart_maps_prefix U F.entry
      rwa [hEnd] at h
    change (normalizeAxis a b hab ∘ U.coords) '' finalOrbitPrefix F = axisSlit
    rw [Set.image_comp,he,normalizeAxis_maps_interval]

#print axioms normalizeAxis_maps_interval
#print axioms true_terminal_arc_has_actual_slit_chart
end CannasHarness.Ch05ActualTerminalSlitChart
