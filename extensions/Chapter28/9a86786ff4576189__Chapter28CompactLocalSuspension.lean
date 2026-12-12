import CannasHarness.Chapter18PlateauChartExtension
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! A genuine compactly supported autonomous suspension agreeing with
an original time-open local field on a whole strip containing [0,1].
The original field is not assumed to extend beyond its spatial domain. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1300000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CannasHarness.Chapter28CompactLocalSuspension
open CannasHarness.Smooth.Ch18PlateauChartExtension
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The literal supported zero extension, not an assumed extension. -/
def compactReadout (O : Set E) (b : E → ℝ) (f : E → F) (x : E) : F := by
  classical
  exact if x ∈ O then b x • f x else 0

theorem compactReadout_smooth {O K : Set E} (hO : IsOpen O)
    (hK : IsCompact K) (hKO : K ⊆ O)
    (b : E → ℝ) (hb : ContDiff ℝ ∞ b) (hzero : ∀ x ∉ K, b x = 0)
    (f : E → F) (hf : ContDiffOn ℝ ∞ f O) :
    ContDiff ℝ ∞ (compactReadout O b f) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ O
  · have hloc := (hb.contDiffAt).smul ((hf x hx).contDiffAt (hO.mem_nhds hx))
    apply hloc.congr_of_eventuallyEq
    filter_upwards [hO.mem_nhds hx] with y hy
    simp only [compactReadout,if_pos hy]
    rfl
  · have hxK : x ∉ K := fun h ↦ hx (hKO h)
    have hloc : compactReadout O b f =ᶠ[𝓝 x] (fun _ ↦ (0 : F)) := by
      filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hxK] with y hy
      by_cases hyO : y ∈ O
      · simp only [compactReadout,if_pos hyO,hzero y hy,zero_smul]
      · simp only [compactReadout,if_neg hyO]
    exact contDiffAt_const.congr_of_eventuallyEq hloc

/-- One on [-1/2,3/2], support within [-3/4,7/4] strictly inside (-1,2). -/
def innerClock (t : ℝ) : ℝ :=
  Real.smoothTransition (4*(t+3/4)) * Real.smoothTransition (4*(7/4-t))

theorem innerClock_smooth : ContDiff ℝ ∞ innerClock :=
  (Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_id.add contDiff_const))).mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_const.sub contDiff_id)))

theorem innerClock_one {t : ℝ} (ht : t ∈ Icc (-1/2 : ℝ) (3/2)) : innerClock t = 1 := by
  unfold innerClock
  rw [Real.smoothTransition.one_of_one_le (by linarith only [ht.1]),
    Real.smoothTransition.one_of_one_le (by linarith only [ht.2]),one_mul]

theorem innerClock_zero {t : ℝ} (ht : t ∉ Icc (-3/4 : ℝ) (7/4)) : innerClock t = 0 := by
  unfold innerClock
  by_cases h : t < -3/4
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith only [h]),zero_mul]
  · have h' : 7/4 < t := lt_of_not_ge (fun h' ↦ ht ⟨le_of_not_gt h,h'⟩)
    have hz : Real.smoothTransition (4*(7/4-t)) = 0 :=
      Real.smoothTransition.zero_of_nonpos (by linarith only [h'])
    rw [hz,mul_zero]

variable [FiniteDimensional ℝ E]
/-- From the ORIGINAL local time-open field, construct a genuine globally
C-infinity compactly supported suspension. Both clock and spatial field
are cut off; agreement on the inner open strip is exact. -/
theorem exists_compact_local_suspension {U : Set E} (hU : IsOpen U) (h0 : (0 : E) ∈ U)
    (X : ℝ × E → E) (hX : ContDiffOn ℝ ∞ X (Ioo (-1 : ℝ) 2 ×ˢ U)) :
    ∃ N : Set E, IsOpen N ∧ (0 : E) ∈ N ∧ N ⊆ U ∧
      ∃ K : Set (ℝ × E), IsCompact K ∧
        ∃ V : ℝ × E → ℝ × E, ContDiff ℝ ∞ V ∧ (∀ q ∉ K, V q = 0) ∧
          ∀ q ∈ Ioo (-1/2 : ℝ) (3/2) ×ˢ N, V q = (1,X q) := by
  obtain ⟨N,K,hN,h0N,hNU,hK,hKU,b,hb,hbone,hbzero⟩ := exists_compact_plateau hU h0
  let O : Set (ℝ × E) := Ioo (-1 : ℝ) 2 ×ˢ U
  let C : Set (ℝ × E) := Icc (-3/4 : ℝ) (7/4) ×ˢ K
  let c : ℝ × E → ℝ := fun q ↦ innerClock q.1 * b q.2
  let Y : ℝ × E → ℝ × E := fun q ↦ (1,X q)
  let V := compactReadout O c Y
  have hC : IsCompact C := isCompact_Icc.prod hK
  have hCO : C ⊆ O := fun q hq ↦ ⟨⟨by linarith [hq.1.1],by linarith [hq.1.2]⟩,hKU hq.2⟩
  have hc : ContDiff ℝ ∞ c := (innerClock_smooth.comp contDiff_fst).mul (hb.comp contDiff_snd)
  have hczero (q : ℝ × E) (hq : q ∉ C) : c q = 0 := by
    by_cases ht : q.1 ∈ Icc (-3/4 : ℝ) (7/4)
    · have hx : q.2 ∉ K := fun hx ↦ hq ⟨ht,hx⟩
      simp only [c,hbzero q.2 hx,mul_zero]
    · simp only [c,innerClock_zero ht,zero_mul]
  have hV : ContDiff ℝ ∞ V := compactReadout_smooth (isOpen_Ioo.prod hU) hC hCO c hc hczero Y
    (contDiffOn_const.prodMk hX)
  refine ⟨N,hN,h0N,hNU,C,hC,V,hV,?_,?_⟩
  · intro q hq
    by_cases ho : q ∈ O
    · simp only [V,compactReadout,if_pos ho,hczero q hq,zero_smul]
    · simp only [V,compactReadout,if_neg ho]
  · intro q hq
    have ho : q ∈ O := ⟨⟨by linarith [hq.1.1],by linarith [hq.1.2]⟩,hNU hq.2⟩
    simp only [V,compactReadout,if_pos ho,c,innerClock_one ⟨hq.1.1.le,hq.1.2.le⟩,
      hbone q.2 hq.2,one_mul,one_smul,Y]

end CannasHarness.Chapter28CompactLocalSuspension
