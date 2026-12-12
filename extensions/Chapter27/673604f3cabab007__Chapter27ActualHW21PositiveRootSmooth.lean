import CannasHarness.Chapter27ActualHW21PositiveSquareRoot

/-!
# Smooth dependence of the actual positive root, with no eigenframe

Only the center operator's positive metric is used. Positivity of a
nearby inverse branch for that fixed metric is open on the full
endomorphism space, by compactness of the unit sphere. This identifies
the inverse branch with the canonical positive root on every nearby
positive-spectrum datum, including when the metric of that datum differs.
-/

set_option autoImplicit false
set_option warningAsError true
set_option quotPrecheck false
set_option maxHeartbeats 2700000

noncomputable section
open Function Module Set Filter Topology
open scoped ContDiff

namespace CannasHarness.Smooth.Ch27HW21PositivePolar

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A uniform open window for positivity of the two-variable
expression g(Sx,x), without requiring that the nearby S be symmetric. -/
theorem hw21MetricOperatorPositive_openWindow (g : LinearMap.BilinForm ℝ E) (S : End E)
    (hS : ∀ x, x ≠ 0 → 0 < g (S x) x) :
    ∃ U : Set (End E), IsOpen U ∧ S ∈ U ∧ ∀ T ∈ U, ∀ x, x ≠ 0 → 0 < g (T x) x := by
  let Z := {p : End E × E | 0 < g (p.1 p.2) p.2}
  let K := Metric.sphere (0 : E) 1
  let liftSecond : (E →ₗ[ℝ] ℝ) ≃ₗ[ℝ] (E →L[ℝ] ℝ) := LinearMap.toContinuousLinearMap
  let gc : E →L[ℝ] E →L[ℝ] ℝ := (liftSecond.toLinearMap.comp g).toContinuousLinearMap
  have hEval : Continuous (fun p : End E × E => g (p.1 p.2) p.2) :=
    (gc.continuous.comp (continuous_fst.clm_apply continuous_snd)).clm_apply
      continuous_snd
  have hZ : IsOpen Z := isOpen_lt continuous_const hEval
  have hK : IsCompact K := isCompact_sphere _ _
  have hSub : ({S} : Set (End E)) ×ˢ K ⊆ Z := by
    rintro ⟨T,x⟩ ⟨hTS,hx⟩
    obtain rfl : T = S := hTS
    have hn : x ≠ 0 := by
      intro hh
      subst x
      change dist (0 : E) 0 = 1 at hx
      simp at hx
    exact hS x hn
  obtain ⟨U,V,hU,_,hSU,hKV,hUV⟩ :=
    generalized_tube_lemma isCompact_singleton hK hZ hSub
  refine ⟨U,hU,hSU (mem_singleton S),?_⟩
  intro T hT x hx
  have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx
  let u := (‖x‖⁻¹ : ℝ) • x
  have hu : u ∈ K := by
    change dist ((‖x‖⁻¹ : ℝ) • x) 0 = 1
    rw [dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hn.le),
      inv_mul_cancel₀ hn.ne']
  have hxu : x = ‖x‖ • u := by
    change x = ‖x‖ • ((‖x‖⁻¹ : ℝ) • x)
    rw [smul_smul,mul_inv_cancel₀ hn.ne',one_smul]
  have huv : 0 < g (T u) u :=
    show (T,u) ∈ Z from hUV (show (T,u) ∈ U ×ˢ V from ⟨hT,hKV hu⟩)
  calc
    0 < ‖x‖ * (‖x‖ * g (T u) u) := mul_pos hn (mul_pos hn huv)
    _ = g (T (‖x‖ • u)) (‖x‖ • u) := by
      simp only [map_smul,LinearMap.smul_apply,smul_eq_mul]
    _ = g (T x) x := congrArg (fun z => g (T z) z) hxu.symm

/-- A genuine smooth local inverse of the literal square map, on the
whole endomorphism algebra, whose restriction to the positive-spectrum
locus agrees with the chosen canonical root. The IFT and its derivative
openness provide smoothness on an actual open neighborhood. -/
theorem hw21PositiveRoot_local_extension (B : End E) (g : LinearMap.BilinForm ℝ E)
    (hSym : ∀ x y, g x y = g y x) (hPos : ∀ x, x ≠ 0 → 0 < g x x)
    (hAdj : ∀ x y, g (B x) y = g x (B y)) (hPosB : ∀ x, x ≠ 0 → 0 < g (B x) x) :
    ∃ U : Set (End E), IsOpen U ∧ B ∈ U ∧ ∃ f : End E → End E,
      f B = hw21PositiveRoot B ∧ ContDiffOn ℝ ∞ f U ∧
      (∀ C ∈ U, hw21Square (f C) = C) ∧
      ∀ C ∈ U, hw21PositiveSpectrum C → f C = hw21PositiveRoot C := by
  letI : CompleteSpace (End E) := FiniteDimensional.complete ℝ (End E)
  let S := hw21PositiveRoot B
  have hB := hw21PositiveSpectrum_of_positiveMetric g B hSym hPos hAdj hPosB
  obtain ⟨hSB, hS⟩ := hw21PositiveRoot_spec B hB
  have hSP := (hw21PositiveRoot_metric g B hSym hPos hAdj hPosB).2
  obtain ⟨P,hP,hSP₀,hPP⟩ := hw21MetricOperatorPositive_openWindow g S hSP
  let L := hw21SylvesterEquiv S S hS hS
  have hD : HasFDerivAt hw21Square (L : End (End E)) S := by
    rw [hw21SylvesterEquiv_coe]
    exact hw21Square_hasFDerivAt S
  have hSq := hw21Square_smooth (E := E)
  let e : OpenPartialHomeomorph (End E) (End E) :=
    hSq.contDiffAt.toOpenPartialHomeomorph hw21Square hD (by simp)
  have hSe : S ∈ e.source := hSq.contDiffAt.mem_toOpenPartialHomeomorph_source hD (by simp)
  have heB : B ∈ e.target := by
    rw [← hSB]
    exact e.map_source hSe
  have heS : e.symm B = S := by
    rw [← hSB]
    exact e.left_inv hSe
  let W := {x : End E | ∃ A : End E ≃L[ℝ] End E, (A : End (End E)) = fderiv ℝ hw21Square x}
  have hW : W ∈ 𝓝 S := by
    have hL := L.nhds
    rw [← hD.fderiv] at hL
    exact ((hSq.of_le (by simp) : ContDiff ℝ 1 hw21Square).continuous_fderiv
      one_ne_zero).continuousAt.preimage_mem_nhds hL
  obtain ⟨O,hOW,hO,hSO⟩ := mem_nhds_iff.mp hW
  let U := e.target ∩ e.symm ⁻¹' (O ∩ P)
  have hU : IsOpen U := e.isOpen_inter_preimage_symm (hO.inter hP)
  have hBU : B ∈ U := ⟨heB, show e.symm B ∈ O ∩ P by rw [heS]; exact ⟨hSO,hSP₀⟩⟩
  refine ⟨U,hU,hBU,e.symm,heS,?_,fun C hC => e.right_inv hC.1,?_⟩
  · intro C hC
    obtain ⟨A,hA⟩ := hOW hC.2.1
    have hDA : HasFDerivAt hw21Square (A : End (End E)) (e.symm C) := by
      rw [hA]
      exact (hSq.differentiable (by simp) _).hasFDerivAt
    exact (e.contDiffAt_symm hC.1 hDA hSq.contDiffAt).contDiffWithinAt
  · intro C hC hCpos
    exact (hw21PositiveRoot_eq_of_fixedMetric hCpos (e.right_inv hC.1) g hPos
      (hPP _ hC.2.2)).symm

/-- The exact operator locus needed for arbitrary varying positive
metrics, with no choice or regularity of witnesses asserted. -/
def hw21PositiveMetricLocus (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    Set (End E) := {B | ∃ g : LinearMap.BilinForm ℝ E,
      (∀ x y, g x y = g y x) ∧ (∀ x, x ≠ 0 → 0 < g x x) ∧
      (∀ x y, g (B x) y = g x (B y)) ∧ ∀ x, x ≠ 0 → 0 < g (B x) x}

theorem hw21PositiveMetricLocus_spectrum {B : End E} (hB : B ∈ hw21PositiveMetricLocus E) :
    hw21PositiveSpectrum B := by
  obtain ⟨g,hs,hp,ha,hb⟩ := hB
  exact hw21PositiveSpectrum_of_positiveMetric g B hs hp ha hb

theorem hw21PositiveRoot_contDiffOn :
    ContDiffOn ℝ ∞ (hw21PositiveRoot : End E → End E) (hw21PositiveMetricLocus E) := by
  intro B hB
  have hB₀ := hB
  obtain ⟨g,hs,hp,ha,hb⟩ := hB
  obtain ⟨U,hU,hBU,f,_,hf,_,he⟩ := hw21PositiveRoot_local_extension B g hs hp ha hb
  refine ((hf B hBU).contDiffAt (hU.mem_nhds hBU)).contDiffWithinAt.congr_of_eventuallyEq_of_mem
    ?_ hB₀
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hBU)] with C hC hCU
  exact (he C hCU (hw21PositiveMetricLocus_spectrum hC)).symm

/-- Smoothness for an actual smooth chart-parametrized original
operator, even when its justifying metric varies with the base. -/
theorem hw21PositiveRoot_family_contDiffOn {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {U : Set X} (B : X → End E) (hB : ContDiffOn ℝ ∞ B U)
    (hPos : MapsTo B U (hw21PositiveMetricLocus E)) :
    ContDiffOn ℝ ∞ (fun x => hw21PositiveRoot (B x)) U :=
  hw21PositiveRoot_contDiffOn.comp hB hPos

#print axioms hw21MetricOperatorPositive_openWindow
#print axioms hw21PositiveRoot_local_extension
#print axioms hw21PositiveMetricLocus_spectrum
#print axioms hw21PositiveRoot_contDiffOn
#print axioms hw21PositiveRoot_family_contDiffOn
end CannasHarness.Smooth.Ch27HW21PositivePolar
