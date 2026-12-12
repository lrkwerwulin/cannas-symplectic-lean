import CannasHarness.Chapter29ActualBoundaryPivotGauge
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 12000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Module Topology
namespace CannasHarness.Chapter29ActualBoundaryPivotGaugeInverse
open CannasHarness.Chapter28IntegerTorusKernel
open CannasHarness.Chapter28ActualNormalTorusExactness
open CannasHarness.Chapter28MinimalHalfspaceSelection
open CannasHarness.Chapter28SelectedIntegralSurjectivity
open CannasHarness.Chapter29AffineKernelMomentZero
open CannasHarness.Chapter29OriginalKernelZeroManifold
open CannasHarness.Chapter29ActualZeroFixedKernelDiffeomorph
open CannasHarness.Chapter29OriginalKernelPivotData
open CannasHarness.Chapter29ActualBoundaryPivotData
open CannasHarness.Chapter29ActualBoundaryPivotOpenSlice
open CannasHarness.Chapter29ActualBoundaryPivotGauge
variable {D I : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  (Gamma : AddSubgroup D) (normal : I→Gamma) (bounds : I→ℝ) {m n : ℕ}
  (Z0 : Basis (Fin m) ℤ Gamma) (R0 : Basis (Fin m) ℝ D) (h0 : ∀i,(Z0 i).val=R0 i)
  (P : Set (D→L[ℝ]ℝ))
  (S : ActualIrredundantHalfspaceSelection (actualOriginalNormalEvaluation Gamma normal) bounds P)
  {xi : D→L[ℝ]ℝ} (B : ActualBoundaryPivotData (n:=n) Gamma normal bounds P S xi)
local notation "NN" => ActualBoundaryNonpivot Gamma normal bounds P S B
local notation "Z" => ActualOriginalKernelZeroLevel Gamma normal bounds S.indices
local notation "OrigN" => (literalIntegerTorusMap (actualSelectedNormalCoordinates Gamma normal Z0 S.indices)).ker
local notation "rot" => actualKernelZeroRotation Gamma normal bounds S.indices
local notation "U" => actualBoundaryLevelWindow Gamma normal bounds P S B
local notation "move" => actualBoundaryLevelWindowRotate Gamma normal bounds Z0 P S B
local notation "gg" => actualBoundaryPositiveGauge Gamma normal bounds Z0 P S B
local notation "normZ" => actualBoundaryNormalizedLevelPoint Gamma normal bounds Z0 P S B
local notation "W" => actualBoundaryPivotWindow Gamma normal bounds Z0 R0 h0 P S B
local notation "M" => actualBoundaryPivotMoment Gamma normal bounds Z0 R0 h0 P S B
local notation "fill" => actualBoundaryPivotFill Gamma normal bounds Z0 R0 h0 P S B
local notation "secZ" => actualBoundaryPivotZeroSection Gamma normal bounds Z0 R0 h0 P S B
local notation "E" => actualPivotIndexEquiv B.pivot.index

omit [FiniteDimensional ℝ D] in
/-- The literal gauge representatives depend continuously on the
actual open level input,using the native subgroup topology. -/
theorem actualBoundaryNormalizedLevelPoint_continuous : Continuous normZ := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro i
  have hg : Continuous (fun z : U↦((gg z).val i : ℂ)) :=
    (continuous_subtype_val : Continuous (fun g : Circle↦(g : ℂ))).comp
      ((continuous_apply i).comp (continuous_subtype_val.comp
        (actualBoundaryPositiveGauge_continuous Gamma normal bounds Z0 P S B)))
  have hz : Continuous (fun z : U↦z.val.val i) :=
    (continuous_apply i).comp (continuous_subtype_val.comp continuous_subtype_val)
  exact hg.mul hz

/-- Genuine local coordinate readout on the level. Its values lie in
the actual open complex model;no feasibility assertion is supplied. -/
def actualBoundaryPivotGaugeRead (z : U) : W := by
  let w : Fin n→ℂ := fun k↦(normZ z).val (B.pivot.index k)
  refine ⟨w,?_⟩
  obtain ⟨a,ha⟩ := (actual_restricted_zero_iff_original_covector Gamma normal bounds S.indices (normZ z).val).mp (normZ z).property
  have hM : M w=a := actualBoundaryPivotMoment_eq_of_pivot_norms Gamma normal bounds Z0 R0 h0 P S B
    w a (fun k↦ha (B.pivot.index k))
  intro i
  rw [hM]
  have hn : (normZ z).val i.val≠0 :=
    actualBoundaryLevelWindow_rotation Gamma normal bounds P S B (gg z).val z i
  have hp : 0<Complex.normSq ((normZ z).val i.val) := by
    rw [Complex.normSq_eq_norm_sq]
    exact sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hn)
  linarith [ha i.val]
local notation "readW" => actualBoundaryPivotGaugeRead Gamma normal bounds Z0 R0 h0 P S B

theorem actualBoundaryPivotGaugeRead_continuous : Continuous readW := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro k
  exact (continuous_apply (B.pivot.index k)).comp
    (continuous_subtype_val.comp (actualBoundaryNormalizedLevelPoint_continuous Gamma normal bounds Z0 P S B))

theorem actualBoundaryPivotGaugeRead_orbit_invariant (g : OrigN) (z : U) :
    readW (move g z)=readW z := by
  apply Subtype.ext
  funext k
  exact congrArg (fun a : Z↦a.val (B.pivot.index k))
    (actualBoundaryNormalizedLevelPoint_orbit_invariant Gamma normal bounds Z0 P S B g z)

theorem actualBoundaryPivotZeroSection_continuous : Continuous secZ := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro i
  obtain ⟨k|c,rfl⟩ := (E).surjective i
  · simp only [actualPivotIndexEquiv_pivot,actualBoundaryPivotFill_pivot]
    exact (continuous_apply k).comp continuous_subtype_val
  · simp only [actualPivotIndexEquiv_free,actualBoundaryPivotFill_nonpivot]
    have hm : Continuous (fun w : W↦M w.val (normal c.val.val).val) :=
      (ContinuousLinearMap.apply ℝ ℝ (normal c.val.val).val).continuous.comp
        ((actualBoundaryPivotMoment_contDiff Gamma normal bounds Z0 R0 h0 P S B).continuous.comp continuous_subtype_val)
    exact Complex.ofRealCLM.continuous.comp (Real.continuous_sqrt.comp
      (continuous_const.mul (continuous_const.sub hm)))

/-- Actual section readout left inverse on the entire open complex
pivot window,including zero pivot coordinates. -/
theorem actualBoundaryPivotGaugeRead_section (w : W) :
    readW ⟨secZ w,actualBoundaryPivotZeroSection_mem_levelWindow Gamma normal bounds Z0 R0 h0 P S B w⟩=w := by
  let z : U := ⟨secZ w,actualBoundaryPivotZeroSection_mem_levelWindow Gamma normal bounds Z0 R0 h0 P S B w⟩
  apply Subtype.ext
  funext k
  change (rot (gg z).val z.val).val (B.pivot.index k)=w.val k
  have hg : gg z=1 := actualBoundaryPositiveGauge_on_slice Gamma normal bounds Z0 R0 h0 P S B w
  rw [hg]
  change (rot 1 (secZ w)).val (B.pivot.index k)=w.val k
  rw [actualKernelZeroRotation_one]
  exact actualBoundaryPivotFill_pivot Gamma normal bounds Z0 R0 h0 P S B w.val k

/-- Every actual level point in this window is related by an ACTUAL
element of the WHOLE original N to exactly the reconstructed slice
point at its gauge readout. The nonpivot square roots are literal. -/
theorem actualBoundaryPivotZeroSection_gaugeRead (z : U) : secZ (readW z)=normZ z := by
  let w := (readW z).val
  obtain ⟨a,ha⟩ := (actual_restricted_zero_iff_original_covector Gamma normal bounds S.indices (normZ z).val).mp (normZ z).property
  have hM : M w=a := actualBoundaryPivotMoment_eq_of_pivot_norms Gamma normal bounds Z0 R0 h0 P S B
    w a (fun k↦ha (B.pivot.index k))
  apply Subtype.ext
  funext i
  change fill w i=(normZ z).val i
  obtain ⟨k|c,rfl⟩ := (E).surjective i
  · rw [actualPivotIndexEquiv_pivot,actualBoundaryPivotFill_pivot]
    rfl
  · rw [actualPivotIndexEquiv_free,actualBoundaryPivotFill_nonpivot]
    have hn := ha c.val
    rw [actualBoundaryNormalizedLevelPoint_nonpivot,Complex.normSq_ofReal] at hn
    rw [hM,←hn,←pow_two,Real.sqrt_sq_eq_abs,abs_of_nonneg (norm_nonneg _),
      actualBoundaryNormalizedLevelPoint_nonpivot]
end CannasHarness.Chapter29ActualBoundaryPivotGaugeInverse
