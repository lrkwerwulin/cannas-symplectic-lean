import CannasHarness.Chapter21ActualUnitaryDeterminantCoordinates
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
A genuine local adapted determinant chart in the original U(n), with
its unchanged Gram atlas and unchanged U(1) cut chart. The exact prior
model coordinate is not altered: we restrict its IFT open partial
homeomorphism to the honest original chart domains and open invertible-
derivative locus. Its native inverse is smooth on the entire restricted
target. The scalar-zero slice is the literal determinant-one condition.
This is a chart of U(n), not a new atlas on SU(n).
-/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option warningAsError true
noncomputable section

open Function Set
open scoped Manifold ContDiff Matrix.Norms.Operator
namespace CannasHarness.Chapter21ActualUnitaryDeterminantOpenChart

open Smooth.Ch26FullUnitary
open Chapter21ActualUnitaryOneCircle Chapter21ActualUnitaryOneNativeCircle
  Chapter21ActualUnitaryDeterminantSplit Chapter21ActualUnitaryDeterminantKernel
  Chapter21ActualUnitaryDeterminantCoordinates
open Chapter29LiteralBookSphereNativePhase (phaseChartSign)

variable {n : Type*} [Fintype n] [DecidableEq n]
local notation "UG" => Matrix.unitaryGroup n ℂ
local notation "K" => URealSkew n
local notation "IK" => 𝓘(ℝ,K)
local notation "IR" => 𝓘(ℝ,ℝ)

attribute [local instance] actualUTranslatedNormalAtlas actualUTranslatedNormalManifold
  unitaryOneNativeChartedSpace unitaryOne_isManifold

private local instance completeGramModel : CompleteSpace K :=
  FiniteDimensional.complete ℝ K

section SelfChart

variable {E N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace N]
  [ChartedSpace E N]

private theorem extSelf_forward (x : N) :
    ((extChartAt 𝓘(ℝ,E) x) : N → E) = chartAt E x := by
  rw [extChartAt_coe, modelWithCornersSelf_coe, id_comp]

private theorem extSelf_backward (x : N) :
    ((extChartAt 𝓘(ℝ,E) x).symm : E → N) = (chartAt E x).symm := by
  rw [extChartAt_coe_symm, modelWithCornersSelf_coe_symm, comp_id]

private theorem extSelf_target (x : N) :
    (extChartAt 𝓘(ℝ,E) x).target = (chartAt E x).target := by
  rw [extChartAt_target, modelWithCornersSelf_coe_symm, preimage_id_eq,
    ModelWithCorners.range_eq_univ, inter_univ]
  rfl

private theorem extSelf_center_in_target (x : N) :
    extChartAt 𝓘(ℝ,E) x x ∈ (chartAt E x).target := by
  rw [← extSelf_target]
  exact mem_extChartAt_target x

private theorem chartSelf_smoothOn [IsManifold 𝓘(ℝ,E) ∞ N] (x : N) :
    ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (chartAt E x) (chartAt E x).source := by
  simpa only [extSelf_forward] using
    (contMDiffOn_extChartAt (I := 𝓘(ℝ,E)) (n := ∞) (x := x))

private theorem chartSelf_inverse_smoothOn [IsManifold 𝓘(ℝ,E) ∞ N] (x : N) :
    ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (chartAt E x).symm (chartAt E x).target := by
  simpa only [extSelf_backward, extSelf_target] using
    (contMDiffOn_extChartAt_symm (I := 𝓘(ℝ,E)) (n := ∞) x)

end SelfChart

/-- The target charts for the original normalization and determinant. -/
def detCoordinateReadoutDomain (j : n) (g : UG) : Set UG :=
  (normalizeToSU j) ⁻¹' (chartAt K (normalizeToSU j g)).source ∩
    (unitaryDet : UG → U1) ⁻¹' (chartAt ℝ (unitaryDet g)).source

theorem detCoordinateReadoutDomain_open (j : n) (g : UG) :
    IsOpen (detCoordinateReadoutDomain j g) :=
  ((normalizeToSU_smooth j).continuous.isOpen_preimage _ (chartAt K _).open_source).inter
    (unitaryDet_smooth.continuous.isOpen_preimage _ (chartAt ℝ _).open_source)

/-- Exactly where all three original native coordinates may be used. -/
def detCoordinateModelWindow (j : n) (g : UG) : Set K :=
  (chartAt K g).target ∩ (chartAt K g).symm ⁻¹' detCoordinateReadoutDomain j g

theorem detCoordinateModelWindow_open (j : n) (g : UG) :
    IsOpen (detCoordinateModelWindow j g) :=
  (chartAt K g).isOpen_inter_preimage_symm (detCoordinateReadoutDomain_open j g)

theorem detCoordinateModelWindow_center (j : n) (g : UG) :
    extChartAt IK g g ∈ detCoordinateModelWindow j g := by
  have h₀ : (chartAt K g).symm (extChartAt IK g g) = g := by
    rw [extSelf_forward]
    exact (chartAt K g).left_inv (mem_chart_source K g)
  refine ⟨extSelf_center_in_target g, ?_⟩
  change (chartAt K g).symm (extChartAt IK g g) ∈ detCoordinateReadoutDomain j g
  rw [h₀]
  exact ⟨mem_chart_source K (normalizeToSU j g), mem_chart_source ℝ (unitaryDet g)⟩

private theorem writtenGerm_smoothOn
    {E N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace N] [ChartedSpace E N]
    [IsManifold 𝓘(ℝ,E) ∞ N]
    (g : UG) {f : UG → N} {s : Set K} (hf : ContMDiff IK 𝓘(ℝ,E) ∞ f)
    (hs : s ⊆ (chartAt K g).target)
    (ht : MapsTo (f ∘ (chartAt K g).symm) s (chartAt E (f g)).source) :
    ContDiffOn ℝ ∞ (writtenInExtChartAt IK 𝓘(ℝ,E) g f) s := by
  have h₀ : ContMDiffOn IK IK ∞ (chartAt K g).symm s :=
    (chartSelf_inverse_smoothOn g).mono hs
  have h₁ : ContMDiffOn IK 𝓘(ℝ,E) ∞ (f ∘ (chartAt K g).symm) s :=
    hf.comp_contMDiffOn h₀
  have h₂ : ContMDiffOn IK 𝓘(ℝ,E) ∞
      (chartAt E (f g) ∘ f ∘ (chartAt K g).symm) s :=
    (chartSelf_smoothOn (f g)).comp h₁ ht
  simpa only [writtenInExtChartAt, extSelf_forward, extSelf_backward] using h₂.contDiffOn

theorem nativeDetCoordinates_contDiffOn_window (j : n) (g : UG) (hg : unitaryDet g = 1) :
    ContDiffOn ℝ ∞ (nativeDetCoordinates j g hg) (detCoordinateModelWindow j g) := by
  let P : K →L[ℝ] NativeDetKernel g := nativeNormToKernel j g hg
  have hp : ContDiff ℝ ∞ (P : K → NativeDetKernel g) :=
    ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := K) (F := NativeDetKernel g) P
  have hn := writtenGerm_smoothOn g (normalizeToSU_smooth j)
    (s := detCoordinateModelWindow j g) (fun _ hx => hx.1) (fun _ hx => hx.2.1)
  have hd := writtenGerm_smoothOn g unitaryDet_smooth
    (s := detCoordinateModelWindow j g) (fun _ hx => hx.1) (fun _ hx => hx.2.2)
  exact (hp.comp_contDiffOn hn).prodMk hd

/-- The actual invertible-derivative locus inside the genuine coordinate window. -/
def detCoordinateRegularWindow (j : n) (g : UG) (hg : unitaryDet g = 1) : Set K :=
  detCoordinateModelWindow j g ∩
    fderiv ℝ (nativeDetCoordinates j g hg) ⁻¹'
      Set.range ((↑) : (K ≃L[ℝ] (NativeDetKernel g × ℝ)) → (K →L[ℝ] (NativeDetKernel g × ℝ)))

private theorem regularWindow_open_of_contDiff
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {s : Set E}
    (hf : ContDiffOn ℝ ∞ f s) (hs : IsOpen s) :
    IsOpen (s ∩ fderiv ℝ f ⁻¹'
      Set.range ((↑) : (E ≃L[ℝ] F) → (E →L[ℝ] F))) :=
  (hf.continuousOn_fderiv_of_isOpen hs (by simp)).isOpen_inter_preimage hs
    (ContinuousLinearEquiv.isOpen (𝕜 := ℝ) (E := E) (F := F))

theorem detCoordinateRegularWindow_open (j : n) (g : UG) (hg : unitaryDet g = 1) :
    IsOpen (detCoordinateRegularWindow j g hg) :=
  regularWindow_open_of_contDiff (E := K) (F := NativeDetKernel g × ℝ)
    (nativeDetCoordinates_contDiffOn_window j g hg) (detCoordinateModelWindow_open j g)

theorem detCoordinateRegularWindow_center (j : n) (g : UG) (hg : unitaryDet g = 1) :
    extChartAt IK g g ∈ detCoordinateRegularWindow j g hg :=
  ⟨detCoordinateModelWindow_center j g,
    ⟨nativeDetCoordinateLinearEquiv j g hg, (nativeDetCoordinates_hasFDerivAt j g hg).fderiv.symm⟩⟩

private def detCoordinateIFTWithCenter (j : n) (g : UG) (hg : unitaryDet g = 1) :
    {e : OpenPartialHomeomorph K (NativeDetKernel g × ℝ) // extChartAt IK g g ∈ e.source} := by
  let f : K → (NativeDetKernel g × ℝ) := nativeDetCoordinates j g hg
  let e : K ≃L[ℝ] (NativeDetKernel g × ℝ) := nativeDetCoordinateLinearEquiv j g hg
  let x : K := extChartAt IK g g
  have hc : ContDiffAt ℝ ∞ f x := nativeDetCoordinates_contDiffAt j g hg
  have hd : HasFDerivAt f (e : K →L[ℝ] (NativeDetKernel g × ℝ)) x :=
    nativeDetCoordinates_hasFDerivAt j g hg
  have hs : HasStrictFDerivAt f (e : K →L[ℝ] (NativeDetKernel g × ℝ)) x :=
    hc.hasStrictFDerivAt' hd (by simp)
  exact ⟨hs.toOpenPartialHomeomorph f, hs.mem_toOpenPartialHomeomorph_source⟩

def detCoordinateIFT (j : n) (g : UG) (hg : unitaryDet g = 1) :
    OpenPartialHomeomorph K (NativeDetKernel g × ℝ) :=
  (detCoordinateIFTWithCenter j g hg).val

theorem detCoordinateIFT_center (j : n) (g : UG) (hg : unitaryDet g = 1) :
    extChartAt IK g g ∈ (detCoordinateIFT j g hg).source :=
  (detCoordinateIFTWithCenter j g hg).property

def detCoordinateRestrictedIFT (j : n) (g : UG) (hg : unitaryDet g = 1) :
    OpenPartialHomeomorph K (NativeDetKernel g × ℝ) :=
  (detCoordinateIFT j g hg).restrOpen _ (detCoordinateRegularWindow_open j g hg)

theorem detCoordinateRestrictedIFT_source (j : n) (g : UG) (hg : unitaryDet g = 1) :
    (detCoordinateRestrictedIFT j g hg).source =
      (detCoordinateIFT j g hg).source ∩ detCoordinateRegularWindow j g hg :=
  rfl

theorem detCoordinateRestrictedIFT_target (j : n) (g : UG) (hg : unitaryDet g = 1) :
    (detCoordinateRestrictedIFT j g hg).target =
      (detCoordinateIFT j g hg).target ∩
        (detCoordinateIFT j g hg).symm ⁻¹' detCoordinateRegularWindow j g hg :=
  rfl

theorem detCoordinateRestrictedIFT_inverse_smoothOn (j : n) (g : UG) (hg : unitaryDet g = 1) :
    ContDiffOn ℝ ∞ (detCoordinateRestrictedIFT j g hg).symm
      (detCoordinateRestrictedIFT j g hg).target := by
  intro y hy
  have hy' : y ∈ (detCoordinateIFT j g hg).target ∧
      (detCoordinateIFT j g hg).symm y ∈ detCoordinateRegularWindow j g hg := hy
  obtain ⟨hy₀, hx, e, he⟩ := hy'
  have hF : ContDiffAt ℝ ∞ (nativeDetCoordinates j g hg) ((detCoordinateIFT j g hg).symm y) :=
    (nativeDetCoordinates_contDiffOn_window j g hg).contDiffAt
      ((detCoordinateModelWindow_open j g).mem_nhds hx)
  have hD : HasFDerivAt (nativeDetCoordinates j g hg) (e : K →L[ℝ] _)
      ((detCoordinateIFT j g hg).symm y) := by
    rw [he]
    exact (hF.differentiableAt (by simp)).hasFDerivAt
  change ContDiffWithinAt ℝ ∞ (detCoordinateIFT j g hg).symm _ y
  let B := NativeDetKernel g × ℝ
  let φ : OpenPartialHomeomorph K B := detCoordinateIFT j g hg
  have hφ : (φ : K → B) = nativeDetCoordinates j g hg := rfl
  have hF' : ContDiffAt ℝ ∞ (φ : K → B) (φ.symm y) := by
    rw [hφ]
    exact hF
  have hD' : HasFDerivAt (φ : K → B) (e : K →L[ℝ] B) (φ.symm y) := by
    rw [hφ]
    exact hD
  exact (OpenPartialHomeomorph.contDiffAt_symm (𝕜 := ℝ) (E := K) (F := B)
    φ (f₀' := e) (a := y) hy₀ hD' hF').contDiffWithinAt

/-- A real open chart of the original unitary manifold, obtained by
composing the unchanged Gram chart with the restricted true IFT chart. -/
def nativeDetOpenChart (j : n) (g : UG) (hg : unitaryDet g = 1) :
    OpenPartialHomeomorph UG (NativeDetKernel g × ℝ) :=
  (chartAt K g).trans (detCoordinateRestrictedIFT j g hg)

theorem nativeDetOpenChart_source (j : n) (g : UG) (hg : unitaryDet g = 1) :
    (nativeDetOpenChart j g hg).source =
      (chartAt K g).source ∩ (chartAt K g) ⁻¹' (detCoordinateRestrictedIFT j g hg).source :=
  OpenPartialHomeomorph.trans_source _ _

theorem nativeDetOpenChart_target (j : n) (g : UG) (hg : unitaryDet g = 1) :
    (nativeDetOpenChart j g hg).target = (detCoordinateRestrictedIFT j g hg).target := by
  rw [nativeDetOpenChart, OpenPartialHomeomorph.trans_target]
  apply inter_eq_left.mpr
  intro y hy
  have hx := (detCoordinateRestrictedIFT j g hg).map_target hy
  exact hx.2.1.1

theorem nativeDetOpenChart_center (j : n) (g : UG) (hg : unitaryDet g = 1) :
    g ∈ (nativeDetOpenChart j g hg).source := by
  rw [nativeDetOpenChart_source]
  refine ⟨mem_chart_source K g, ?_⟩
  change chartAt K g g ∈ (detCoordinateRestrictedIFT j g hg).source
  rw [← extSelf_forward g, detCoordinateRestrictedIFT_source]
  exact ⟨detCoordinateIFT_center j g hg, detCoordinateRegularWindow_center j g hg⟩

theorem nativeDetOpenChart_apply (j : n) (g : UG) (hg : unitaryDet g = 1) (q : UG) :
    nativeDetOpenChart j g hg q = nativeDetCoordinates j g hg (chartAt K g q) :=
  rfl

theorem nativeDetOpenChart_forward_smoothOn (j : n) (g : UG) (hg : unitaryDet g = 1) :
    ContMDiffOn IK 𝓘(ℝ,NativeDetKernel g × ℝ) ∞ (nativeDetOpenChart j g hg)
      (nativeDetOpenChart j g hg).source := by
  rw [nativeDetOpenChart_source]
  have hF := (nativeDetCoordinates_contDiffOn_window j g hg).contMDiffOn
  exact hF.comp ((chartSelf_smoothOn g).mono inter_subset_left)
    (fun _ hx => hx.2.2.1)

theorem nativeDetOpenChart_inverse_smoothOn (j : n) (g : UG) (hg : unitaryDet g = 1) :
    ContMDiffOn 𝓘(ℝ,NativeDetKernel g × ℝ) IK ∞ (nativeDetOpenChart j g hg).symm
      (nativeDetOpenChart j g hg).target := by
  rw [nativeDetOpenChart_target]
  have hF := (detCoordinateRestrictedIFT_inverse_smoothOn j g hg).contMDiffOn
  exact (chartSelf_inverse_smoothOn g).comp hF (fun y hy =>
    ((detCoordinateRestrictedIFT j g hg).map_target hy).2.1.1)

private theorem unitaryOne_cut_at_identity : chartAt ℝ (1 : U1) = unitaryOneCutChart false := by
  classical
  have h : (1 : U1) ∈ (unitaryOneCutChart false).source := by
    rw [unitaryOneCutChart_source]
    norm_num [phaseChartSign, entry]
  change (if (1 : U1) ∈ (unitaryOneCutChart false).source then
    unitaryOneCutChart false else unitaryOneCutChart true) = _
  rw [if_pos h]

private theorem unitaryOne_chart_identity_zero : chartAt ℝ (1 : U1) (1 : U1) = 0 := by
  rw [unitaryOne_cut_at_identity, unitaryOneCutChart_apply]
  simp [phaseChartSign, entry]

/-- The genuine second coordinate on the restricted native open source
is the actual cut chart of the original determinant value. -/
theorem nativeDetOpenChart_snd (j : n) (g : UG) (hg : unitaryDet g = 1) {q : UG}
    (hq : q ∈ (nativeDetOpenChart j g hg).source) :
    (nativeDetOpenChart j g hg q).2 = chartAt ℝ (unitaryDet g) (unitaryDet q) := by
  have hq₀ := hq.1
  rw [nativeDetOpenChart_apply]
  change extChartAt IR (unitaryDet g)
    (unitaryDet ((extChartAt IK g).symm (chartAt K g q))) = _
  rw [extSelf_forward, extSelf_backward, (chartAt K g).left_inv hq₀]

/-- The scalar-zero slice is the author's literal determinant-one subset
on this restricted open source, with no unspecified phase lift. -/
theorem nativeDetOpenChart_snd_zero_iff_special (j : n) (g : UG) (hg : unitaryDet g = 1) {q : UG}
    (hq : q ∈ (nativeDetOpenChart j g hg).source) :
    (nativeDetOpenChart j g hg q).2 = 0 ↔ q.val ∈ Matrix.specialUnitaryGroup n ℂ := by
  have hq₀ := hq.1
  have hqwin : chartAt K g q ∈ detCoordinateModelWindow j g := hq.2.2.1
  have hδchart : unitaryDet q ∈ (chartAt ℝ (unitaryDet g)).source := by
    have hh : unitaryDet ((chartAt K g).symm (chartAt K g q)) ∈
        (chartAt ℝ (unitaryDet g)).source := hqwin.2.2
    simpa only [(chartAt K g).left_inv hq₀] using hh
  rw [nativeDetOpenChart_snd j g hg hq, hg, ← unitaryDet_eq_one_iff_special]
  have h1 : (1 : U1) ∈ (chartAt ℝ (1 : U1)).source := mem_chart_source ℝ _
  constructor
  · intro hv
    have hq₁ : unitaryDet q ∈ (chartAt ℝ (1 : U1)).source := hg ▸ hδchart
    apply (chartAt ℝ (1 : U1)).injOn hq₁ h1
    rw [hv, unitaryOne_chart_identity_zero]
  · intro hv
    rw [hv, unitaryOne_chart_identity_zero]

#print axioms nativeDetCoordinates_contDiffOn_window
#print axioms detCoordinateRegularWindow_open
#print axioms detCoordinateRestrictedIFT_inverse_smoothOn
#print axioms nativeDetOpenChart_center
#print axioms nativeDetOpenChart_target
#print axioms nativeDetOpenChart_forward_smoothOn
#print axioms nativeDetOpenChart_inverse_smoothOn
#print axioms nativeDetOpenChart_snd_zero_iff_special
end CannasHarness.Chapter21ActualUnitaryDeterminantOpenChart
