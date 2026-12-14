import CannasHarness.Chapter24NativeCompactFreeOrbitAtlas
import CannasHarness.Chapter24ActualOrbitProjectionCoordinates
import CannasHarness.Chapter24ActualOrbitFixedProductSection
import CannasHarness.Chapter24ActualOpenInclusionDifferential

/-! Projection and actual through-point sections of the native
compact free orbit quotient, via its retained saturated product. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000
noncomputable section
open Set Filter Function Topology TopologicalSpace Manifold ChartedSpace
open scoped ContDiff Manifold

namespace CannasHarness.Smooth.Ch24NativeCompactFreeOrbitProjection
open Ch24NativeCompactFreeOrbit Ch24ActualOrbitPatchProjection Ch24ActualOrbitCommonModel
open Ch24ActualSliceComplement Ch24ActualFreeActionSlice Ch24ActualOrbitProjectionCoordinates
open Ch24ActualOrbitFixedProductSection Ch24ActualOpenLevel

variable {C K H X : Type}
  [NormedAddCommGroup C] [NormedSpace ℝ C] [FiniteDimensional ℝ C]
  [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K]
  [Group H] [TopologicalSpace H] [CompactSpace H] [ChartedSpace C H] [LieGroup 𝓘(ℝ,C) ∞ H]
  [TopologicalSpace X] [T2Space X] [ChartedSpace K X] [IsManifold 𝓘(ℝ,K) ∞ X]
  (a : SmoothAction C H K X)
  (hf : ∀ (g : H) (x : X), a.action g x = x → g = 1)

local notation "S" => nativeActionSliceGenerator a
local notation "Q" => NativeActionOrbitQuotient a
local notation "q" => nativeActionOrbitProjection a
local notation "F" => NativeOrbitCommonCoordinates C K
local notation "IK" => 𝓘(ℝ,K)
local notation "IF" => 𝓘(ℝ,F)
local notation "AP" => nativeCompactFreeOrbitPatch a hf
local notation "c" => nativeCompactFreeOrbitChart a hf
local notation "Euc" => nativeCompactFreeOrbitCoordinates a hf
local notation "AQ" => nativeCompactFreeOrbitChartedSpace a hf

theorem native_compactFreeOrbitProjection_patch (p : X) :
    let V := actualSliceComplement (S p)
    letI := nativeActionSliceProductCharts C H V
    let s := (AP p).val
    (q ⁻¹' (c p).source = (s.R : Set X)) ∧
      (∀ z : s.R, c p (q z.val) = Euc p (s.product.symm z).val.2) := by
  letI := nativeActionSliceProductCharts C H (actualSliceComplement (S p))
  let s := (AP p).val
  exact ⟨native_normalizedOrbit_source_preimage a s.B s.R s.product s.patch (Euc p) s.saturated,
    native_normalizedOrbit_coordinate a s.B s.R s.product s.patch (Euc p)⟩

theorem native_compactFreeOrbitChart_mem_maximalAtlas (p : X) :
    letI := AQ
    c p ∈ IsManifold.maximalAtlas IF ∞ Q := by
  letI := AQ
  letI : IsManifold IF ∞ Q := nativeCompactFreeOrbitIsManifold a hf
  exact IsManifold.subset_maximalAtlas (show c p ∈ range c from mem_range_self p)

/-- Smoothness is proved from the actual normalized product readout
inside the original saturated patch, not assumed from quotientness. -/
theorem native_compactFreeOrbitProjection_smooth :
    letI := AQ
    ContMDiff IK IF ∞ q := by
  letI := AQ
  intro p
  letI := nativeActionSliceProductCharts C H (actualSliceComplement (S p))
  let s := (AP p).val
  have he := native_compactFreeOrbitProjection_patch a hf p
  have hmem : p ∈ q ⁻¹' (c p).source := native_compactFreeOrbitChart_contains a hf p
  have hp : p ∈ (s.R : Set X) := he.1 ▸ hmem
  let f : X → F := (c p : Q → F) ∘ q
  have hEq : f ∘ (Subtype.val : s.R → X) = nativeNormalizedOrbitReadout s.B s.R s.product (Euc p) :=
    funext he.2
  have hR : ContMDiff IK IF ∞ (f ∘ (Subtype.val : s.R → X)) := by
    rw [hEq]
    exact native_normalizedOrbitReadout_smooth s.B s.R s.product (Euc p)
  have hcoord : ContMDiffAt IK IF ∞ f p :=
    contMDiffAt_subtype_iff.mp (hR (⟨p,hp⟩ : s.R))
  have hc := native_compactFreeOrbitChart_mem_maximalAtlas a hf p
  have hs : q p ∈ (c p).source := hmem
  have hh := (contMDiffAt_symm_of_mem_maximalAtlas hc ((c p).map_source hs)).comp p hcoord
  apply hh.congr_of_eventuallyEq
  have hcontinuous := (nativeActionOrbitProjection_openQuotient a).continuous
  filter_upwards [((c p).open_source.preimage hcontinuous).mem_nhds hs] with z hz
  exact ((c p).left_inv hz).symm

def nativeCompactFreeOrbitSectionDomain (p : X) : Opens Q :=
  ⟨(c p).source,(c p).open_source⟩

local notation "O" => nativeCompactFreeOrbitSectionDomain a hf

/-- Freeze the true group coordinate of the given original point
in its retained saturated product. This gives a section on the
whole original quotient chart source meeting that point exactly. -/
theorem native_compactFreeOrbitProjection_sectionThrough (p : X) :
    letI := AQ
    ∃ (y : O p) (f : O p → X), y.val = q p ∧ f y = p ∧
      (∀ z : O p, q (f z) = z.val) ∧ ContMDiff IF IK ∞ f := by
  letI := AQ
  let V := actualSliceComplement (S p)
  letI := nativeActionSliceProductCharts C H V
  let s := (AP p).val
  let e := Euc p
  have he := native_compactFreeOrbitProjection_patch a hf p
  have hy : q p ∈ (c p).source := native_compactFreeOrbitChart_contains a hf p
  have hp : p ∈ (s.R : Set X) := he.1 ▸ (show p ∈ q ⁻¹' (c p).source from hy)
  let x : s.R := ⟨p,hp⟩
  let y : O p := ⟨q p,hy⟩
  let z₀ := s.product.symm x
  let b : O p → s.B := fun u ↦ ⟨e.symm (c p u.val),by
    have ht : e.symm (c p u.val) ∈ s.patch.chart.target := (c p).map_source u.property
    rwa [s.patch.target_eq] at ht⟩
  let lift : O p → s.R := fun u ↦ s.product (nativeOrbitFixedFactor s.B z₀.val.1 (b u))
  let j : s.R → X := Subtype.val
  let f : O p → X := j ∘ lift
  have hb : ContMDiff IF 𝓘(ℝ,V) ∞ b := by
    have hc := native_compactFreeOrbitChart_mem_maximalAtlas a hf p
    have hchart : ContMDiff IF IF ∞ ((c p : Q → F) ∘ (Subtype.val : O p → Q)) := by
      intro u
      exact contMDiffAt_subtype_iff.mpr (contMDiffAt_of_mem_maximalAtlas hc u.property)
    apply (ContMDiff.subtypeVal_comp_iff s.B b).mp
    exact e.symm.contDiff.contMDiff.comp hchart
  have hs : ContMDiff IF IK ∞ f := by
    have hj : ContMDiff IK IK ∞ j := contMDiff_subtype_val
    have hg : ContMDiff 𝓘(ℝ,V) 𝓘(ℝ,C × V) ∞ (nativeOrbitFixedFactor s.B z₀.val.1) :=
      native_orbitFixedFactor_smooth s.B z₀.val.1
    exact hj.comp (s.product.contMDiff.comp (hg.comp hb))
  have hyb : (b y).val = z₀.val.2 := by
    change e.symm (c p (q x.val)) = z₀.val.2
    rw [he.2 x]
    exact e.symm_apply_apply _
  have hZ : nativeOrbitFixedFactor s.B z₀.val.1 (b y) = z₀ :=
    Subtype.ext (Prod.ext rfl hyb)
  have hThrough : f y = p := by
    change (s.product (nativeOrbitFixedFactor s.B z₀.val.1 (b y))).val = p
    rw [hZ,s.product.apply_symm_apply]
  refine ⟨y,f,rfl,hThrough,?_ ,hs⟩
  intro u
  have hu : (lift u).val ∈ q ⁻¹' (c p).source := he.1.symm ▸ (lift u).property
  apply (c p).injOn hu u.property
  rw [he.2 (lift u)]
  change e (s.product.symm (s.product (nativeOrbitFixedFactor s.B z₀.val.1 (b u)))).val.2 = c p u.val
  rw [s.product.symm_apply_apply]
  exact e.apply_symm_apply _

/-- Differentiate the actual right-inverse identity at the genuine
point of the local section. The open inclusion has invertible
derivative, so the quotient differential is onto. -/
theorem native_compactFreeOrbitProjection_mfderiv_surjective (p : X) :
    letI := AQ
    Surjective (mfderiv IK IF q p) := by
  letI := AQ
  obtain ⟨y,f,_,hfy,he,hfSmooth⟩ := native_compactFreeOrbitProjection_sectionThrough a hf p
  let j : O p → Q := Subtype.val
  have hJ : q ∘ f = j := funext he
  have hq := native_compactFreeOrbitProjection_smooth a hf
  have hd : (mfderiv IF IF (q ∘ f) y : F →L[ℝ] F) =
      (mfderiv IK IF q (f y)).comp (mfderiv IF IK f y) :=
    mfderiv_comp y (hq.mdifferentiableAt (by simp)) (hfSmooth.mdifferentiableAt (by simp))
  have hSurj : Surjective (mfderiv IF IF j y : F →L[ℝ] F) :=
    (actual_openInclusion_derivative_bijective (E := NativeOrbitCommonCoordinates C K) (O p) y).2
  rw [hJ,hfy] at hd
  intro v
  obtain ⟨u,hu⟩ := hSurj v
  exact ⟨(mfderiv IF IK f y) u,(DFunLike.congr_fun hd u).symm.trans hu⟩

#print axioms native_compactFreeOrbitProjection_patch
#print axioms native_compactFreeOrbitChart_mem_maximalAtlas
#print axioms native_compactFreeOrbitProjection_smooth
#print axioms native_compactFreeOrbitProjection_sectionThrough
#print axioms native_compactFreeOrbitProjection_mfderiv_surjective
end CannasHarness.Smooth.Ch24NativeCompactFreeOrbitProjection

