import CannasHarness.Chapter29NativeOpenInclusionDifferential
import CannasHarness.Chapter29ActualFacetVertexNativeVertical
import CannasHarness.Chapter29ActualFacetOriginalQuotientProjectionSplit

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
noncomputable section

open Set Function Topology TopologicalSpace
open scoped ContDiff Manifold
namespace CannasHarness.Chapter29ActualFacetOriginalQuotientVertical
open CannasHarness.Chapter29ActualPrimitiveFacetPresentation
open CannasHarness.Chapter29ActualFacetPhaseQuotientTransport
open CannasHarness.Chapter29ActualFacetActiveIntegerReadouts
open CannasHarness.Chapter29ActualFacetVertexIntegralBasis
open CannasHarness.Chapter29ActualFacetKernelInactiveTorus
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter29ActualFacetKernelOriginalLieAtlas
open CannasHarness.Chapter29ActualFacetLiveKernelJointAction
open CannasHarness.Chapter29ActualFacetZeroModelDimension
open CannasHarness.Chapter29ActualFacetZeroNativeAtlas
open CannasHarness.Chapter29ActualFacetVertexWindowPhaseGauge
open CannasHarness.Chapter29ActualFacetCompactOrbitQuotient
open CannasHarness.Chapter29ActualFacetQuotientFixedComplexCharts
open CannasHarness.Chapter29ActualFacetOriginalQuotientNativeAtlas
open CannasHarness.Chapter29ActualFacetOriginalQuotientProjectionSmooth
open CannasHarness.Chapter29ActualFacetOriginalQuotientPointedSections
open CannasHarness.Chapter29ActualFacetOriginalQuotientProjectionSplit
open CannasHarness.Chapter29ActualFacetVertexNativeOrbitProduct
open CannasHarness.Chapter29ActualFacetVertexNativeProductOverQuotient
open CannasHarness.Chapter29ActualFacetVertexNativeVertical
open CannasHarness.Chapter29NativeOpenInclusionDifferential

private theorem transport_kernel_range
    {E E' F F' G : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup F'] [NormedSpace ℝ F']
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (jE : E →L[ℝ] E') (jF : F →L[ℝ] F') (p : E →L[ℝ] F) (P : E' →L[ℝ] F')
    (o : G →L[ℝ] E) (O : G →L[ℝ] E') (hs : Surjective jE) (hi : Injective jF)
    (hp : P.comp jE = jF.comp p) (ho : O = jE.comp o) (hk : p.ker = o.range) :
    P.ker = O.range := by
  have hp' (u : E) : P (jE u) = jF (p u) := DFunLike.congr_fun hp u
  have ho' (a : G) : O a = jE (o a) := DFunLike.congr_fun ho a
  ext u
  constructor
  · intro hu
    obtain ⟨w,rfl⟩ := hs u
    have hu' : P (jE w) = 0 := hu
    have hw : p w = 0 := hi ((hp' w).symm.trans (hu'.trans (map_zero jF).symm))
    have hw' : w ∈ o.range := hk ▸ (show w ∈ p.ker from hw)
    obtain ⟨a,ha⟩ := hw'
    exact ⟨a,(ho' a).trans (congrArg jE ha)⟩
  · rintro ⟨a,rfl⟩
    have hm : o a ∈ o.range := ⟨a,rfl⟩
    have hm' : o a ∈ p.ker := hk.symm ▸ hm
    have hz : p (o a) = 0 := hm'
    change P (O a) = 0
    rw [ho' a,hp',hz,map_zero]

variable {K I : Type} [Fintype K] {P : Set ((K → ℝ) →L[ℝ] ℝ)}
  (A : ActualPrimitiveFacetPresentation K I P)

local notation "H" => (facetPhaseNormal A).ker
local notation "Z" => facetLevel A
local notation "Q" => facetQuotient A
local notation "π" => facetActualOrbitProject A
local notation "Ez" => facetZeroModel A
local notation "Iz" => 𝓘(ℝ,Ez)
local notation "Iq" => 𝓘(ℝ,K → ℂ)

/-- The ambient original orbit map, using the literal original monomial
kernel action on the original zero level; no new action is transported. -/
def facetOriginalNativeOrbitMap (z : Z) (g : H) : Z := facetLevelRotation A g.val z

local notation "Action" => facetOriginalNativeOrbitMap A

variable (hP : IsCompact P) (hInt : FacetVertexActiveIntegerReadouts A)
local notation "hV" => facetVertex_realIndependent_of_integerReadouts A hInt
local notation "ZA" => facetZeroNativeChartedSpace A hP hV
local notation "QA" => facetQuotientOriginalChartedSpace A hP hInt
local notation "Mark" => FacetQuotientVertexMark A
local notation "Lv(" m ")" => facetQuotientLevelOpens A m
local notation "Ov(" m ")" => facetQuotientChartOpens A m
local notation "Pr(" m ")" => facetQuotientProjectedLevelWindowPoint A m
local notation "LocalOrbit(" m ")" => facetVertexNativeOrbitMap A m
local notation "Ih(" m ")" => 𝓘(ℝ,CircleProductModel (facetPhysicalInactive A (m).vertex))
local notation "HA(" m ")" => facetKernelNativeChartedSpace A (m).vertex (m).dual

theorem facetOriginalNativeOrbitMap_contMDiff (m : Mark) (z : Z) :
    letI := ZA
    letI := HA(m)
    ContMDiff Ih(m) Iz ∞ (Action z) := by
  letI := ZA
  letI := HA(m)
  exact (facetKernelActualJointRotation_contMDiff A hP hV m.vertex m.dual).comp
    (contMDiff_id.prodMk contMDiff_const)

theorem facetActualOrbitProject_native_differential_window_square (m : Mark) (z : Lv(m)) :
    letI := ZA
    letI := QA
    (mfderiv Iz Iq π z.val).comp (mfderiv Iz Iz (Subtype.val : Lv(m) → Z) z) =
      (mfderiv Iq Iq (Subtype.val : Ov(m) → Q) (Pr(m) z)).comp
        (mfderiv Iz Iq (Pr(m) : Lv(m) → Ov(m)) z) := by
  letI := ZA
  letI := QA
  let jZ : Lv(m) → Z := Subtype.val
  let jQ : Ov(m) → Q := Subtype.val
  let pv : Lv(m) → Ov(m) := Pr(m)
  have hZ : MDifferentiableAt Iz Iz jZ z :=
    (contMDiff_subtype_val (I := Iz) (n := ∞) z).mdifferentiableAt (by simp)
  have hQ : MDifferentiableAt Iq Iq jQ (pv z) :=
    (contMDiff_subtype_val (I := Iq) (n := ∞) (pv z)).mdifferentiableAt (by simp)
  have hp : MDifferentiableAt Iz Iq pv z :=
    (facetVertexProjectedLevelWindowPoint_contMDiff A m hP hInt z).mdifferentiableAt (by simp)
  have hπ : MDifferentiableAt Iz Iq π z.val :=
    (facetActualOrbitProject_contMDiff A hP hInt z.val).mdifferentiableAt (by simp)
  apply ContinuousLinearMap.ext
  intro u
  exact (mfderiv_comp_apply z hπ hZ u).symm.trans (mfderiv_comp_apply z hQ hp u)

theorem facetOriginalNativeOrbitMap_derivative_window_square (m : Mark) (z : Lv(m)) :
    letI := ZA
    letI := HA(m)
    mfderiv Ih(m) Iz (Action z.val) (1 : H) =
      (mfderiv Iz Iz (Subtype.val : Lv(m) → Z) z).comp
        (mfderiv Ih(m) Iz (LocalOrbit(m) z) (1 : H)) := by
  letI := ZA
  letI := HA(m)
  let j : Lv(m) → Z := Subtype.val
  let o : H → Lv(m) := LocalOrbit(m) z
  have hZ : MDifferentiableAt Iz Iz j z :=
    (contMDiff_subtype_val (I := Iz) (n := ∞) z).mdifferentiableAt (by simp)
  have ho : MDifferentiableAt Ih(m) Iz o (1 : H) :=
    (facetVertexWindowOrbitMap_contMDiff A m hP hInt z (1 : H)).mdifferentiableAt (by simp)
  have hp : o 1 = z := facetVertexRotateWindow_one A m.vertex z
  apply ContinuousLinearMap.ext
  intro a
  exact mfderiv_comp_apply_of_eq (1 : H) hZ ho hp a

/-- At each point of any true vertex window, the kernel of the actual
ambient quotient differential is exactly the tangent image at identity
of its own original kernel orbit map. -/
theorem facetActualOrbitProject_mfderiv_ker_eq_originalOrbitTangent_onWindow
    (m : Mark) (z : Lv(m)) :
    letI := ZA
    letI := QA
    letI := HA(m)
    (mfderiv Iz Iq π z.val).ker =
      (mfderiv Ih(m) Iz (Action z.val) (1 : H)).range := by
  letI := ZA
  letI := QA
  letI := HA(m)
  let jZ : Ez →L[ℝ] Ez := mfderiv Iz Iz (Subtype.val : Lv(m) → Z) z
  let jQ : (K → ℂ) →L[ℝ] (K → ℂ) := mfderiv Iq Iq (Subtype.val : Ov(m) → Q) (Pr(m) z)
  let dLocal : Ez →L[ℝ] (K → ℂ) := mfderiv Iz Iq (Pr(m) : Lv(m) → Ov(m)) z
  let dProj : Ez →L[ℝ] (K → ℂ) := mfderiv Iz Iq π z.val
  let dOrbitLocal : CircleProductModel (facetPhysicalInactive A m.vertex) →L[ℝ] Ez :=
    mfderiv Ih(m) Iz (LocalOrbit(m) z) (1 : H)
  let dOrbit : CircleProductModel (facetPhysicalInactive A m.vertex) →L[ℝ] Ez :=
    mfderiv Ih(m) Iz (Action z.val) (1 : H)
  have hZ : Surjective jZ := nativeOpenInclusion_mfderiv_surjective Iz (Lv(m)) z
  have hQ : Injective jQ := nativeOpenInclusion_mfderiv_injective Iq (Ov(m)) (Pr(m) z)
  have hP' : dProj.comp jZ = jQ.comp dLocal :=
    facetActualOrbitProject_native_differential_window_square A hP hInt m z
  have hO : dOrbit = jZ.comp dOrbitLocal :=
    facetOriginalNativeOrbitMap_derivative_window_square A hP hInt m z
  have hK : dLocal.ker = dOrbitLocal.range :=
    facetVertexNativeProjection_ker_eq_localOrbitTangent A m hP hInt z
  exact transport_kernel_range jZ jQ dLocal dProj dOrbitLocal dOrbit hZ hQ hP' hO hK

/-- The original extreme-vertex cover provides the full pointwise statement
without any separately supplied window witness. -/
theorem facetActualOrbitProject_mfderiv_ker_eq_originalOrbitTangent (z : Z) :
    let m := facetQuotientActualMarkAt A hP hInt (π z)
    letI := ZA
    letI := QA
    letI := HA(m)
    (mfderiv Iz Iq π z).ker =
      (mfderiv Ih(m) Iz (Action z) (1 : H)).range :=
  facetActualOrbitProject_mfderiv_ker_eq_originalOrbitTangent_onWindow A hP hInt _
    (facetQuotientChosenLevelPoint A hP hInt z)

#print axioms facetOriginalNativeOrbitMap_contMDiff
#print axioms facetActualOrbitProject_native_differential_window_square
#print axioms facetOriginalNativeOrbitMap_derivative_window_square
#print axioms facetActualOrbitProject_mfderiv_ker_eq_originalOrbitTangent_onWindow
#print axioms facetActualOrbitProject_mfderiv_ker_eq_originalOrbitTangent
end CannasHarness.Chapter29ActualFacetOriginalQuotientVertical
