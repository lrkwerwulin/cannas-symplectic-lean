import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-! Local native helper for the converse check in original §4.1. A true finite dimensional
immersion reflects smoothness of a continuous lift, using a genuine
left inverse of the chart derivative, then the real local inverse
function theorem. It uses only resident stock analysis. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Filter
open scoped ContDiff Manifold Topology

namespace CannasHarness.Smooth.Ch04NativeEmbeddedCorestriction
universe u

variable {U G D P N Q V H : Type u}
  [NormedAddCommGroup U] [NormedSpace ℝ U] [TopologicalSpace G]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [CompleteSpace D]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [TopologicalSpace H]
  [TopologicalSpace Q] [ChartedSpace G Q]
  [TopologicalSpace N] [ChartedSpace D N] [IsManifold 𝓘(ℝ,D) ∞ N]
  [TopologicalSpace P] [ChartedSpace H P]
  {I : ModelWithCorners ℝ V H} {IQ : ModelWithCorners ℝ U G}
local notation "ID" => 𝓘(ℝ,D)
local notation "IV" => 𝓘(ℝ,V)

theorem native_continuous_lift_contMDiff_of_injective_ambient_jet
    {f : N → P} (hf : ContMDiff ID I ∞ f)
    (hInj : ∀ x, Injective (mfderiv ID I f x))
    {g : Q → N} (hg : Continuous g) (hComp : ContMDiff IQ I ∞ (f ∘ g)) :
    ContMDiff IQ ID ∞ g := by
  intro p
  let x := g p
  let C := extChartAt ID x
  let B := extChartAt I (f x)
  let J : D →L[ℝ] V := mfderiv ID I f x
  let w : D → V := writtenInExtChartAt ID I x f
  have hJ : HasFDerivAt w J (C x) := by
    have h := ((hf x).mdifferentiableAt (by simp)).hasMFDerivAt.2
    simpa only [modelWithCornersSelf_coe,Set.range_id,hasFDerivWithinAt_univ] using h
  have hw : ContDiffAt ℝ ∞ w (C x) := by
    have h := (contMDiffAt_iff.mp (hf x)).2
    simpa only [w,C,writtenInExtChartAt,modelWithCornersSelf_coe,Set.range_id,contDiffWithinAt_univ] using h
  obtain ⟨L₀,hL₀⟩ := J.toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (hInj x))
  let L : V →L[ℝ] D := L₀.toContinuousLinearMap
  have hLJ : L.comp J = ContinuousLinearMap.id ℝ D := by
    ext u
    exact congrArg (fun A : D →ₗ[ℝ] D => A u) hL₀
  let a : D → D := L ∘ w
  have ha : ContDiffAt ℝ ∞ a (C x) := L.contDiff.contDiffAt.comp (C x) hw
  have ha' : HasFDerivAt a (ContinuousLinearEquiv.refl ℝ D : D →L[ℝ] D) (C x) := by
    have h := L.hasFDerivAt.comp (C x) hJ
    change HasFDerivAt a (L.comp J) (C x) at h
    rw [hLJ] at h
    exact h
  have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
  let A := ha.toOpenPartialHomeomorph a ha' hn
  let invLocal := ha.localInverse ha' hn
  have hInv : ContDiffAt ℝ ∞ invLocal (a (C x)) := ha.to_localInverse ha' hn
  have hxC : x ∈ C.source := mem_extChartAt_source x
  have hCC : ContMDiffAt ID ID ∞ C x := contMDiffAt_extChartAt (I := ID) (x := x)
  have hBC : ContMDiffAt I IV ∞ B (f x) := contMDiffAt_extChartAt (I := I) (x := f x)
  let β : Q → D := L ∘ B ∘ (f ∘ g)
  have hβ : ContMDiffAt IQ ID ∞ β p := (L.contDiff.contDiffAt.contMDiffAt).comp p
    (hBC.comp p (hComp p))
  have hRel (y : N) (hy : y ∈ C.source) : a (C y) = L (B (f y)) := by
    change L (B (f (C.symm (C y)))) = _
    rw [C.left_inv hy]
  have hβ₀ : β p = a (C x) := (hRel x hxC).symm
  have hInvBeta : ContMDiffAt IQ ID ∞ (invLocal ∘ β) p := by
    have hInv' : ContMDiffAt ID ID ∞ invLocal (β p) := by rw [hβ₀]; exact hInv.contMDiffAt
    exact hInv'.comp p hβ
  have hInvBeta₀ : (invLocal ∘ β) p = C x := by
    change invLocal (β p) = C x
    rw [hβ₀]
    exact ha.localInverse_apply_image ha' hn
  have hBack : ContMDiffAt ID ID ∞ C.symm ((invLocal ∘ β) p) := by
    rw [hInvBeta₀]
    exact ((contMDiffOn_extChartAt_symm (I := ID) (n := ∞) x) _ (C.map_source hxC)).contMDiffAt
      ((isOpen_extChartAt_target _).mem_nhds (C.map_source hxC))
  have hv : ContMDiffAt IQ ID ∞ (C.symm ∘ invLocal ∘ β) p := hBack.comp p hInvBeta
  have hN₀ : ∀ᶠ q in 𝓝 p, g q ∈ C.source := hg.continuousAt.preimage_mem_nhds
    ((isOpen_extChartAt_source _).mem_nhds hxC)
  have hNa : ∀ᶠ q in 𝓝 p, C (g q) ∈ A.source :=
    (hCC.continuousAt.comp hg.continuousAt).preimage_mem_nhds
      (A.open_source.mem_nhds (ha.mem_toOpenPartialHomeomorph_source ha' hn))
  have hEq : g =ᶠ[𝓝 p] C.symm ∘ invLocal ∘ β := by
    filter_upwards [hN₀,hNa] with q hq hqA
    have he : invLocal (a (C (g q))) = C (g q) := A.left_inv hqA
    change g q = C.symm (invLocal (L (B (f (g q)))))
    rw [← hRel (g q) hq, he, C.left_inv hq]
  exact hv.congr_of_eventuallyEq hEq

#print axioms native_continuous_lift_contMDiff_of_injective_ambient_jet
end CannasHarness.Smooth.Ch04NativeEmbeddedCorestriction
