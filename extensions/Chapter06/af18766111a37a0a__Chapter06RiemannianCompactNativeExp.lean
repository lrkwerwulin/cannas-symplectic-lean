import CannasHarness.Chapter06RiemannianNativeExpOverlap
import CannasHarness.Chapter06RiemannianFiniteZeroSectionGlue

/-! The actual smooth shooting map on a single neighborhood of the
whole compact zero section; glued from the original local sprays,
not supplied as a global exponential. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1250000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Filter Topology Bundle
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch06RiemannianCoordinates

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
local notation "IE" => 𝓘(ℝ,E)
local notation "IT" => (ModelWithCorners.prod (𝓘(ℝ,E)) (𝓘(ℝ,E)))
local notation "TM" => TangentBundle IE M

structure CompactNativeExponential (G : SmoothRiemannianMetric E M) (K : Set M) where
  domain : Set TM
  domain_open : IsOpen domain
  includes_zero : MapsTo tangentZero K domain
  toFun : TM → M
  smooth : ContMDiffOn IT IE ∞ toFun domain
  zero_identity : ∀ x ∈ K, toFun (tangentZero x) = x
  agrees_with_actual_local_branch : ∀ z ∈ domain,
    ∃ (p : M) (A : ActualChartSprayGerm G p), z ∈ nativeExpPatchDomain A ∧
      toFun =ᶠ[𝓝 z] nativeExpPatch A

/-- The actual geodesic exponential exists as a single smooth map in
an open neighborhood of the whole zero section over a compact set.
Its local branches are identified using geometric ODE uniqueness on
the true tangent bundle. -/
theorem exists_compact_native_exponential (G : SmoothRiemannianMetric E M)
    (K : Set M) (hK : IsCompact K) : Nonempty (CompactNativeExponential G K) := by
  classical
  letI : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace E M
  let A : ∀ p : M, ActualChartSprayGerm G p := fun p => Classical.choice (exists_actualChartSprayGerm G p)
  let V : M → Set TM := fun p => nativeExpPatchDomain (A p)
  let U₀ : M → Set M := fun p => tangentZero ⁻¹' V p
  have hz : Continuous (tangentZero : M → TM) := Bundle.Trivialization.continuous_zeroSection ℝ
  have hV (p : M) : IsOpen (V p) := nativeExpPatchDomain_open (A p)
  have hU₀ (p : M) : IsOpen (U₀ p) := (hV p).preimage hz
  have hp (p : M) : p ∈ U₀ p := nativeExpPatchDomain_zero_center (A p)
  have hC0 (p : M) : ∃ C : Set M, IsCompact C ∧ p ∈ interior C ∧ C ⊆ U₀ p :=
    exists_compact_subset (hU₀ p) (hp p)
  choose C hCc hCi hCsub using hC0
  let U : M → Set M := fun p => interior (C p)
  have hUo (p : M) : IsOpen (U p) := isOpen_interior
  have hUcover : K ⊆ ⋃ p : M, U p := fun x _ => mem_iUnion.2 ⟨x,hCi x⟩
  obtain ⟨J,hJ⟩ := hK.elim_finite_subcover U hUo hUcover
  let ι := {p : M // p ∈ J}
  haveI : Finite ι := by dsimp [ι]; infer_instance
  let U' : ι → Set M := fun p => U p.val
  let C' : ι → Set M := fun p => C p.val
  let V' : ι → Set TM := fun p => V p.val
  let f : ι → TM → M := fun p => nativeExpPatch (A p.val)
  have hU'cover : K ⊆ ⋃ p, U' p := by
    intro x hx
    obtain ⟨p,hp⟩ := mem_iUnion.mp (hJ hx)
    obtain ⟨hpJ,hpx⟩ := mem_iUnion.mp hp
    exact mem_iUnion.2 ⟨⟨p,hpJ⟩,hpx⟩
  have hC' (j : ι) : IsClosed (C' j) := (hCc j.val).isClosed
  have hU' (j : ι) : IsOpen (U' j) := hUo j.val
  have hUV : ∀ j, MapsTo tangentZero (U' j) (V' j) :=
    fun j _ hx => hCsub j.val (interior_subset hx)
  have hMeet (j k : ι) : ∃ W : Set TM, IsOpen W ∧ MapsTo tangentZero (C' j ∩ C' k) W ∧ EqOn (f j) (f k) W := by
    have hW0 (x : {x : M // x ∈ C' j ∩ C' k}) : ∃ W : Set TM, IsOpen W ∧ tangentZero x.val ∈ W ∧
        W ⊆ V' j ∩ V' k ∧ EqOn (f j) (f k) W :=
      nativeExpPatch_agreement_near_zero G j.val k.val x.val (A j.val) (A k.val)
        (hCsub j.val x.prop.1) (hCsub k.val x.prop.2)
    choose W hWo hWx hWSub hWE using hW0
    refine ⟨⋃ x, W x,isOpen_iUnion hWo,?_,?_⟩
    · intro x hx
      exact mem_iUnion.2 ⟨⟨x,hx⟩,hWx ⟨x,hx⟩⟩
    · intro z hzW
      obtain ⟨x,hx⟩ := mem_iUnion.mp hzW
      exact hWE x hx
  let pr : TM → M := Bundle.TotalSpace.proj
  have hpr : Continuous pr := FiberBundle.continuous_proj E (TangentSpace IE)
  obtain ⟨D,F,hDo,hDz,hDcover,hEq⟩ :=
    finite_glue_near_section hpr (show LeftInverse pr tangentZero from fun _ => rfl) K U' C' V' f pr
      hU' hC' (fun _ => interior_subset) (fun j => hV j.val) hU'cover hUV hMeet
  have hLocal (z : TM) (hzD : z ∈ D) :
      ∃ (p : M) (B : ActualChartSprayGerm G p), z ∈ nativeExpPatchDomain B ∧
        F =ᶠ[𝓝 z] nativeExpPatch B := by
    obtain ⟨j,hj⟩ := mem_iUnion.mp (hDcover hzD)
    have hVo : IsOpen (pr ⁻¹' U' j ∩ V' j) := ((hU' j).preimage hpr).inter (hV j.val)
    have hn : D ∩ (pr ⁻¹' U' j ∩ V' j) ∈ 𝓝 z := (hDo.inter hVo).mem_nhds ⟨hzD,hj⟩
    exact ⟨j.val,A j.val,hj.2,Filter.mem_of_superset hn (hEq j)⟩
  refine ⟨⟨D,hDo,hDz,F,?_,?_,hLocal⟩⟩
  · intro z hzD
    obtain ⟨p,B,hzB,hEqual⟩ := hLocal z hzD
    have hB := (nativeExpPatch_smooth B).contMDiffAt ((nativeExpPatchDomain_open B).mem_nhds hzB)
    exact (hB.congr_of_eventuallyEq hEqual).contMDiffWithinAt
  · intro x hx
    obtain ⟨p,B,hB,hEqual⟩ := hLocal (tangentZero x) (hDz hx)
    exact hEqual.eq_of_nhds.trans (nativeExpPatch_zero B hB)

#print axioms exists_compact_native_exponential
end CannasHarness.Smooth.Ch06RiemannianCoordinates
