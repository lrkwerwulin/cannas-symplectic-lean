import CannasHarness.CodexAIGCChapter24NativeSliceGaugeTangent

/-! On the entire actual regular disk, the genuine slice derivative
complements the true orbit tangent inside the actual level tangent. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open scoped Manifold ContDiff Topology
open Set Module
open CannasHarness.Smooth.Ch23MomentImage

namespace CannasHarness.Smooth.Ch24FiniteSlice

variable {D G E M : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CommGroup G] [TopologicalSpace G] [ChartedSpace D G]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  {ψ : SmoothAction D G E M} {η : SymplecticForm E M} {μ : M → D →L[ℝ] ℝ} {p : M}
  {P : E →L[ℝ] (orbitLinear ψ p).range}
  {K : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K]

local notation "F" => (D →L[ℝ] ℝ)

omit [FiniteDimensional ℝ D] [FiniteDimensional ℝ K] in
/-- The actual slice derivative, codomain-restricted to the proved
literal moment kernel. -/
def NativeSmoothOverlapDisk.tangentInMomentKernel
    (S : NativeSmoothOverlapDisk ψ μ p P K) (hμ : IsMomentMap ψ η μ)
    (u : K) (hu : u ∈ S.disk) : K →L[ℝ] momentKernel (E := E) μ (S.param u) :=
  (S.sliceTangent u).codRestrict _ (fun v ↦
    momentLinear_mfderiv_eq_zero_of_level hμ S.param S.disk S.disk_open
      S.smooth_param (μ p) (fun a ha ↦ (S.level_and_zero a ha).1) u hu v)

omit [FiniteDimensional ℝ D] [FiniteDimensional ℝ K] in
theorem NativeSmoothOverlapDisk.tangentInMomentKernel_injective
    (S : NativeSmoothOverlapDisk ψ μ p P K) (hμ : IsMomentMap ψ η μ) (u : K) (hu : u ∈ S.disk) :
    Function.Injective (S.tangentInMomentKernel hμ u hu) :=
  fun _ _ h ↦ S.sliceTangent_injective u hu (congrArg Subtype.val h)

variable [LieGroup 𝓘(ℝ,D) ∞ G]

/-- At an actual disk point the orbit plus actual slice derivatives
give an isomorphism onto the true moment kernel: disjointness follows
from the actual gauge differential, and regularity gives the exact
necessary dimensions. -/
theorem NativeSmoothOverlapDisk.actual_tangent_splitting
    (S : NativeSmoothOverlapDisk ψ μ p P K) (hμ : IsMomentMap ψ η μ)
    (hreg₀ : Function.Surjective (momentLinear (E := E) μ p))
    (u : K) (hu : u ∈ S.disk)
    (hreg : Function.Surjective (momentLinear (E := E) μ (S.param u))) :
    let x := S.param u
    let Q := momentKernel (E := E) μ x
    let R := (S.tangentInMomentKernel hμ u hu).range
    IsCompl (orbitInMomentKernel ψ μ x) R ∧
      ∃ A : (D × K) ≃L[ℝ] Q, ∀ (d : D) (v : K),
        (A (d,v)).val = orbitLinear ψ x d + S.sliceTangent u v := by
  dsimp only
  let x := S.param u
  let Q := momentKernel (E := E) μ x
  let O := orbitInMomentKernel ψ μ x
  let L := S.tangentInMomentKernel hμ u hu
  let R := L.range
  have hi := (moment_surjective_iff_orbit_injective ψ η μ hμ x).mp hreg
  have hO := orbitRange_le_momentKernel ψ η μ hμ x
  let lo : D ≃ₗ[ℝ] O := (LinearEquiv.ofInjective (orbitLinear ψ x) hi).trans
    (Submodule.comapSubtypeEquivOfLe hO).symm
  let lr : K ≃ₗ[ℝ] R := LinearEquiv.ofInjective L.toLinearMap
    (S.tangentInMomentKernel_injective hμ u hu)
  have hDis : Disjoint O R := by
    apply Submodule.disjoint_def.mpr
    intro w hwO hwR
    obtain ⟨d,hd⟩ : ∃ d : D, orbitLinear ψ x d = w.val := hwO
    obtain ⟨v,hv⟩ : ∃ v : K, L v = w := hwR
    have h := S.sliceTangent_eq_orbit_only_zero u hu v d
      ((congrArg (fun a : Q ↦ a.val) hv).trans hd.symm)
    rw [← hv,h.1,map_zero]
  have hFinO : finrank ℝ O = finrank ℝ D := lo.symm.finrank_eq
  have hFinR : finrank ℝ R = finrank ℝ K := lr.symm.finrank_eq
  have hF : finrank ℝ F = finrank ℝ D :=
    ((LinearMap.toContinuousLinearMap : (D →ₗ[ℝ] ℝ) ≃ₗ[ℝ] F).symm.finrank_eq).trans
      (Module.finrank_linearMap_self ℝ ℝ D)
  have hQ := (momentLinear (E := E) μ x).toLinearMap.finrank_range_add_finrank_ker
  have hTop : (momentLinear (E := E) μ x).toLinearMap.range = ⊤ :=
    LinearMap.range_eq_top.mpr hreg
  rw [hTop,finrank_top,hF] at hQ
  change finrank ℝ D + finrank ℝ Q = finrank ℝ E at hQ
  have hK := (S.dimension hμ hreg₀).1
  have hDim : finrank ℝ Q ≤ finrank ℝ O + finrank ℝ R := by
    rw [hFinO,hFinR]
    omega
  have hC : IsCompl O R := (Submodule.isCompl_iff_disjoint O R hDim).mpr hDis
  let A := ((lo.prodCongr lr).trans (Submodule.prodEquivOfIsCompl O R hC)).toContinuousLinearEquiv
  exact ⟨hC,A,fun _ _ ↦ rfl⟩

end CannasHarness.Smooth.Ch24FiniteSlice
