import CannasHarness.CodexAIGCChapter23NativeQuotientAtlas
import CannasHarness.CodexAIGCChapter23QuotientTangentBridge

/-! Cannas da Silva §23.2 PDF153:b001 and §23.3 PDF153:b004:
the actual native quotient differential is onto, with kernel exactly
the infinitesimal orbit submodule of the actual regular zero level. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000
noncomputable section
open Set Filter Topology ChartedSpace
open scoped Manifold ContDiff

namespace CannasHarness.Smooth.Ch23ProperSlice
open Ch23MomentImage

section Generic
variable {D G E X H : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [Group G] [TopologicalSpace G] [ChartedSpace D G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X] [ChartedSpace E X]
  [MulAction G X]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
local notation "B" => Quotient (MulAction.orbitRel G X)
local notation "π" => Quotient.mk (MulAction.orbitRel G X)

/-- The actual quotient differential becomes the second projection
after differentiating its installed chart and its saturated product inverse. -/
theorem nativeOrbitQuotientProjection_differential_product
    (s : ∀ b : B, NativeOrbitChartData D G E X H b) (x : X) :
    letI := nativeOrbitQuotientChartedSpace s
    let v := s (π x)
    ∃ (C : H ≃L[ℝ] H) (L : E ≃L[ℝ] D × v.K),
      C.toContinuousLinearMap = mfderiv 𝓘(ℝ,H) 𝓘(ℝ,H) (chartAt H (π x)) (π x) ∧
      L.toContinuousLinearMap = mfderiv 𝓘(ℝ,E) (𝓘(ℝ,D).prod 𝓘(ℝ,v.K)) v.product.symm x ∧
      (∀ u : E, C (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,H) π x u) = v.A.symm (L u).2) := by
  letI := nativeOrbitQuotientChartedSpace s
  letI := nativeOrbitQuotientIsManifold s
  let v := s (π x)
  let c := chartAt H (π x)
  have hc : π x ∈ c.source := mem_chart_source H (π x)
  have hx : x ∈ v.product.target := by
    rw [← v.preimageChart]
    exact v.center
  have hcd : c.MDifferentiable 𝓘(ℝ,H) 𝓘(ℝ,H) := mdifferentiable_chart (π x)
  have hvd : v.product.MDifferentiable (𝓘(ℝ,D).prod 𝓘(ℝ,v.K)) 𝓘(ℝ,E) :=
    ⟨v.smoothProduct.mdifferentiableOn (by simp),v.smoothProductInv.mdifferentiableOn (by simp)⟩
  let C : H ≃L[ℝ] H := hcd.mfderiv hc
  let L : E ≃L[ℝ] D × v.K := hvd.symm.mfderiv hx
  have hπ := (nativeOrbitQuotientProjection_contMDiff s).mdifferentiableAt (x := x) (by simp)
  have hchain := mfderiv_comp x (hcd.mdifferentiableAt hc) hπ
  have hf : (c ∘ π) =ᶠ[𝓝 x] (fun y ↦ v.A.symm (v.product.symm y).2) := by
    filter_upwards [v.product.open_target.mem_nhds hx] with y hy
    exact nativeOrbitQuotientChartAt_apply s (π x) y hy
  let P : G × v.K → v.K := Prod.snd
  have hS : MDifferentiableAt
      (𝓘(ℝ,D).prod 𝓘(ℝ,v.K)) 𝓘(ℝ,v.K) P (v.product.symm x) := mdifferentiableAt_snd
  have hV := hvd.mdifferentiableAt_symm hx
  have hA : MDifferentiableAt 𝓘(ℝ,v.K) 𝓘(ℝ,H) v.A.symm ((P ∘ v.product.symm) x) :=
    v.A.symm.differentiableAt.mdifferentiableAt
  have heq := mfderiv_comp x hA (hS.comp x hV)
  rw [mfderiv_comp x hS hV] at heq
  let Ader : v.K →L[ℝ] H := mfderiv 𝓘(ℝ,v.K) 𝓘(ℝ,H) v.A.symm ((P ∘ v.product.symm) x)
  let Sder : D × v.K →L[ℝ] v.K :=
    mfderiv (𝓘(ℝ,D).prod 𝓘(ℝ,v.K)) 𝓘(ℝ,v.K) P (v.product.symm x)
  have hA' : Ader = v.A.symm.toContinuousLinearMap := by
    change (show v.K →L[ℝ] H from mfderiv 𝓘(ℝ,v.K) 𝓘(ℝ,H) v.A.symm
      ((P ∘ v.product.symm) x)) = _
    rw [mfderiv_eq_fderiv]
    exact v.A.symm.toContinuousLinearMap.fderiv
  have hS' : Sder = ContinuousLinearMap.snd ℝ D v.K := mfderiv_snd
  change (show E →L[ℝ] H from mfderiv 𝓘(ℝ,E) 𝓘(ℝ,H)
    (fun y ↦ v.A.symm (v.product.symm y).2) x) =
    Ader.comp (Sder.comp L.toContinuousLinearMap) at heq
  rw [hA',hS'] at heq
  refine ⟨C,L,rfl,rfl,?_⟩
  intro u
  have h := (congrArg (fun T : E →L[ℝ] H ↦ T u) hchain).symm
  have h' := congrArg (fun T : E →L[ℝ] H ↦ T u) (hf.mfderiv_eq (I := 𝓘(ℝ,E)) (I' := 𝓘(ℝ,H)))
  have h'' := congrArg (fun T : E →L[ℝ] H ↦ T u) heq
  exact h.trans (h'.trans h'')

theorem nativeOrbitQuotientProjection_differential_surjective
    (s : ∀ b : B, NativeOrbitChartData D G E X H b) (x : X) :
    letI := nativeOrbitQuotientChartedSpace s
    Function.Surjective (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,H) π x) := by
  letI := nativeOrbitQuotientChartedSpace s
  obtain ⟨C,L,_,_,he⟩ := nativeOrbitQuotientProjection_differential_product s x
  intro y
  let a := (s (π x)).A (C y)
  refine ⟨L.symm (0,a), C.injective ?_⟩
  rw [he,L.apply_symm_apply]
  exact (s (π x)).A.symm_apply_apply (C y)

#print axioms nativeOrbitQuotientProjection_differential_product
#print axioms nativeOrbitQuotientProjection_differential_surjective
end Generic

section Level
variable {D G E M : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
variable (ψ : SmoothAction D G E M) (η : SymplecticForm E M)
variable (μ : M → D →L[ℝ] ℝ)
local notation "Z" => {x : M // μ x = 0}
local notation "Q" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E - Module.finrank ℝ (D →L[ℝ] ℝ)))
local notation "H" => EuclideanSpace ℝ (Fin (Module.finrank ℝ Q - Module.finrank ℝ D))

/-- The infinitesimal orbit submodule defined through the actual level
inclusion is literally the range of its own native orbit differential. -/
theorem regularZeroOrbitRange_eq_levelOrbitDirections
    (h : IsMomentMap ψ η μ)
    (hr : ∀ p : Z, Function.Surjective (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,D →L[ℝ] ℝ) μ p.val))
    (p : Z) :
    letI := regularFiberChartedSpace (E := E) μ 0 h.smooth hr
    letI := regularFiberIsManifold (E := E) μ 0 h.smooth hr
    (orbitLinear (regularZeroSmoothAction ψ η μ h hr) p).range =
      levelOrbitDirections ψ η μ h hr p := by
  letI := regularFiberChartedSpace (E := E) μ 0 h.smooth hr
  letI := regularFiberIsManifold (E := E) μ 0 h.smooth hr
  let a := regularZeroSmoothAction ψ η μ h hr
  let j : Q →L[ℝ] E := mfderiv 𝓘(ℝ,Q) 𝓘(ℝ,E) (Subtype.val : Z → M) p
  have hinj : Function.Injective j := regularFiberInclusion_mfderiv_injective μ 0 h.smooth hr p
  ext u
  change u ∈ (orbitLinear a p).range ↔ j u ∈ (orbitLinear ψ p.val).range
  constructor
  · rintro ⟨v,rfl⟩
    exact ⟨v,regularZeroSmoothAction_orbit_inclusion ψ η μ h hr p v⟩
  · rintro ⟨v,hv⟩
    exact ⟨v,hinj ((regularZeroSmoothAction_orbit_inclusion ψ η μ h hr p v).symm.trans hv)⟩

variable [CompactSpace G] [LieGroup 𝓘(ℝ,D) ∞ G] [T2Space M]

/-- The native quotient derivative in the V188 atlas is onto and has
exactly the V177 actual infinitesimal orbit submodule as kernel. -/
theorem regularZeroNativeQuotientDifferential_surjective_ker
    (h : IsMomentMap ψ η μ)
    (hr : ∀ p : Z, Function.Surjective (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,D →L[ℝ] ℝ) μ p.val))
    (hf : ∀ p : Z, ∀ g : G, ψ.action g p.val = p.val → g = 1)
    (p : Z) :
    letI : MulAction G Z := zeroLevelAction h
    letI := regularFiberChartedSpace (E := E) μ 0 h.smooth hr
    letI := regularZeroNativeQuotientChartedSpace ψ η μ h hr hf
    let π := Quotient.mk (MulAction.orbitRel G Z)
    let L := mfderiv 𝓘(ℝ,Q) 𝓘(ℝ,H) π p
    Function.Surjective L ∧ L.toLinearMap.ker = levelOrbitDirections ψ η μ h hr p := by
  letI : MulAction G Z := zeroLevelAction h
  letI := regularFiberChartedSpace (E := E) μ 0 h.smooth hr
  letI := regularFiberIsManifold (E := E) μ 0 h.smooth hr
  letI := regularZeroNativeQuotientChartedSpace ψ η μ h hr hf
  letI := regularZeroNativeQuotientIsManifold ψ η μ h hr hf
  let π := Quotient.mk (MulAction.orbitRel G Z)
  let L : Q →L[ℝ] H := mfderiv 𝓘(ℝ,Q) 𝓘(ℝ,H) π p
  let a := regularZeroSmoothAction ψ η μ h hr
  let O := orbitLinear a p
  have hsurj : Function.Surjective L :=
    nativeOrbitQuotientProjection_differential_surjective (regularZeroNativeOrbitData ψ η μ h hr hf) p
  refine ⟨hsurj,?_⟩
  rw [← regularZeroOrbitRange_eq_levelOrbitDirections ψ η μ h hr p]
  change L.toLinearMap.ker = O.range
  symm
  have hO : Function.Injective O := regularZeroSmoothAction_orbit_injective ψ η μ h hr p
  let o : G → Z := fun g ↦ a.action g p
  have ho : ContMDiff 𝓘(ℝ,D) 𝓘(ℝ,Q) ∞ o :=
    a.smooth.comp (contMDiff_id.prodMk contMDiff_const)
  have hπ := regularZeroNativeQuotientProjection_contMDiff ψ η μ h hr hf
  have hb : o (1 : G) = p := a.one p
  have heq : π ∘ o = fun _ : G ↦ π p := by
    funext g
    apply Quotient.sound
    exact MulAction.orbitRel_apply.mpr ⟨g,rfl⟩
  have hc := mfderiv_comp (1 : G) (hπ.mdifferentiableAt (x := o 1) (by simp))
    (ho.mdifferentiableAt (by simp))
  rw [heq,mfderiv_const,hb] at hc
  have hle : O.range ≤ L.toLinearMap.ker := by
    rintro _ ⟨v,rfl⟩
    exact (congrArg (fun T : D →L[ℝ] H ↦ T v) hc).symm
  apply Submodule.eq_of_le_of_finrank_eq hle
  have hOdim : Module.finrank ℝ O.range = Module.finrank ℝ D :=
    (LinearEquiv.ofInjective O hO).finrank_eq.symm
  have hdimD : Module.finrank ℝ D ≤ Module.finrank ℝ Q :=
    LinearMap.finrank_le_finrank_of_injective hO
  have hdim := LinearMap.finrank_range_add_finrank_ker L.toLinearMap
  rw [LinearMap.range_eq_top.mpr (show Function.Surjective L.toLinearMap from hsurj),
    finrank_top,finrank_euclideanSpace_fin] at hdim
  rw [hOdim]
  omega

#print axioms regularZeroOrbitRange_eq_levelOrbitDirections
#print axioms regularZeroNativeQuotientDifferential_surjective_ker
end Level

end CannasHarness.Smooth.Ch23ProperSlice
