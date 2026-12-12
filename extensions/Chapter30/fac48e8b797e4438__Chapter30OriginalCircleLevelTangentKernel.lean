import CannasHarness.Chapter30ActualImmersionLeftInverseGerm
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Identify the actual tangent of the original compact free scalar
level with the actual differentiated kernel. No tangent-atlas witness
or codimension is assumed. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 18000000

noncomputable section
open Set Function Filter Topology
open scoped Manifold ContDiff
namespace CannasHarness.Smooth.Ch30ActualCircleCoupling

variable {F E Z M : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E]
  [TopologicalSpace Z] [ChartedSpace F Z] [IsManifold 𝓘(ℝ,F) ∞ Z] [CompactSpace Z]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]

/-- The derivative of the actual compact regular level's given closed
embedded presentation has exactly the native moment scalar kernel
as its range. Use actual zero-level curves, construct a native left
inverse germ of the immersion, and prove their lifts remain in that
germ by compactness rather than assuming a smooth inverse. -/
theorem actual_closed_regular_level_tangent_eq_native_kernel
    (i : ClosedSubmanifold F Z E M) (μ : M → ℝ)
    (hμ : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ μ) (t : ℝ)
    (hLevel : range i.inclusion=μ ⁻¹' {t}) (z : Z)
    (hReg : Surjective (show E →L[ℝ] ℝ from mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) μ (i.inclusion z))) :
    let A : F →L[ℝ] E := mfderiv 𝓘(ℝ,F) 𝓘(ℝ,E) i.inclusion z
    let B : E →L[ℝ] ℝ := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) μ (i.inclusion z)
    LinearMap.range A.toLinearMap=LinearMap.ker B.toLinearMap := by
  dsimp only
  let p := i.inclusion z
  let A : F →L[ℝ] E := mfderiv 𝓘(ℝ,F) 𝓘(ℝ,E) i.inclusion z
  let B : E →L[ℝ] ℝ := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) μ p
  change LinearMap.range A.toLinearMap=LinearMap.ker B.toLinearMap
  have hI : ContMDiff 𝓘(ℝ,F) 𝓘(ℝ,E) ∞ i.inclusion := i.closedEmbedding.1.1
  have hInj : Injective A := i.closedEmbedding.1.2 z
  have hi (z' : Z) : μ (i.inclusion z')=t := by
    have hm : i.inclusion z'∈μ ⁻¹' {t} := by
      rw [← hLevel]
      exact mem_range_self z'
    exact Set.mem_singleton_iff.mp hm
  apply le_antisymm (actual_circle_level_tangent_le_native_kernel i μ hμ t hi z)
  intro v hv
  have hv0 : B v=0 := hv
  obtain ⟨c,hc0,hc,hcLevel⟩ := actual_native_regular_level_has_all_kernel_curves μ hμ p v hReg hv0
  obtain ⟨r,hr0,hrD,hrGerm⟩ := actual_native_immersion_has_left_inverse_germ i.inclusion hI z hInj
  obtain ⟨U,hU,hOpen,hzU⟩ := mem_nhds_iff.mp hrGerm
  have hBad : IsCompact (i.inclusion '' Uᶜ) := (hOpen.isClosed_compl.isCompact).image hI.continuous
  have hpGood : p∈(i.inclusion '' Uᶜ)ᶜ := by
    rintro ⟨x,hx,he⟩
    have he' : x=z := i.closedEmbedding.2.1 he
    rw [he'] at hx
    exact hx hzU
  have hcGood : ∀ᶠ s in 𝓝 (0:ℝ), c s∈(i.inclusion '' Uᶜ)ᶜ :=
    hc.mdifferentiableAt.continuousAt
      (hBad.isClosed.isOpen_compl.mem_nhds (hc0.symm ▸ hpGood))
  have hEq : i.inclusion ∘ r ∘ c =ᶠ[𝓝 (0:ℝ)] c := by
    filter_upwards [hcGood,hcLevel] with s hs hsLevel
    have hMem : c s∈range i.inclusion := by
      rw [hLevel]
      exact Set.mem_singleton_iff.mpr (hsLevel.trans (hi z))
    obtain ⟨x,hx⟩ := hMem
    have hxU : x∈U := by
      by_contra hn
      exact hs ⟨x,hn,hx⟩
    have hrx : r (i.inclusion x)=x := hU hxU
    change i.inclusion (r (c s))=c s
    rw [← hx,hrx]
  let Uv : ℝ →L[ℝ] E := (ContinuousLinearMap.id ℝ ℝ).smulRight v
  let rD : E →L[ℝ] F := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F) r p
  have hrC : r (c 0)=z := (congrArg r hc0).trans hr0
  have hrAt : HasMFDerivAt 𝓘(ℝ,E) 𝓘(ℝ,F) r (c 0) rD := by
    rw [hc0]
    exact hrD.hasMFDerivAt
  have hiAt : HasMFDerivAt 𝓘(ℝ,F) 𝓘(ℝ,E) i.inclusion ((r ∘ c) 0) A := by
    change HasMFDerivAt 𝓘(ℝ,F) 𝓘(ℝ,E) i.inclusion (r (c 0)) A
    rw [hrC]
    exact (hI.mdifferentiableAt (by simp)).hasMFDerivAt
  have hD1 : HasMFDerivAt 𝓘(ℝ,ℝ) 𝓘(ℝ,E) (i.inclusion ∘ r ∘ c) 0
      (A.comp (rD.comp Uv)) := hiAt.comp 0 (hrAt.comp 0 hc)
  have hD2 : HasMFDerivAt 𝓘(ℝ,ℝ) 𝓘(ℝ,E) (i.inclusion ∘ r ∘ c) 0 Uv :=
    hc.congr_of_eventuallyEq hEq
  have hD : A.comp (rD.comp Uv)=Uv := hD1.mfderiv.symm.trans hD2.mfderiv
  have h1 := congrArg (fun L : ℝ →L[ℝ] E => L 1) hD
  refine ⟨rD v,?_⟩
  change A (rD ((1:ℝ) • v))=(1:ℝ) • v at h1
  change A (rD v)=v
  simpa only [one_smul] using h1

section ActualCircle
variable {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace ℝ G]
  [LieGroup 𝓘(ℝ,ℝ) ∞ G] [PreconnectedSpace G]

/-- Native regularity, exact tangent identification and actual
codimension one from the original free Hamiltonian level data.
In particular these are not extra premises in a coupling model. -/
theorem actual_free_circle_level_native_tangent_geometry
    (ψ : SmoothAction ℝ G E M) (φ : SmoothAction ℝ G F Z)
    (w : SymplecticForm E M) (μ : M → ℝ)
    (hμ : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ μ)
    (i : ClosedSubmanifold F Z E M) (t : ℝ) (hLevel : range i.inclusion=μ ⁻¹' {t})
    (hI : ∀ (g : G) (z : Z), i.inclusion (φ.action g z)=ψ.action g (i.inclusion z))
    (hFree : φ.IsFree)
    (hHam : ∀ (p : M) (v : E), (show E →L[ℝ] ℝ from mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) μ p) v =
      Form.eval₂ w.form p (ψ.fundamental (1:ℝ) p) v)
    (z : Z) :
    let A : F →L[ℝ] E := mfderiv 𝓘(ℝ,F) 𝓘(ℝ,E) i.inclusion z
    let B : E →L[ℝ] ℝ := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) μ (i.inclusion z)
    Surjective B ∧ LinearMap.range A.toLinearMap=LinearMap.ker B.toLinearMap ∧
      Module.finrank ℝ F+1=Module.finrank ℝ E := by
  dsimp only
  let A : F →L[ℝ] E := mfderiv 𝓘(ℝ,F) 𝓘(ℝ,E) i.inclusion z
  let B : E →L[ℝ] ℝ := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) μ (i.inclusion z)
  have hR : Surjective B :=
    actual_circle_moment_derivative_surjective_of_free ψ w μ (i.inclusion z)
      (actual_circle_ambient_free_on_embedded_level ψ φ i hI hFree z) (hHam (i.inclusion z))
  have hK : LinearMap.range A.toLinearMap=LinearMap.ker B.toLinearMap :=
    actual_closed_regular_level_tangent_eq_native_kernel i μ hμ t hLevel z hR
  have hRank : Module.finrank ℝ (LinearMap.range B.toLinearMap)=1 := by
    rw [LinearMap.range_eq_top.mpr hR,finrank_top]
    exact Module.finrank_self ℝ
  have hKdim : Module.finrank ℝ (LinearMap.ker B.toLinearMap)=Module.finrank ℝ F := by
    rw [← hK]
    exact (LinearEquiv.ofInjective A.toLinearMap (i.closedEmbedding.1.2 z)).finrank_eq.symm
  have hs := B.toLinearMap.finrank_range_add_finrank_ker
  rw [hRank,hKdim,add_comm] at hs
  exact ⟨hR,hK,hs⟩
end ActualCircle

#print axioms actual_closed_regular_level_tangent_eq_native_kernel
#print axioms actual_free_circle_level_native_tangent_geometry
end CannasHarness.Smooth.Ch30ActualCircleCoupling
