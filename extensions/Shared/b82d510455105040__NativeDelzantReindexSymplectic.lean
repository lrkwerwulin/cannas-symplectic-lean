import CannasHarness.NativeDelzantReindexSmooth
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

set_option autoImplicit false
noncomputable section
open Set Topology
open scoped ContDiff Manifold
namespace CannasHarness.Delzant
open CannasHarness.Smooth

variable {n d d' : ℕ}
variable (v : Fin d → Fin n → ℤ) (c : Fin d → ℝ) (e : Fin d' ≃ Fin d)
variable (hD : IsDelzant (halfspacePolytope v c)) (hF : IsFacetPresentation v c)
variable (hD' : IsDelzant (halfspacePolytope (v ∘ e) (c ∘ e)))
variable (hF' : IsFacetPresentation (v ∘ e) (c ∘ e))

/-- The coordinate relabelling of the actual reductions is symplectic,
because it is the identity in matching vertex charts and the two reduced
forms have precisely the same standard coordinate tensor there. -/
theorem nativeReindex_quotient_isSymplectomorphism :
    letI := ch29VertexChartedSpace hD hF
    letI := ch29VertexChartedSpace hD' hF'
    letI := ch29VertexIsManifold hD hF
    letI := ch29VertexIsManifold hD' hF'
    IsSymplectomorphism (ch29VertexSymplecticForm hD hF) (ch29VertexSymplecticForm hD' hF')
      (nativeReindex_quotient_diffeomorph v c e hD hF hD' hF') := by
  letI := ch29VertexChartedSpace hD hF
  letI := ch29VertexChartedSpace hD' hF'
  letI := ch29VertexIsManifold hD hF
  letI := ch29VertexIsManifold hD' hF'
  let P := nativeReindex_quotient_diffeomorph v c e hD hF hD' hF'
  let S := ch29VertexGlobalForm hD hF
  let T := ch29VertexGlobalForm hD' hF'
  change Form.pullback P T = S
  funext x
  obtain ⟨C,hx⟩ := ch29VertexPartialHomeomorph_cover hD hF x
  let D := nativeReindex_vertexData v c e C
  let A := ch29VertexPartialHomeomorph C
  let B := ch29VertexPartialHomeomorph D
  let z := A x
  have ha : A ∈ IsManifold.maximalAtlas 𝓘(ℝ, Fin n → ℂ) ∞ (ch29KernelOrbitQuotient v c) :=
    IsManifold.subset_maximalAtlas ⟨C,rfl⟩
  have hb : B ∈ IsManifold.maximalAtlas 𝓘(ℝ, Fin n → ℂ) ∞ (ch29KernelOrbitQuotient (v ∘ e) (c ∘ e)) :=
    IsManifold.subset_maximalAtlas ⟨D,rfl⟩
  have hz : z ∈ A.target := A.map_source hx
  have hz' : z ∈ B.target := (nativeReindex_vertexChart_target v c e C).symm ▸ hz
  have hAx : A.symm z = x := A.left_inv hx
  have hmatch : (P ∘ A.symm) =ᶠ[𝓝 z] B.symm :=
    Filter.eventuallyEq_of_mem (A.open_target.mem_nhds hz) fun y hy ↦
      nativeReindex_vertexChart_inverse v c e C y hy
  have hBx : B.symm z = P x := by
    have h := hmatch.eq_of_nhds
    change P (A.symm z) = B.symm z at h
    rw [hAx] at h
    exact h.symm
  have hA := (contMDiffAt_of_mem_maximalAtlas ha hx).mdifferentiableAt (by simp)
  have hAi := (contMDiffAt_symm_of_mem_maximalAtlas ha hz).mdifferentiableAt (by simp)
  have hP := P.mdifferentiable (by simp) x
  let L : (Fin n → ℂ) →L[ℝ] (Fin n → ℂ) := mfderiv 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, Fin n → ℂ) A.symm z
  let J : (Fin n → ℂ) →L[ℝ] (Fin n → ℂ) := mfderiv 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, Fin n → ℂ) A x
  let M : (Fin n → ℂ) →L[ℝ] (Fin n → ℂ) := mfderiv 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, Fin n → ℂ) P x
  let N : (Fin n → ℂ) →L[ℝ] (Fin n → ℂ) := mfderiv 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, Fin n → ℂ) B.symm z
  have hN : N = M.comp L := by
    unfold N M L
    rw [← hmatch.mfderiv_eq]
    have hh := mfderiv_comp_of_eq hP hAi hAx
    rw [hAx] at hh
    exact hh
  have hLJ : L.comp J = ContinuousLinearMap.id ℝ (Fin n → ℂ) := by
    have hev : (A.symm ∘ A) =ᶠ[𝓝 x] id :=
      Filter.eventuallyEq_of_mem (A.open_source.mem_nhds hx) fun _ hy ↦ A.left_inv hy
    have hc := mfderiv_comp x hAi hA
    rw [hev.mfderiv_eq,mfderiv_id] at hc
    exact hc.symm
  have hs1 := ch29VertexGlobalForm_inAtlas hD hF C z hz
  have hs2 := ch29VertexGlobalForm_inAtlas hD' hF' D z hz'
  apply ContinuousAlternatingMap.ext
  intro w
  let u : Fin 2 → (Fin n → ℂ) := J ∘ w
  have hu : L ∘ u = w := funext fun i ↦ DFunLike.congr_fun hLJ (w i)
  have h1 := congrArg (fun η : (Fin n → ℂ) [⋀^Fin 2]→L[ℝ] ℝ ↦ η u) hs1
  have h2 := congrArg (fun η : (Fin n → ℂ) [⋀^Fin 2]→L[ℝ] ℝ ↦ η u) hs2
  change S (A.symm z) (L ∘ u) = _ at h1
  change T (B.symm z) (N ∘ u) = _ at h2
  rw [hAx] at h1
  rw [hBx] at h2
  have hr : (N : (Fin n → ℂ) → Fin n → ℂ) ∘ u = M ∘ w := by
    rw [hN]
    change M ∘ (L ∘ u) = M ∘ w
    rw [hu]
  have hleft : S x (L ∘ u) = S x w :=
    congrArg (fun r : Fin 2 → Fin n → ℂ ↦ S x r) hu
  have hright : T (P x) (N ∘ u) = T (P x) (M ∘ w) :=
    congrArg (fun r : Fin 2 → Fin n → ℂ ↦ T (P x) r) hr
  exact (hright.symm.trans h2).trans (hleft.symm.trans h1).symm

end CannasHarness.Delzant
