import CannasHarness.Chapter28ActualMarkedNativeCutoff
import CannasHarness.Chapter28ActualMarkedWholeGroupMoserSeed
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 9000000
noncomputable section
open Set Filter Function Bundle
open scoped Manifold ContDiff Topology
namespace CannasHarness.Chapter28ActualMarkedCompactMoserExtension
open CannasHarness.Smooth
open CannasHarness.Chapter28ActualMarkedQuadraticCutoff
open CannasHarness.Chapter28ActualMarkedNativeCutoff

variable {E M:Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "I₀" => 𝓘(ℝ,E)
local notation "I𝓡" => 𝓘(ℝ,ℝ)
local notation "I𝕥" => (ModelWithCorners.prod I𝓡 I₀)
local notation "I_unit" => (Icc (0:ℝ) 1)

/-- The actual zero-clock suspension of a true smooth native
spatial section is smooth on its actual open spacetime carrier. -/
theorem actualZeroClockSuspension_smoothOn
    (X:ℝ→M→E) (Ω:Set (ℝ×M))
    (hX:ContMDiffOn I𝕥 (I₀).tangent ∞ (fun z:ℝ×M↦(⟨z.2,X z.1 z.2⟩:TangentBundle I₀ M)) Ω) :
    ContMDiffOn I𝕥 (I𝕥).tangent ∞
      (fun z:ℝ×M↦(⟨z,((0:ℝ),X z.1 z.2)⟩:TangentBundle I𝕥 (ℝ×M))) Ω := by
  have hZ : ContMDiff I𝕥 (I𝓡).tangent ∞ (fun z:ℝ×M↦(⟨z.1,0⟩:TangentBundle I𝓡 ℝ)) :=
    (contMDiff_zeroSection ℝ (TangentSpace I𝓡)).comp contMDiff_fst
  have h := (contMDiff_equivTangentBundleProd_symm (I:=I𝓡) (I':=I₀) (n:=∞)).comp_contMDiffOn
    (hZ.contMDiffOn.prodMk hX)
  exact h

variable {G D:Type} [Group G] [TopologicalSpace G] [NormedAddCommGroup D] [NormedSpace ℝ D] [ChartedSpace D G]

/-- Actual compactly supported global extension of the original
Moser field, using the true scalar cutoff. The resulting true
zero-clock section is globally smooth, equivariant, and equal
to the original field on the whole unit strip near the center. -/
theorem actualMarkedCutoffMoserExtension
    (ψ:SmoothAction D G E M) (X:ℝ→M→E) (Ω:Set (ℝ×M)) (hΩ:IsOpen Ω)
    (hX:ContMDiffOn I𝕥 (I₀).tangent ∞ (fun z:ℝ×M↦(⟨z.2,X z.1 z.2⟩:TangentBundle I₀ M)) Ω)
    (hXi:∀z∈Ω,∀g:G,X z.1 (ψ.action g z.2)=
      (mfderiv I₀ I₀ (ψ.action g) z.2:E→L[ℝ]E) (X z.1 z.2))
    (Z:Set M) (hZ:∀p∈Z,∀t:ℝ,X t p=0)
    (a:ℝ→ℝ) (b:M→ℝ)
    (ha:ContDiff ℝ ∞ a) (hb:ContMDiff I₀ I𝓡 ∞ b)
    (Kt:Set ℝ) (Kx V:Set M) (ht:IsClosed Kt) (hx:IsClosed Kx) (hc:IsCompact Kx)
    (hKt:Kt⊆Icc (-2:ℝ) 3) (hFit:Kt×ˢKx⊆Ω)
    (ha0:∀t∉Kt,a t=0) (ha1:∀t∈I_unit,a t=1)
    (hb0:∀p∉Kx,b p=0) (hb1:∀p∈V,b p=1)
    (hbi:∀g:G,∀p:M,b (ψ.action g p)=b p) :
    let W : ℝ→M→E := fun t p↦(a t*b p) • X t p
    ContMDiff I𝕥 (I𝕥).tangent ∞
      (fun z:ℝ×M↦(⟨z,((0:ℝ),W z.1 z.2)⟩:TangentBundle I𝕥 (ℝ×M))) ∧
    IsCompact Kx ∧ (∀p∉Kx,∀t:ℝ,W t p=0) ∧ (∀t∉Icc (-2:ℝ) 3,∀p:M,W t p=0) ∧
    (∀p∈Z,∀t:ℝ,W t p=0) ∧ (∀t∈I_unit,∀p∈V,W t p=X t p) ∧
    ∀g:G,∀t:ℝ,∀p:M,W t (ψ.action g p)=(mfderiv I₀ I₀ (ψ.action g) p:E→L[ℝ]E) (W t p) := by
  let c : ℝ×M→ℝ := fun z↦a z.1*b z.2
  let S : (z:ℝ×M)→TangentSpace I𝕥 z := fun z↦((0:ℝ),X z.1 z.2)
  let W : ℝ→M→E := fun t p↦(a t*b p) • X t p
  have hC : ContMDiff I𝕥 I𝓡 ∞ c :=
    (ha.contMDiff.comp contMDiff_fst).smul (hb.comp contMDiff_snd)
  have hSupport : tsupport c⊆Ω := by
    apply (closure_minimal ?_ (ht.prod hx)).trans hFit
    intro z hz
    refine ⟨?_,?_⟩
    · by_contra hn
      exact hz (by change a z.1*b z.2=0; rw [ha0 _ hn,zero_mul])
    · by_contra hn
      exact hz (by change a z.1*b z.2=0; rw [hb0 _ hn,mul_zero])
  have hS : ContMDiffOn I𝕥 (I𝕥).tangent ∞ (fun z:ℝ×M↦(⟨z,S z⟩:TangentBundle I𝕥 (ℝ×M))) Ω :=
    actualZeroClockSuspension_smoothOn X Ω hX
  have hGlobal : ContMDiff I𝕥 (I𝕥).tangent ∞
      (fun z:ℝ×M↦(⟨z,(c • S) z⟩:TangentBundle I𝕥 (ℝ×M))) :=
    ContMDiffOn.smul_section_of_tsupport hC.contMDiffOn hΩ hSupport hS
  have hEq : (fun z:ℝ×M↦(⟨z,(c • S) z⟩:TangentBundle I𝕥 (ℝ×M)))=
      (fun z:ℝ×M↦(⟨z,((0:ℝ),W z.1 z.2)⟩:TangentBundle I𝕥 (ℝ×M))) := by
    funext z
    apply congrArg (fun v:ℝ×E↦(⟨z,v⟩:TangentBundle I𝕥 (ℝ×M)))
    exact Prod.ext (smul_zero _) rfl
  rw [hEq] at hGlobal
  refine ⟨hGlobal,hc,?_,?_,?_,?_,?_⟩
  · intro p hp t
    change (a t*b p) • X t p=0
    rw [hb0 p hp,mul_zero,zero_smul]
  · intro t ht p
    change (a t*b p) • X t p=0
    rw [ha0 t (fun hh↦ht (hKt hh)),zero_mul,zero_smul]
  · intro p hp t
    change (a t*b p) • X t p=0
    rw [hZ p hp t,smul_zero]
  · intro t ht p hp
    change (a t*b p) • X t p=_
    rw [ha1 t ht,hb1 p hp,one_mul,one_smul]
  · intro g t p
    let D₀ : E→L[ℝ]E := mfderiv I₀ I₀ (ψ.action g) p
    change (a t*b (ψ.action g p)) • X t (ψ.action g p)=D₀ ((a t*b p) • X t p)
    rw [hbi g p]
    by_cases h:(t,p)∈Ω
    · have he : X t (ψ.action g p)=D₀ (X t p) := hXi (t,p) h g
      rw [he,map_smul]
    · have hγ : a t*b p=0 := by
        by_contra hn
        apply h
        exact hSupport (subset_closure (show (t,p)∈Function.support c from hn))
      rw [hγ,zero_smul,zero_smul,map_zero]

end CannasHarness.Chapter28ActualMarkedCompactMoserExtension
