import CannasHarness.Chapter28ActualEquivariantTimeStripStay
import CannasHarness.Chapter28ActualNonautonomousFlowEquivariance
import CannasHarness.Chapter07NoncompactTimeIntegration

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Bundle
open scoped Manifold ContDiff
namespace CannasHarness.Chapter28ActualSupportedEquivariantIsotopy
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch07NoncompactTimeIntegration
open CannasHarness.Chapter28ActualEquivariantTimeStripStay
open CannasHarness.Chapter28ActualNonautonomousFlowEquivariance

variable {E M G:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IE" => 𝓘(ℝ,E)
local notation "IP" => (ModelWithCorners.prod IR IE)
local notation "IF" => 𝓘(ℝ,ℝ×E)
local notation "Unit" => Icc (0:ℝ) 1
local instance actualFlowProductModel : ChartedSpace (ℝ×E) (ℝ×M) := by
  change ChartedSpace (ModelProd ℝ E) (ℝ×M)
  infer_instance

local instance actualFlowFlatManifold : IsManifold IF ∞ (ℝ×M) := by
  rw [modelWithCornersSelf_prod]
  exact IsManifold.prod (I:=IR) (I':=IE) ℝ M

/-- Exact nonautonomous integration of the genuinely supported native
equivariant field, with a single invariant open initial neighborhood
around the entire fixed set, all of whose unit-time trajectories
remain in the given physical carrier. The actual field on that
carrier, not outside it, is the prescribed local velocity. -/
theorem exists_actualSupportedEquivariantIsotopy
    (W localVelocity:ℝ→M→E)
    (hZero:ContMDiff IP (IP).tangent ∞
      (fun z:ℝ×M↦(⟨z,(0,W z.1 z.2)⟩:TangentBundle IP (ℝ×M))))
    (K:Set M) (hK:IsCompact K)
    (hSpace:∀p∉K,∀t:ℝ,W t p=0) (hTime:∀t∉Icc (-2:ℝ) 3,∀p:M,W t p=0)
    (ψ:G→M→M) (hψ:∀g:G,ContMDiff IE IE ∞ (ψ g))
    (hEquiv:∀(g:G)(t:ℝ)(p:M),W t (ψ g p)=(mfderiv IE IE (ψ g) p:E→L[ℝ]E) (W t p))
    (Z V:Set M) (hV:IsOpen V) (hZV:Z⊆V) (hInv:∀g:G,∀p∈V,ψ g p∈V)
    (hFix:∀p∈Z,∀t:ℝ,W t p=0) (hLocal:∀t∈Unit,∀p∈V,W t p=localVelocity t p) :
    ∃ρ:Isotopy E M, ∃U:Set M, IsOpen U ∧ Z⊆U ∧ U⊆V ∧
      (∀g:G,∀p∈U,ψ g p∈U) ∧ (∀p∈Z,∀t:ℝ,ρ.atTime t p=p) ∧
      (∀t∈Ioo (-1:ℝ) 2,∀(g:G)(p:M),ρ.atTime t (ψ g p)=ψ g (ρ.atTime t p)) ∧
      (∀t∈Ioo (-1:ℝ) 2,∀p:M,
        (mfderiv IR IE (fun s:ℝ↦ρ.atTime s p) t:ℝ→L[ℝ]E) (1:ℝ)=W t (ρ.atTime t p)) ∧
      ∀p∈U,∀t∈Unit,ρ.atTime t p∈V ∧
        (mfderiv IR IE (fun s:ℝ↦ρ.atTime s p) t:ℝ→L[ℝ]E) (1:ℝ)=localVelocity t (ρ.atTime t p) := by
  have hzFlat : ContMDiff IF (IF).tangent ∞
      (fun z:ℝ×M↦(⟨z,(0,W z.1 z.2)⟩:TangentBundle IF (ℝ×M))) := by
    have transfer (J : ModelWithCorners ℝ (ℝ×E) (ModelProd ℝ E))
        [IsManifold J ∞ (ℝ×M)] (h : J=IP) :
        ContMDiff J J.tangent ∞
          (fun z:ℝ×M↦(⟨z,(0,W z.1 z.2)⟩:TangentBundle J (ℝ×M))) := by
      subst J
      exact hZero
    exact @transfer IF actualFlowFlatManifold modelWithCornersSelf_prod
  obtain ⟨ρ,hODE,hStill⟩ := exists_spatially_compact_time_isotopy W hzFlat K hK hSpace hTime
  let F : ℝ×M→M := fun z↦ρ.atTime z.1 z.2
  have hF : ContMDiff IP IE ∞ F := ρ.smooth.comp (contMDiff_snd.prodMk contMDiff_fst)
  have hStarts : ∀p:M,F (0,p)=p := ρ.starts
  have hEq := actualNonautonomousFlow_equivariant W hZero F hF hStarts
    (-1) 2 (by norm_num) hODE ψ hψ hEquiv
  have hT : Unit⊆Ioo (-1:ℝ) 2 := by
    rintro t ⟨h0,h1⟩
    exact ⟨lt_of_lt_of_le (by norm_num) h0,lt_of_le_of_lt h1 (by norm_num)⟩
  have hFixed (p:M) (hp:p∈Z) : ∀t:ℝ,ρ.atTime t p=p := hStill p (hFix p hp)
  obtain ⟨U,hU,hZU,hUV,hUI,hStay⟩ :=
    exists_actualEquivariantTimeStripStay F hF.continuous ψ Z V hV hZV hInv hStarts
      (fun p hp t _↦hFixed p hp t) (fun t ht↦hEq t (hT ht))
  refine ⟨ρ,U,hU,hZU,hUV,hUI,hFixed,hEq,hODE,?_⟩
  intro p hp t ht
  have hIn := hStay p hp t ht
  exact ⟨hIn,(hODE t (hT ht) p).trans (hLocal t ht _ hIn)⟩

#print axioms exists_actualSupportedEquivariantIsotopy
end CannasHarness.Chapter28ActualSupportedEquivariantIsotopy
