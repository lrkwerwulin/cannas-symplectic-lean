import CannasHarness.Chapter29LiteralBookAuthorLevelNativeAtlas
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Topology.Algebra.Module.FiniteDimension

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 1900000
noncomputable section

open Set Function Filter Topology Complex
open scoped ContDiff Manifold
namespace CannasHarness.Chapter29LiteralBookAuthorLevelTangent
open CannasHarness.Chapter29LiteralBookAuthorLevelSphere
open CannasHarness.Chapter29LiteralBookAuthorSphereRatioJets
open CannasHarness.Chapter29LiteralBookAuthorLevelPhaseRatio
open CannasHarness.Chapter29LiteralBookAuthorLevelAmbientCharts
open CannasHarness.Chapter29LiteralBookAuthorLevelNativeAtlas

local notation "IZ" => 𝓘(ℝ,BookAuthorLevelModel)
local notation "IW" => 𝓘(ℝ,C2)
local notation "IR" => 𝓘(ℝ,ℝ)
local instance : ChartedSpace BookAuthorLevelModel BookAuthorIntervalLevel := bookAuthorLevelChartedSpace
local instance : IsManifold IZ ∞ BookAuthorIntervalLevel := bookAuthorLevel_isManifold
local instance : IsManifold IZ 1 BookAuthorIntervalLevel := IsManifold.of_le (m := 1) (n := ∞) (by simp)
local instance : FiniteDimensional ℝ ℂ := Complex.basisOneI.finiteDimensional_of_finite

def bookLevelInclusionJet (w : BookAuthorIntervalLevel) : TangentSpace IZ w →L[ℝ] C2 :=
  mfderiv IZ IW (Subtype.val : BookAuthorIntervalLevel → C2) w

theorem bookLevelInclusion_hasMFDerivAt (w : BookAuthorIntervalLevel) :
    HasMFDerivAt IZ IW (Subtype.val : BookAuthorIntervalLevel → C2) w (bookLevelInclusionJet w) :=
  (bookAuthorLevel_inclusion_contMDiff.mdifferentiable (by simp)).mdifferentiableAt.hasMFDerivAt

/-- The genuine ambient extension of a local level-chart readout has
derivative left-inverting the inclusion up to the invertible chart jet. -/
theorem bookLevelInclusionJet_injective (w : BookAuthorIntervalLevel) :
    Injective (bookLevelInclusionJet w) := by
  obtain ⟨⟨b,k⟩,hw⟩ := bookLevelActualChart_cover w
  let e := bookLevelActualChart b k
  obtain ⟨h₀,h₁⟩ := (bookLevelActualChart_source b k w).mp hw
  change w.val (bookLevelBase b) ≠ 0 at h₀
  let A := bookLevelAmbientClockRatio b k
  have hA : HasFDerivAt A (fderiv ℝ A w.val) w.val :=
    ((bookLevelAmbientClockRatio_contDiffAt b k _ h₀ h₁).differentiableAt (by simp)).hasFDerivAt
  have hc : HasMFDerivAt IZ IZ e w ((fderiv ℝ A w.val).comp (bookLevelInclusionJet w)) :=
    hA.hasMFDerivAt.comp w (bookLevelInclusion_hasMFDerivAt w)
  have he : e.MDifferentiable IZ IZ :=
    mdifferentiable_of_mem_atlas (bookLevelActualChart_mem_atlas b k)
  have hj := (he.mfderiv_bijective hw).1
  intro u v huv
  apply hj
  rw [hc.mfderiv]
  change fderiv ℝ A w.val (bookLevelInclusionJet w u) =
    fderiv ℝ A w.val (bookLevelInclusionJet w v)
  exact congrArg (fderiv ℝ A w.val) huv

theorem bookLevelInclusionJet_mem_kernel (w : BookAuthorIntervalLevel) (u : TangentSpace IZ w) :
    bookLevelInclusionJet w u ∈ BookAuthorDiagonalKernel w.val := by
  have hν : HasFDerivAt bookAuthorDiagonalMoment (fderiv ℝ bookAuthorDiagonalMoment w.val) w.val :=
    (bookAuthorDiagonalMoment_hasFDerivAt w.val).differentiableAt.hasFDerivAt
  have h := (hν.hasMFDerivAt.comp w (bookLevelInclusion_hasMFDerivAt w)).mfderiv
  have he : (bookAuthorDiagonalMoment ∘ (Subtype.val : BookAuthorIntervalLevel → C2)) =
      fun _ => (0 : ℝ) := funext fun x => x.property
  rw [he,mfderiv_const] at h
  change (fderiv ℝ bookAuthorDiagonalMoment w.val) (bookLevelInclusionJet w u) = 0
  have H := congrArg (fun L : TangentSpace IZ w →L[ℝ] ℝ => L u) h
  change 0 = (fderiv ℝ bookAuthorDiagonalMoment w.val) (bookLevelInclusionJet w u) at H
  exact H.symm

private theorem bookComplex_rank : Module.finrank ℝ ℂ = 2 := by
  rw [Module.finrank_eq_card_basis Complex.basisOneI,Fintype.card_fin]

theorem bookAuthorActualLevelModel_finrank : Module.finrank ℝ BookAuthorLevelModel = 3 := by
  change Module.finrank ℝ (ℝ × ℂ) = 3
  rw [Module.finrank_prod,Module.finrank_self,bookComplex_rank]

theorem bookAuthorActualLevelKernel_finrank (w : BookAuthorIntervalLevel) :
    Module.finrank ℝ (BookAuthorDiagonalKernel w.val) = 3 := by
  let N := (fderiv ℝ bookAuthorDiagonalMoment w.val).toLinearMap
  have hsurj : Surjective N := bookAuthorDiagonalMoment_surj_on_level w
  have hR := N.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hsurj,finrank_top,Module.finrank_self] at hR
  have hW : Module.finrank ℝ C2 = 4 := by
    change Module.finrank ℝ (Fin 2 → ℂ) = 4
    rw [Module.finrank_pi_fintype]
    simp [bookComplex_rank]
  rw [hW] at hR
  change Module.finrank ℝ N.ker = 3
  omega

def bookLevelKernelJet (w : BookAuthorIntervalLevel) :
    TangentSpace IZ w →L[ℝ] BookAuthorDiagonalKernel w.val :=
  (bookLevelInclusionJet w).codRestrict (BookAuthorDiagonalKernel w.val)
    (bookLevelInclusionJet_mem_kernel w)

theorem bookLevelKernelJet_bijective (w : BookAuthorIntervalLevel) :
    Bijective (bookLevelKernelJet w) := by
  have hi : Injective (bookLevelKernelJet w) := fun a b h =>
    bookLevelInclusionJet_injective w (congrArg Subtype.val h)
  let L : BookAuthorLevelModel →ₗ[ℝ] BookAuthorDiagonalKernel w.val :=
    (bookLevelKernelJet w).toLinearMap
  have hd : Module.finrank ℝ BookAuthorLevelModel =
      Module.finrank ℝ (BookAuthorDiagonalKernel w.val) :=
    bookAuthorActualLevelModel_finrank.trans (bookAuthorActualLevelKernel_finrank w).symm
  exact ⟨hi,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := L) hd).mp hi⟩

/-- Intrinsic tangent of the actual original zero level, identified with
the actual real differential kernel by the derivative of inclusion. -/
def bookAuthorLevelTangentToKernel (w : BookAuthorIntervalLevel) :
    TangentSpace IZ w ≃L[ℝ] BookAuthorDiagonalKernel w.val := by
  change BookAuthorLevelModel ≃L[ℝ] BookAuthorDiagonalKernel w.val
  let L : BookAuthorLevelModel →ₗ[ℝ] BookAuthorDiagonalKernel w.val :=
    (bookLevelKernelJet w).toLinearMap
  have hL : Bijective L := bookLevelKernelJet_bijective w
  exact (LinearEquiv.ofBijective L hL).toContinuousLinearEquiv

theorem bookAuthorLevelTangentToKernel_val (w : BookAuthorIntervalLevel) (v : TangentSpace IZ w) :
    (bookAuthorLevelTangentToKernel w v).val = bookLevelInclusionJet w v := rfl

theorem bookLevelInclusionJet_range (w : BookAuthorIntervalLevel) :
    (bookLevelInclusionJet w).toLinearMap.range = BookAuthorDiagonalKernel w.val := by
  apply le_antisymm
  · rintro _ ⟨u,rfl⟩
    exact bookLevelInclusionJet_mem_kernel w u
  · intro u hu
    obtain ⟨v,hv⟩ := (bookAuthorLevelTangentToKernel w).surjective ⟨u,hu⟩
    exact ⟨v,(bookAuthorLevelTangentToKernel_val w v).symm.trans (congrArg Subtype.val hv)⟩

#print axioms bookLevelInclusion_hasMFDerivAt
#print axioms bookLevelInclusionJet_injective
#print axioms bookLevelInclusionJet_mem_kernel
#print axioms bookAuthorActualLevelModel_finrank
#print axioms bookAuthorActualLevelKernel_finrank
#print axioms bookLevelKernelJet_bijective
#print axioms bookAuthorLevelTangentToKernel
#print axioms bookAuthorLevelTangentToKernel_val
#print axioms bookLevelInclusionJet_range
end CannasHarness.Chapter29LiteralBookAuthorLevelTangent
