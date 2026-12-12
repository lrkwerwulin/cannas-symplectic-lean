import CannasHarness.Chapter28ActualStabilizerTransporterShrink
import Mathlib.LinearAlgebra.Isomorphisms

/-! The derivative of the actual local orbit product after REMOVING
infinitesimal stabilizer directions. No injective full orbit derivative
is assumed, and no H Lie atlas/local factorization is supplied. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology ChartedSpace
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ReducedOrbitTangentProduct
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch23ProperSlice
open CannasHarness.Chapter28ActualStabilizerTransverseSlice

section Algebra
variable {D E : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The true reduced orbit derivative plus the true transverse tangent
is a continuous linear equivalence, even with nonzero stabilizer kernel. -/
def reducedOrbitTangentEquiv (ξ : D →L[ℝ] E) (A : Submodule ℝ D)
    (hA : IsCompl ξ.ker A) : A ≃L[ℝ] ξ.range :=
  (((ξ.ker.quotientEquivOfIsCompl A hA).symm).trans ξ.toLinearMap.quotKerEquivRange).toContinuousLinearEquiv

/-- The actual reduced orbit and slice tangent sum, with its displayed formula. -/
def reducedOrbitSumEquiv (ξ : D →L[ℝ] E) (A : Submodule ℝ D) (N : Submodule ℝ E)
    (hA : IsCompl ξ.ker A) (hN : IsCompl ξ.range N) : (A × N) ≃L[ℝ] E :=
  (((reducedOrbitTangentEquiv ξ A hA).toLinearEquiv.prodCongr (LinearEquiv.refl ℝ N)).trans
    (Submodule.prodEquivOfIsCompl ξ.range N hN)).toContinuousLinearEquiv

theorem reducedOrbitSumEquiv_apply (ξ : D →L[ℝ] E) (A : Submodule ℝ D) (N : Submodule ℝ E)
    (hA : IsCompl ξ.ker A) (hN : IsCompl ξ.range N) (v : A × N) :
    reducedOrbitSumEquiv ξ A N hA hN v = ξ v.1.val + v.2.val := rfl

end Algebra

section Native
variable {D E G : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G]
  [LieGroup 𝓘(ℝ,D) ∞ G] [IsTopologicalGroup G] [CompactSpace G]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
local notation "I" => 𝓘(ℝ,E)
local notation "J" => 𝓘(ℝ,D)
variable (ψ : SmoothAction D G E M) (p : M)

def actualOrbitDerivative : D →L[ℝ] E := mfderiv J I (fun g : G ↦ ψ.action g p) 1

def actualLieSection (A : Submodule ℝ D) : A → G := chartSlice (E := D) (1 : G) A

def actualLieSectionDomain (A : Submodule ℝ D) : Set A :=
  let c := chartAt D (1 : G)
  let B : D →L[ℝ] D := mfderiv J J c 1
  (fun a : A ↦ c 1 + B a.val) ⁻¹' c.target

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [IsTopologicalGroup G] [CompactSpace G] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] in
omit [FiniteDimensional ℝ D] [LieGroup 𝓘(ℝ,D) ∞ G] in
theorem actualLieSectionDomain_open (A : Submodule ℝ D) : IsOpen (actualLieSectionDomain (G := G) A) :=
  (chartAt D (1 : G)).open_target.preimage (continuous_const.add ((mfderiv J J (chartAt D (1 : G)) 1).continuous.comp A.subtypeL.continuous))

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [IsTopologicalGroup G] [CompactSpace G] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] in
omit [FiniteDimensional ℝ D] [LieGroup 𝓘(ℝ,D) ∞ G] in
theorem actualLieSectionDomain_zero (A : Submodule ℝ D) : (0 : A) ∈ actualLieSectionDomain (G := G) A := by
  change (chartAt D (1 : G)) 1 + _ ∈ (chartAt D (1 : G)).target
  simp only [ZeroMemClass.coe_zero,map_zero,add_zero]
  exact (chartAt D (1 : G)).map_source (mem_chart_source D 1)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [IsTopologicalGroup G] [CompactSpace G] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] in
omit [FiniteDimensional ℝ D] in
theorem actualLieSection_smooth (A : Submodule ℝ D) :
    ContMDiffOn 𝓘(ℝ,A) J ∞ (actualLieSection (G := G) A) (actualLieSectionDomain (G := G) A) := by
  let c := chartAt D (1 : G)
  let B : D →L[ℝ] D := mfderiv J J c 1
  have hf : ContMDiff 𝓘(ℝ,A) J ∞ (fun a : A ↦ c 1+B a.val) :=
    (contDiff_const.add (B.contDiff.comp A.subtypeL.contDiff)).contMDiff
  exact contMDiffOn_chart_symm.comp hf.contMDiffOn (fun _ ha ↦ ha)

variable {L N : Submodule ℝ E} (C : ActualStabilizerTransverseChart ψ p L N)

def reducedOrbitProduct (A : Submodule ℝ D) (z : A × N) : M :=
  ψ.action (actualLieSection (G := G) A z.1) (C.chart.symm z.2.val)

def reducedOrbitProductDomain (A : Submodule ℝ D) : Set (A × N) :=
  actualLieSectionDomain (G := G) A ×ˢ {v : N | v.val ∈ C.chart.target}

omit [FiniteDimensional ℝ E] [IsTopologicalGroup G] [CompactSpace G]
  [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] in
omit [FiniteDimensional ℝ D] [LieGroup 𝓘(ℝ,D) ∞ G] in
theorem reducedOrbitProductDomain_open (A : Submodule ℝ D) :
    IsOpen (reducedOrbitProductDomain ψ p C A) :=
  (actualLieSectionDomain_open A).prod C.slice_domain_open

omit [FiniteDimensional ℝ E] [IsTopologicalGroup G] [CompactSpace G]
  [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] in
omit [FiniteDimensional ℝ D] [LieGroup 𝓘(ℝ,D) ∞ G] in
theorem reducedOrbitProductDomain_zero (A : Submodule ℝ D) :
    (0 : A × N) ∈ reducedOrbitProductDomain ψ p C A :=
  ⟨actualLieSectionDomain_zero A,C.slice_domain_zero⟩

omit [FiniteDimensional ℝ D] [FiniteDimensional ℝ E] [LieGroup 𝓘(ℝ,D) ∞ G]
  [IsTopologicalGroup G] [CompactSpace G] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] in
theorem reducedOrbitProduct_zero (A : Submodule ℝ D) : reducedOrbitProduct ψ p C A 0 = p := by
  change ψ.action (chartSlice (1 : G) A 0) (C.chart.symm 0) = p
  rw [chartSlice_zero,C.inverse_center,ψ.one]

omit [FiniteDimensional ℝ E] [IsTopologicalGroup G] [CompactSpace G]
  [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] in
omit [FiniteDimensional ℝ D] in
theorem reducedOrbitProduct_smooth (A : Submodule ℝ D) :
    ContMDiffOn ((𝓘(ℝ,A)).prod 𝓘(ℝ,N)) I ∞ (reducedOrbitProduct ψ p C A)
      (reducedOrbitProductDomain ψ p C A) :=
  ψ.smooth.comp_contMDiffOn
    (((actualLieSection_smooth A).comp contMDiffOn_fst (fun _ hz ↦ hz.1)).prodMk
      (C.slice_smooth.comp contMDiffOn_snd (fun _ hz ↦ hz.2)))

omit [FiniteDimensional ℝ D] [FiniteDimensional ℝ E] [IsTopologicalGroup G] [CompactSpace G]
  [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] in
theorem reducedOrbitProduct_native_derivative (A : Submodule ℝ D) (v : A × N) :
    mfderiv ((𝓘(ℝ,A)).prod 𝓘(ℝ,N)) I (reducedOrbitProduct ψ p C A) 0 v =
      actualOrbitDerivative ψ p v.1.val + v.2.val := by
  have hF := ((reducedOrbitProduct_smooth ψ p C A) 0 (reducedOrbitProductDomain_zero ψ p C A)).contMDiffAt
    ((reducedOrbitProductDomain_open ψ p C A).mem_nhds (reducedOrbitProductDomain_zero ψ p C A))
  have heL : (fun a : A ↦ reducedOrbitProduct ψ p C A (a,0)) =
      (fun a : A ↦ ψ.action (actualLieSection (G := G) A a) p) := by
    funext a
    change ψ.action _ (C.chart.symm 0) = _
    rw [C.inverse_center]
  have heR : (fun b : N ↦ reducedOrbitProduct ψ p C A (0,b)) =
      (fun b : N ↦ C.chart.symm b.val) := by
    funext b
    change ψ.action (chartSlice (1 : G) A 0) _ = _
    rw [chartSlice_zero,ψ.one]
  have hσ0 : actualLieSection (G := G) A 0 = 1 := chartSlice_zero 1 A
  have hOrbit : MDifferentiableAt J I (fun g : G ↦ ψ.action g p) 1 :=
    (ψ.smooth.comp (contMDiff_id.prodMk contMDiff_const)).mdifferentiableAt (by simp)
  have hl := mfderiv_comp (0 : A) (hσ0.symm ▸ hOrbit)
    ((chartSlice_smoothAt (1 : G) A).mdifferentiableAt (by simp))
  rw [chartSlice_zero,chartSlice_mfderiv] at hl
  change mfderiv 𝓘(ℝ,A) I (fun a : A ↦ ψ.action (actualLieSection (G := G) A a) p) 0 =
    (actualOrbitDerivative ψ p : D →L[ℝ] E).comp A.subtypeL at hl
  have hd := mfderiv_prod_eq_add_apply (v := v) (hF.mdifferentiableAt (by simp))
  change mfderiv ((𝓘(ℝ,A)).prod 𝓘(ℝ,N)) I (reducedOrbitProduct ψ p C A) 0 v =
    mfderiv 𝓘(ℝ,A) I (fun a : A ↦ reducedOrbitProduct ψ p C A (a,0)) 0 v.1 +
    mfderiv 𝓘(ℝ,N) I (fun b : N ↦ reducedOrbitProduct ψ p C A (0,b)) 0 v.2 at hd
  rw [heL,heR,C.slice_native_derivative] at hd
  rw [hl] at hd
  exact hd

end Native
end CannasHarness.Chapter28ReducedOrbitTangentProduct
