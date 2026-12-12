import CannasHarness.Chapter28CanonicalInfinitesimalKernelPropagation

/-! Actual evaluated isotropy has an ambient original-G smooth
extension at EVERY full stabilizer element. Its derivative on literal
left-invariant kernel velocities is computed from the original A_b,
not a presumed Lie-group atlas on H. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology Function
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualIsotropyExtensionAtStabilizer
open CannasHarness.Smooth
open CannasHarness.Chapter28ActualStabilizerHaarCoordinate
open CannasHarness.Chapter28ActualOrbitLocalFactorization
open CannasHarness.Chapter28ActualOrbitReadoutKernel
open CannasHarness.Chapter28ActualIsotropyKernelDerivative
open CannasHarness.Chapter28CanonicalNativeIsotropyDerivative
variable {D E G : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G]
  [LieGroup 𝓘(ℝ,D) ∞ G] [IsTopologicalGroup G] [CompactSpace G]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
local notation "ID" => 𝓘(ℝ,D)
local notation "IE" => 𝓘(ℝ,E)
variable {psi : SmoothAction D G E M} {p : M}
  (F : ActualOrbitLocalFactorization psi p)
local notation "K" => nativeOrbitKernel (ψ := psi) (p := p)
local notation "rho" => stabilizerRepresentation psi p

/-- Constructed at every actual full-H point, preserving all components;
no extension or isotropy-derivative matching witness is an input. -/
theorem exists_actual_isotropy_extension_at_stabilizer (h : ↥(psi.stabilizer p)) (v : E) :
    ∃ f : G→E,ContMDiffAt ID IE ∞ f h.val ∧
      (∀k : ↥(psi.stabilizer p),f k.val=rho k v) ∧
      ∀b : K,mfderiv ID IE f h.val (mfderiv ID ID (fun g : G ↦ h.val*g) 1 b.val)=
        rho h (actualKernelIsotropyDerivative F b v) := by
  obtain ⟨f0,hf0,hEq0⟩ := exists_actual_isotropy_vector_extension psi p v
  let f : G→E := fun g ↦ rho h (f0 (h.val⁻¹*g))
  have hBaseInv : h.val⁻¹*h.val=1 := inv_mul_cancel h.val
  have hPre : ContMDiffAt ID ID ∞ (fun g : G ↦ h.val⁻¹*g) h.val :=
    contMDiff_mul_left.contMDiffAt
  have hfIn := (hBaseInv.symm ▸ hf0).comp h.val hPre
  have hf : ContMDiffAt ID IE ∞ f h.val :=
    (rho h).contDiff.contMDiff.contMDiffAt.comp h.val hfIn
  refine ⟨f,hf,?_,?_⟩
  · intro k
    change rho h (f0 ((h⁻¹*k).val))=rho k v
    rw [hEq0,map_mul,map_inv]
    exact (rho h).apply_symm_apply (rho k v)
  · intro b
    have hFun : f ∘ (fun g : G ↦ h.val*g)=(rho h) ∘ f0 := by
      funext g
      change rho h (f0 (h.val⁻¹*(h.val*g)))=rho h (f0 g)
      rw [inv_mul_cancel_left]
    have hfAt : MDifferentiableAt ID IE f (h.val*1) := by
      rw [mul_one]
      exact hf.mdifferentiableAt (by simp)
    have hL := mfderiv_comp (1 : G) hfAt
      ((contMDiff_mul_left (I := ID) (n := ∞) (a := h.val)).contMDiffAt.mdifferentiableAt (by simp))
    have hR := mfderiv_comp (1 : G) ((rho h).differentiableAt.mdifferentiableAt)
      (hf0.mdifferentiableAt (by simp))
    change (mfderiv ID IE (f ∘ (fun g : G ↦ h.val*g)) 1 : D→L[ℝ]E)=
      (mfderiv ID IE f (h.val*1)).comp (mfderiv ID ID (fun g : G ↦ h.val*g) 1) at hL
    change (mfderiv ID IE ((rho h) ∘ f0) 1 : D→L[ℝ]E)=
      (mfderiv IE IE (rho h) (f0 1)).comp (mfderiv ID IE f0 1) at hR
    have hRC : mfderiv IE IE (rho h) (f0 1)=(rho h).toContinuousLinearMap := by
      rw [mfderiv_eq_fderiv]
      exact (rho h).fderiv
    rw [hFun,mul_one] at hL
    rw [hRC] at hR
    have he := congrArg (fun L : D→L[ℝ]E ↦ L b.val) (hL.symm.trans hR)
    change mfderiv ID IE f h.val (mfderiv ID ID (fun g : G ↦ h.val*g) 1 b.val)=
      rho h (mfderiv ID IE f0 1 b.val) at he
    rw [← actual_isotropy_derivative_from_extension F v f0 (hf0.mdifferentiableAt (by simp)) hEq0 b] at he
    exact he

end CannasHarness.Chapter28ActualIsotropyExtensionAtStabilizer
