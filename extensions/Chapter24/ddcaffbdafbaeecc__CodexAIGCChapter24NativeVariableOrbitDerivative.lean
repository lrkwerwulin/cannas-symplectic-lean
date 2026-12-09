import CannasHarness.CodexAIGCChapter24NativeLevelHorizontal

/-! Decompose an actual parameter-dependent action into its genuine
fixed-element pushforward and its genuine vertical derivative. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter
open CannasHarness.Smooth.Ch23MomentImage
open CannasHarness.Smooth.Ch24FiniteStabilizer

namespace CannasHarness.Smooth.Ch24FiniteSlice

variable {D G E M : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CommGroup G] [TopologicalSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  {ψ : SmoothAction D G E M} {η : SymplecticForm E M} {μ : M → D →L[ℝ] ℝ}

local notation "F" => (D →L[ℝ] ℝ)
local notation "Iᴅ" => 𝓘(ℝ,D)
local notation "Iₑ" => 𝓘(ℝ,E)

omit [LieGroup 𝓘(ℝ,D) ∞ G] in
/-- The differential of a genuine fixed-element action carries the
moment kernel to the moment kernel, with exact equality before taking
kernels. -/
theorem nativeFixedAction_momentLinear_eq (hμ : IsMomentMap ψ η μ)
    (g : G) (x : M) (v : E) :
    momentLinear (E := E) μ (ψ.action g x) (mfderiv Iₑ Iₑ (ψ.action g) x v) =
      momentLinear (E := E) μ x v := by
  have hEq : μ ∘ ψ.action g = μ := funext (momentValue_preserved_comm ψ η μ hμ g)
  have h := mfderiv_comp_apply x (hμ.smooth.mdifferentiableAt (by simp))
    ((fixedElement_contMDiff ψ g).mdifferentiableAt (by simp)) v
  rw [hEq] at h
  exact h.symm

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] in
/-- The orbit derivative at any group element is a genuine vertical
vector at the translated point, by actual right translation back to
the identity. -/
theorem nativeOrbit_mfderiv_mem_vertical (g : G) (x : M) (v : D) :
    mfderiv Iᴅ Iₑ (fun k : G ↦ ψ.action k x) g v ∈ (orbitLinear ψ (ψ.action g x)).range := by
  let y := ψ.action g x
  let r := fun k : G ↦ k * g⁻¹
  let o := fun k : G ↦ ψ.action k y
  have hr : ContMDiff Iᴅ Iᴅ ∞ r := contMDiff_id.mul contMDiff_const
  have ho : ContMDiff Iᴅ Iₑ ∞ o := ψ.smooth.comp (contMDiff_id.prodMk contMDiff_const)
  have hrg : r g = 1 := mul_inv_cancel g
  have he : o ∘ r = (fun k : G ↦ ψ.action k x) := by
    funext k
    change ψ.action (k*g⁻¹) (ψ.action g x) = ψ.action k x
    rw [← ψ.mul,mul_assoc,inv_mul_cancel,mul_one]
  have h := mfderiv_comp_apply g (ho.mdifferentiableAt (by simp)) (hr.mdifferentiableAt (by simp)) v
  rw [he,hrg] at h
  exact ⟨mfderiv Iᴅ Iᴅ r g v,h.symm⟩

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] [LieGroup 𝓘(ℝ,D) ∞ G] in
/-- Actual derivative of the parameter-dependent action, before any
application of symplectic horizontality. -/
theorem nativeVariableAction_mfderiv_apply
    {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    (m : A → G) (f : A → M) (a : A)
    (hm : ContMDiffAt 𝓘(ℝ,A) Iᴅ ∞ m a) (hf : ContMDiffAt 𝓘(ℝ,A) Iₑ ∞ f a) (v : A) :
    mfderiv 𝓘(ℝ,A) Iₑ (fun z ↦ ψ.action (m z) (f z)) a v =
      mfderiv Iᴅ Iₑ (fun g : G ↦ ψ.action g (f a)) (m a) (mfderiv 𝓘(ℝ,A) Iᴅ m a v) +
      mfderiv Iₑ Iₑ (ψ.action (m a)) (f a) (mfderiv 𝓘(ℝ,A) Iₑ f a v) := by
  let t : G × M → M := fun z ↦ ψ.action z.1 z.2
  let k : A → G × M := fun z ↦ (m z,f z)
  have hT : MDifferentiableAt (Iᴅ.prod Iₑ) Iₑ t (m a,f a) :=
    ψ.smooth.mdifferentiableAt (by simp)
  have hmD := hm.mdifferentiableAt (by simp)
  have hfD := hf.mdifferentiableAt (by simp)
  have hkD := hmD.prodMk hfD
  have hK : (mfderiv 𝓘(ℝ,A) (Iᴅ.prod Iₑ) k a : A →L[ℝ] (D × E)) =
      (mfderiv 𝓘(ℝ,A) Iᴅ m a).prod (mfderiv 𝓘(ℝ,A) Iₑ f a) := mfderiv_prodMk hmD hfD
  have hC := mfderiv_comp_apply a hT hkD v
  change mfderiv 𝓘(ℝ,A) Iₑ (t ∘ k) a v =
    mfderiv (Iᴅ.prod Iₑ) Iₑ t (m a,f a) (mfderiv 𝓘(ℝ,A) (Iᴅ.prod Iₑ) k a v) at hC
  rw [hK] at hC
  let w : D × E := (mfderiv 𝓘(ℝ,A) Iᴅ m a v,mfderiv 𝓘(ℝ,A) Iₑ f a v)
  exact hC.trans (mfderiv_prod_eq_add_apply (v := w) hT)

end CannasHarness.Smooth.Ch24FiniteSlice
