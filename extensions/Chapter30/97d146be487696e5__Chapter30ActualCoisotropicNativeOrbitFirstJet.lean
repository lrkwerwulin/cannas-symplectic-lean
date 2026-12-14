import CannasHarness.CodexAIGCMomentMaps

/-! The literal orbit map of the common manifold is differentiated
at the actual identity. A smooth equivariant map sends this
fundamental vector to the actual ambient one, even when the model
of the common manifold is different and no ambient comparison
exists. Also calibrate the native Lie-dual derivative against the
true derivative of every scalar moment component. -/
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

noncomputable section
open Function
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30ActualNativeMomentFirstJet

section Orbit
variable {D G W Z E M : Type*} [Group G]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [TopologicalSpace G] [ChartedSpace D G]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [TopologicalSpace Z] [ChartedSpace W Z]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M]

local notation "IG" => 𝓘(ℝ,D)
local notation "IZ" => 𝓘(ℝ,W)
local notation "IM" => 𝓘(ℝ,E)

/-- Functoriality of the original infinitesimal orbit through an
arbitrary smooth equivariant map whose source need not be open in
the target. No infinitesimal comparison is given. -/
theorem actual_coisotropic_markedOrbit_fundamental_natural
    (a : SmoothAction D G W Z) (b : SmoothAction D G E M)
    (i : Z→M) (hi : ContMDiff IZ IM ∞ i)
    (he : ∀ g z, i (a.action g z) = b.action g (i z)) (z : Z)
    (X : TangentSpace IG (1:G)) :
    (mfderiv IZ IM i z : W→L[ℝ]E) (a.fundamental X z) = b.fundamental X (i z) := by
  let orbit : G→Z := fun g ↦ a.action g z
  let imageOrbit : G→M := fun g ↦ b.action g (i z)
  have hOrbit : ContMDiff IG IZ ∞ orbit :=
    a.smooth.comp (contMDiff_id.prodMk contMDiff_const)
  have hBase : orbit 1 = z := a.one z
  have hEq : i ∘ orbit = imageOrbit := funext (fun g ↦ he g z)
  have hd := mfderiv_comp_apply_of_eq (f:=orbit) (g:=i) (x:=(1:G)) (y:=z)
    (hi.mdifferentiableAt (by simp)) (hOrbit.mdifferentiableAt (by simp)) hBase X
  rw [hEq] at hd
  exact hd.symm

end Orbit

section Component
variable {D E M : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M]
local notation "IM" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "ID" => 𝓘(ℝ,D→L[ℝ]ℝ)

/-- The genuine native derivative in the continuous real dual
evaluated at X is the genuine native derivative of the scalar
component, without assuming the map is Hamiltonian. -/
theorem actual_nativeLieDual_momentComponent_mfderiv
    (μ : M→D→L[ℝ]ℝ) (p : M) (hμ : MDifferentiableAt IM ID μ p)
    (X : D) (v : E) :
    (mfderiv IM IR (fun y ↦ μ y X) p : E→L[ℝ]ℝ) v =
      (show D→L[ℝ]ℝ from (mfderiv IM ID μ p : E→L[ℝ](D→L[ℝ]ℝ)) v) X := by
  let ev : (D→L[ℝ]ℝ)→L[ℝ]ℝ := ContinuousLinearMap.apply ℝ ℝ X
  have hC : HasMFDerivAt IM IR (ev ∘ μ) p (ev.comp (mfderiv IM ID μ p)) :=
    ev.hasMFDerivAt.comp p hμ.hasMFDerivAt
  exact congrArg (fun J : E→L[ℝ]ℝ ↦ J v) hC.mfderiv

end Component

#print axioms actual_coisotropic_markedOrbit_fundamental_natural
#print axioms actual_nativeLieDual_momentComponent_mfderiv
end CannasHarness.Smooth.Ch30ActualNativeMomentFirstJet
