import CannasHarness.Chapter30ActualCoisotropicHaarBundleIntegrand

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

noncomputable section
open Set Function Topology Bundle
open scoped ContDiff Manifold
namespace ActualMarkedHaarIntegrandRaw
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch30ActualMarkedBundles

abbrev E₀ := ℝ×ℝ
abbrev E₁ := Fin 2→ℝ
local notation "IZ" => 𝓘(ℝ,ℝ)
local notation "I0" => 𝓘(ℝ,E₀)
local notation "I1" => 𝓘(ℝ,E₁)

/-- Literal two different ambient models and whole original group,
with a given true smooth linear total-space map. The chart part is
required on an actual open containing all (g,z,v) at the chosen
marked point; it cannot be proven by an empty source. -/
theorem actual_two_marked_windows_whole_group {D G : Type*} [Group G]
    [NormedAddCommGroup D] [NormedSpace ℝ D] [TopologicalSpace G] [ChartedSpace D G]
    [LieGroup 𝓘(ℝ,D) ∞ G]
    (a : SmoothAction D G ℝ ℝ) (b₀ : SmoothAction D G E₀ E₀) (b₁ : SmoothAction D G E₁ E₁)
    (i₀ : C^∞⟮IZ,ℝ;I0,E₀⟯) (i₁ : C^∞⟮IZ,ℝ;I1,E₁⟯)
    (L : ℝ→E₀→L[ℝ]E₁)
    (h₀ : ∀ g z, i₀ (a.action g z) = b₀.action g (i₀ z))
    (h₁ : ∀ g z, i₁ (a.action g z) = b₁.action g (i₁ z))
    (hL : ContMDiff ((IZ).prod I0) ((IZ).prod I1) ∞ (actualMarkedLinearTotalMap i₀ i₁ L))
    (z : ℝ) :
    let e₀ := trivializationAt E₀ ((i₀ : ℝ→E₀) *ᵖ (TangentSpace I0)) z
    let e₁ := trivializationAt E₁ ((i₁ : ℝ→E₁) *ᵖ (TangentSpace I1)) z
    ∃ U : Set (G×(ℝ×E₀)),
      IsOpen U ∧ (∀ g : G, ∀ v : E₀, (g,(z,v)) ∈ U) ∧
      ContMDiffOn (𝓘(ℝ,D).prod ((IZ).prod I0)) I1 ∞
        (fun q : G×(ℝ×E₀) ↦
          (e₁ (actualMarkedHaarBundleIntegrand a b₀ b₁ i₀ i₁ L
            (q.1,e₀.toOpenPartialHomeomorph.symm q.2))).2) U := by
  dsimp only
  let e₀ := trivializationAt E₀ ((i₀ : ℝ→E₀) *ᵖ (TangentSpace I0)) z
  let e₁ := trivializationAt E₁ ((i₁ : ℝ→E₁) *ᵖ (TangentSpace I1)) z
  letI : MemTrivializationAtlas e₀ := ⟨FiberBundle.trivialization_mem_atlas _ _ _⟩
  letI : MemTrivializationAtlas e₁ := ⟨FiberBundle.trivialization_mem_atlas _ _ _⟩
  refine ⟨actualMarkedHaarIntegrandCoordWindow e₀ e₁,
    actual_markedHaarIntegrandCoordWindow_open e₀ e₁,fun _ _ ↦ ?_,?_⟩
  · exact ⟨FiberBundle.mem_baseSet_trivializationAt _ _ _,FiberBundle.mem_baseSet_trivializationAt _ _ _⟩
  · exact actual_markedHaarBundleIntegrand_inCharts_contMDiffOn a b₀ b₁ i₀ i₁ L h₀ h₁ hL e₀ e₁

def realLineInPlane : ℝ→L[ℝ]E₀ :=
  (ContinuousLinearMap.id ℝ ℝ).prod ((3 : ℝ) • ContinuousLinearMap.id ℝ ℝ)

def realLineMarked : C^∞⟮IZ,ℝ;I0,E₀⟯ :=
  ⟨realLineInPlane,realLineInPlane.contDiff.contMDiff⟩

/-- A moving actual marked line with a concrete nonzero slope,
checked in the literal stock pullback tangent bundle. -/
theorem actual_realMarkedLine_derivative (z v : ℝ) :
    actualMarkedTangentDerivative realLineMarked ⟨z,v⟩ = ⟨z,(v,3*v)⟩ := by
  have hd : (mfderiv IZ I0 (fun x : ℝ ↦ realLineMarked x) z : ℝ→L[ℝ]E₀) = realLineInPlane :=
    realLineInPlane.hasMFDerivAt.mfderiv
  rw [actual_markedTangentDerivative_fibre]
  exact congrArg (fun T : ℝ→L[ℝ]E₀ ↦ (⟨z,T v⟩ : ActualMarkedTangentBundle realLineMarked)) hd

#print axioms actual_two_marked_windows_whole_group
#print axioms actual_realMarkedLine_derivative
end ActualMarkedHaarIntegrandRaw
